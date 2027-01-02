/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.Branches
import MathlibExt.GroupTheory.ThompsonSpreadOne.Localization

/-!
# Recovering the compact kernel

Lift the two noncommuting rotations from the first prescribed cone and take their commutator.
Its support can be moved wholly inside that cone. It displaces a smaller cone there, so the
double-commutator argument recovers the local derived group. Compact capture then recovers
the global kernel, without an iteration on the breakpoints of an unknown word.
-/

@[expose] public noncomputable section
namespace ThompsonSpreadOne
open ThompsonV ThompsonV.Cantor CannonFloydParry Equiv
open scoped commutatorElement

private theorem cone_disjoint {u v : List Bool} (h : ConeBefore u v) :
    Disjoint (cone u) (cone v) := by
  obtain ⟨w, a, b, rfl, rfl⟩ := h
  apply Set.disjoint_left.mpr
  rintro _ ⟨q, rfl⟩ ⟨r, hr⟩
  simp only [pre_append, pre_inj, pre_cons, cons_inj] at hr
  exact Bool.noConfusion hr.1

private theorem some_displacement {t : Perm Cantor} (ht : t ∈ treeGroup) (hne : t ≠ 1) :
    ∃ w : List Bool, ∀ p ∈ cone w, t p ∉ cone w := by
  rw [← range_treeAction] at ht
  obtain ⟨g, rfl⟩ := ht
  obtain ⟨e, he, u, v, _, h, _, hsep, _, _⟩ := three_branches (g := g) (fun h => hne (by simp [h]))
  have hd := Set.disjoint_left.mp (cone_disjoint hsep)
  rcases he with rfl | he
  · refine ⟨u, ?_⟩; rintro _ ⟨q, rfl⟩ ha; rw [h] at ha
    exact hd ha ⟨q, rfl⟩
  · obtain rfl := Set.mem_singleton_iff.mp he
    have he : Rule (treeAction g) v u := by simpa using h.inv
    refine ⟨v, ?_⟩; rintro _ ⟨q, rfl⟩ ha; rw [he] at ha
    exact hd ⟨q, rfl⟩ ha

private theorem moved_commutator {H : Subgroup (Perm Cantor)} (hH : H ≤ treeGroup)
    (u : List Bool) (hr : treeGroup ≤ coneRestrictions H u) :
    ∃ c ∈ H, c ≠ 1 ∧ c ∈ (commutator ThompsonGroupF).map treeAction := by
  have hrot : x0 ∈ treeGroup := treeGroup_eq_closure ▸ Subgroup.subset_closure (Set.mem_insert ..)
  obtain ⟨a, ha, hra⟩ := hr hrot
  obtain ⟨b, hb, hrb⟩ := hr (localize_mem hrot [true])
  have hab := Subgroup.commutator_mem_commutator ha hb
  refine ⟨⁅a,b⁆, H.commutator_le_self hab, ?_, ?_⟩
  · intro hc
    let q := pre [false, true] (fun _ => true)
    have he := congrArg (fun z : Perm Cantor => z (pre u q))
      (commutatorElement_eq_one_iff_commute.mp hc).eq
    simp only [Perm.mul_apply, hra, hrb, pre_inj] at he
    have hbit := congrFun he 1
    exact Bool.noConfusion hbit
  · rw [map_commutator_eq, range_treeAction]
    exact Subgroup.commutator_mem_commutator (hH ha) (hH hb)

/-- The normalized pair contains the image of the whole commutator subgroup of the presentation. -/
theorem normalized_kernel {H : Subgroup (Perm Cantor)} (hH : H ≤ treeGroup) {x : Perm Cantor}
    (hx : x ∈ H) (hy : treeAction Partner.word ∈ H) (hu : Rule x Triple.first Triple.second)
    (hv : Rule x Triple.second Triple.third) : (commutator ThompsonGroupF).map treeAction ≤ H := by
  obtain ⟨hres, hcap⟩ := normalized_actions hx hy hu hv
  obtain ⟨c, hc, hne, g, hg, rfl⟩ := moved_commutator hH Partner.j hres
  obtain ⟨n, hn⟩ := supported_middle hg
  obtain ⟨p, hp, hm⟩ := hcap n [false, true]
  let d := p * treeAction g * p⁻¹
  have hd : d ∈ H := H.mul_mem (H.mul_mem hp hc) (H.inv_mem hp)
  have hs : Set.EqOn d id (cone Partner.j)ᶜ := conj_eqOn_compl hn hm
  obtain ⟨t, ht, he⟩ := extract_on_cone (hH hd) (w := Partner.j) (fun _ h => hs h)
  have hnt : t ≠ 1 := by
    intro h; rw [h, map_one] at he
    have e := congrArg (fun z => p⁻¹ * z * p) he
    exact hne (by simpa [d, mul_assoc] using e)
  obtain ⟨v, hmove⟩ := some_displacement ht hnt
  let w := Partner.j ++ v
  apply derived_le_of_capture hH (w := w) _ (fun n => ?_)
  · apply commutators_of_displaced_support H _ (I := cone w) (J := cone Partner.j) _ _ _ hd
      (fun _ h => hs h)
    · intro q hq
      obtain ⟨z, rfl⟩ := hq
      dsimp only [w]
      rw [pre_append, he, iota_pre]
      rintro ⟨r, hr⟩
      rw [pre_append, pre_inj] at hr
      exact hmove _ ⟨z, rfl⟩ ⟨r, hr⟩
    · rintro _ ⟨q, rfl⟩; exact ⟨_, (pre_append ..).symm⟩
    · rintro _ ⟨f, hf, rfl⟩ q hq
      apply iota_of_ne
      intro e; obtain ⟨s, hs⟩ := (mem_cone_iff w q).mpr e; exact hq ⟨s, hs.symm⟩
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨a, ha, hra⟩ := hres (localize_mem hf v)
      refine ⟨a, ha, ?_⟩; rintro _ ⟨q, rfl⟩
      dsimp only [w]
      rw [hra, iota_append, iota_pre]
  · simpa only [w, Partner.j, List.append_assoc] using hcap n ([false, true] ++ v ++ [false, true])

end ThompsonSpreadOne
