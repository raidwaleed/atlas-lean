/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.Endpoints

/-!
# Two elements with no common generating partner

In the real-line action two translates of the same nontrivial compactly supported element
fix opposite half-lines. Every proposed common partner has a fixed point, but the whole
subgroup has no global fixed point.
-/

@[expose] public noncomputable section

namespace ThompsonSpreadOne

open CannonFloydParry

private abbrev s : ThompsonGroupF := PresentedGroup.of 0
private abbrev b : ThompsonGroupF := PresentedGroup.of 1

private def bump : ThompsonGroupF := b * (s⁻¹ * b * s)⁻¹
private def crossing : ThompsonGroupF := s⁻¹ * b ^ 2
private abbrev translated (g : ThompsonGroupF) := s ^ 3 * g * (s ^ 3)⁻¹

private theorem bump_mem : bump ∈ diagonal := by
  change (endpoints bump).1 = (endpoints bump).2
  simp [bump, s, b, endpoints, liftPair_of]

private theorem crossing_mem : crossing ∈ diagonal := by
  change (endpoints crossing).1 = (endpoints crossing).2
  norm_num [crossing, s, b, endpoints, liftPair_of, pow_two]

private theorem translated_mem {g : ThompsonGroupF} (hg : g ∈ diagonal) :
    translated g ∈ diagonal := by
  change (endpoints (translated g)).1 = (endpoints (translated g)).2
  simpa [translated, mul_right_comm] using (show (endpoints g).1 = (endpoints g).2 from hg)

private theorem bump_apply (t : ℝ) : lineAction bump t = bend (bend.symm (t - 1) + 1) := by
  simp [bump, s, b, lineAction_of]

private theorem crossing_apply (t : ℝ) : lineAction crossing t = bend (bend t) + 1 := by
  simp [crossing, s, b, lineAction_of, pow_two]

private theorem translated_apply (g : ThompsonGroupF) (t : ℝ) :
    lineAction (translated g) t = lineAction g (t + 3) - 3 := by
  simp [translated, s, lineAction_of, pow_succ]
  ring_nf

private theorem bump_at_one : lineAction bump 1 = 1 / 2 := by
  norm_num [bump_apply, bend]

private theorem bump_fixed_left {t : ℝ} (ht : t ≤ 0) : lineAction bump t = t := by
  rw [bump_apply]
  change bend ((if _ then _ else _) + 1) = t
  rw [ite_eq_left (by linarith : t - 1 ≤ 0), sub_add_cancel]
  exact ite_eq_left ht

private theorem bend_right {t : ℝ} (ht : 2 ≤ t) : bend t = t - 1 := by
  rcases ht.eq_or_lt with rfl | h
  · norm_num [bend]
  · simp [bend, not_le.mpr h, show ¬t ≤ 0 by linarith]

private theorem bump_fixed_right {t : ℝ} (ht : 3 ≤ t) : lineAction bump t = t := by
  have hi : bend.symm (t - 1) = t := bend.symm_apply_eq.mpr (bend_right (by linarith)).symm
  rw [bump_apply, hi, bend_right (by linarith : 2 ≤ t + 1)]
  ring

private theorem crossing_left {t : ℝ} (ht : t ≤ 0) : lineAction crossing t = t + 1 := by
  simp [crossing_apply, bend, ht]

private theorem crossing_right {t : ℝ} (ht : 3 ≤ t) : lineAction crossing t = t - 1 := by
  rw [crossing_apply, bend_right (by linarith : 2 ≤ t), bend_right (by linarith : 2 ≤ t - 1)]
  ring

/-- Although each element fixes a point, there is no point fixed by the diagonal subgroup. -/
theorem exists_moving (t : ℝ) : ∃ g : diagonal, lineAction g.val t ≠ t := by
  rcases le_total t 0 with h | h
  · refine ⟨⟨crossing, crossing_mem⟩, ?_⟩
    rw [crossing_left h]; linarith
  · refine ⟨⟨translated crossing, translated_mem crossing_mem⟩, ?_⟩
    rw [translated_apply, crossing_right (by linarith : 3 ≤ t + 3)]; linarith

private def stabilizer (t : ℝ) : Subgroup diagonal where
  carrier := {g | lineAction g.val t = t}
  one_mem' := by simp
  mul_mem' := by
    intro f g hf hg
    change lineAction (f.val * g.val) t = t
    rw [map_mul, Homeomorph.mul_apply, hg, hf]
  inv_mem' := by
    intro g hg
    change lineAction g.val⁻¹ t = t
    rwa [map_inv, Homeomorph.inv_apply, Homeomorph.symm_apply_eq, eq_comm]

private theorem closure_ne_top_of_fixed {a y : diagonal} {t : ℝ}
    (ha : lineAction a.val t = t) (hy : lineAction y.val t = t) :
    Subgroup.closure {a, y} ≠ ⊤ := by
  intro h
  have hle : Subgroup.closure {a, y} ≤ stabilizer t := (Subgroup.closure_le _).2
    (Set.insert_subset ha (Set.singleton_subset_iff.mpr hy))
  obtain ⟨g, hg⟩ := exists_moving t
  exact hg (hle (by simp [h] : g ∈ Subgroup.closure {a, y}))

/-- Two nonidentity elements that cannot both generate the diagonal subgroup with one partner. -/
theorem no_common_partner : ∃ a b : diagonal, a ≠ 1 ∧ b ≠ 1 ∧
    ∀ y : diagonal, ¬(Subgroup.closure {a, y} = ⊤ ∧ Subgroup.closure {b, y} = ⊤) := by
  refine ⟨⟨bump, bump_mem⟩, ⟨translated bump, translated_mem bump_mem⟩, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun g : diagonal => lineAction g.val 1) h
    change lineAction bump 1 = lineAction 1 1 at he
    norm_num [bump_at_one] at he
  · intro h
    have he := congrArg (fun g : diagonal => lineAction g.val (-2)) h
    change lineAction (translated bump) (-2) = lineAction 1 (-2) at he
    rw [translated_apply] at he
    norm_num [bump_at_one] at he
  · intro y ⟨ha, hb⟩
    obtain ⟨t, ht⟩ := exists_fixed y
    rcases le_total t 0 with h | h
    · exact closure_ne_top_of_fixed (bump_fixed_left h) ht ha
    · apply closure_ne_top_of_fixed (a := ⟨translated bump, translated_mem bump_mem⟩)
        (t := t) _ ht hb
      rw [translated_apply, bump_fixed_right (by linarith : 3 ≤ t + 3)]; ring

/-- Repeating the second element of the obstructing pair gives a bad family of every size
strictly greater than one. -/
theorem exists_bad_family (m : ℕ) (hm : 1 < m) : ∃ x : Fin m → diagonal,
    (∀ i, x i ≠ 1) ∧ ¬ ∃ y : diagonal, ∀ i, Subgroup.closure {x i, y} = ⊤ := by
  obtain ⟨a, b, ha, hb, hab⟩ := no_common_partner
  refine ⟨fun i => if i.val = 0 then a else b, ?_, ?_⟩
  · intro i
    by_cases hi : i.val = 0 <;> simp [hi, ha, hb]
  · rintro ⟨y, hy⟩
    exact hab y ⟨by simpa using hy ⟨0, by omega⟩, by simpa using hy ⟨1, hm⟩⟩

end ThompsonSpreadOne
