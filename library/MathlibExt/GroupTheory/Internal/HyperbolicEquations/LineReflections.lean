/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LineImage
import Mathlib.Tactic.Linarith

/-!
# Finitely many orbits of centres of reflections
-/

@[expose] public section

open Set MulAction

namespace MathlibExt.GroupTheory.Shortening.Internal.LineCoordinates

variable {G T : Type*} [Group G] {L : Submodule ℤ ℝ} [Module.Finite ℤ L]
  (D : LineCoordinates G L)

private theorem shifts_mod_two : ∃ R : Set L, R.Finite ∧ ∀ g : D.positive,
    ∃ y ∈ R, ∃ u : D.positive, D.offset g = y + (D.offset u + D.offset u) := by
  have := D.shifts_fg
  let A := D.shifts.range
  let B := (powMonoidHom (α := A) 2).range
  have : B.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg A (by decide : 2 ≠ 0)
  let r (x : A ⧸ B) := (Quotient.out x : A)
  let v (x : A ⧸ B) := (r x).val.toAdd
  refine ⟨range v, finite_range v, fun g => ?_⟩
  let a : A := D.shifts.rangeRestrict g
  let x : A ⧸ B := QuotientGroup.mk a
  have hm : (r x)⁻¹ * a ∈ B := QuotientGroup.eq.mp (Quotient.out_eq x)
  obtain ⟨u, hu⟩ := hm
  obtain ⟨z, rfl⟩ := D.shifts.rangeRestrict_surjective u
  change (D.shifts.rangeRestrict z) ^ 2 = (r x)⁻¹ * a at hu
  rw [pow_two, eq_inv_mul_iff_mul_eq] at hu
  exact ⟨v x, mem_range_self _, z, congrArg (fun t : A => t.val.toAdd) hu.symm⟩

-- Reflection centres belong to finitely many translation orbits.
private theorem reflection_centres : ∃ S : Set ℝ, S.Finite ∧ ∀ g : G, D.flip g = true →
    ∃ t ∈ S, ∃ u : D.positive, (D.offset g : ℝ) = 2 * ((D.offset u : ℝ) + t) := by
  by_cases h : ∃ r : G, D.flip r = true
  · obtain ⟨r, hr⟩ := h
    obtain ⟨R, hR, hh⟩ := D.shifts_mod_two
    let c (y : L) := ((y : ℝ) + D.offset r) / 2
    refine ⟨c '' R, hR.image _, fun g hg => ?_⟩
    have hm : g * r⁻¹ ∈ D.positive := by
      change D.flip _ = false
      simp [D.flip_mul, D.flip_inv, hg, hr]
    obtain ⟨y, hy, u, he⟩ := hh ⟨g * r⁻¹, hm⟩
    change D.offset (g * r⁻¹) = _ at he
    rw [D.offset_mul, hg, ite_eq_left rfl, D.offset_inv, hr, ite_eq_left rfl] at he
    have hh' := congrArg (fun z : L => (z : ℝ)) he
    simp only [Submodule.coe_add, Submodule.coe_neg] at hh'
    exact ⟨c y, mem_image_of_mem _ hy, u, by unfold c; linarith⟩
  · exact ⟨∅, finite_empty, fun g hg => (h ⟨g, hg⟩).elim⟩

variable [MetricSpace T] [MulAction G T] {l : ℝ → T} {D}

omit [Module.Finite ℤ L] [MetricSpace T] in
-- The kernel fixes every point on the parametrized line.
theorem Models.null_fixes (h : D.Models l) (t : ℝ) : D.nullGroup ≤ stabilizer G (l t) := by
  intro g hg
  obtain ⟨hf, ho⟩ := (D.mem_null g).mp hg
  change g • l t = l t
  simp [h g t, hf, ho]

-- Every point stabilizer on the line is contained in a translate of one of finitely many
-- point stabilizers.
theorem Models.point_orbits (h : D.Models l) (hl : Isometry l) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ t : ℝ, ∃ s ∈ S, ∃ g : G,
      stabilizer G (l t) ≤ stabilizer G (g • l s) := by
  obtain ⟨S, hf, hs⟩ := D.reflection_centres
  refine ⟨insert 0 S, hf.insert _, fun t => ?_⟩
  have hx := h.fixes hl (A := stabilizer G (l t)) (t := t) (fun _ hx => hx)
  by_cases he : ∃ g ∈ stabilizer G (l t), D.flip g = true
  · obtain ⟨g, hg, hflip⟩ := he
    obtain ⟨s, h₁, u, h₂⟩ := hs g hflip
    have hu : D.flip u.val = false := u.property
    have h₃ := hx g hg
    rw [hflip, ite_eq_left rfl] at h₃
    refine ⟨s, mem_insert_of_mem _ h₁, u.val, ?_⟩
    rw [h u.val s, hu, ite_eq_right (by decide : false ≠ true),
      show (D.offset u.val : ℝ) + s = t by linarith]
  · push Not at he
    refine ⟨0, mem_insert _ _, 1, ?_⟩
    rw [one_smul]
    refine le_trans ?_ (h.null_fixes 0)
    intro g hg
    rw [D.mem_null]
    have hh := hx g hg
    rw [ite_eq_right (he g hg)] at hh
    exact ⟨Bool.eq_false_iff.mpr (he g hg), Subtype.ext hh⟩

end MathlibExt.GroupTheory.Shortening.Internal.LineCoordinates
