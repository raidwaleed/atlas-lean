/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Contractible
import MathlibExt.Topology.Homotopy.DiskCylinderRetraction
import Mathlib.Tactic

/-! # Filling a cell cylinder from a nullhomotopy of its compact boundary

The face quotient is a specialization of the gluing method in #50635,
`Topology/CWComplex/RelativeDiskFamilies.lean`.
-/
noncomputable section
open Set Function Metric Topology unitInterval ContinuousMap

namespace CWContraction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "D" V:arg => closedBall (0 : V) 1
local notation "S" V:arg => sphere (0 : V) 1
variable {Y : Type*} [TopologicalSpace Y]

omit [FiniteDimensional ℝ E] in
/-- A nullhomotopic map from the unit sphere of a real normed space to a topological space
extends over the closed ball. Adapted from `DiskFamily.fill_null` in `CWFamilyConnectivity.lean`. -/
private lemma ball_fill (f : C(S E, Y)) (hf : f.Nullhomotopic) :
    ∃ g : C(D E, Y), ∀ t : S E, g ⟨t.val, sphere_subset_closedBall t.2⟩ = f t := by
  let B : Set (D E) := {z | ‖z.val‖ = 1}
  let rim : C(B, S E) := ⟨fun z ↦ ⟨z.val.val, mem_sphere_zero_iff_norm.mpr z.2⟩,
    continuous_subtype_val.subtype_val.subtype_mk _⟩
  obtain ⟨y, ⟨H⟩⟩ := hf.comp_left rim
  obtain ⟨G, _, hG⟩ := Metric.UnitBallCylinder.sphere_hasHomotopyExtensionProperty E Y
    (ContinuousMap.const _ y) H.symm.toContinuousMap H.symm.apply_zero
  refine ⟨G.comp (.prodMk (.const _ 1) (.id _)), fun t ↦ ?_⟩
  let z : B := ⟨⟨t.val, sphere_subset_closedBall t.2⟩, norm_eq_of_mem_sphere t⟩
  exact (hG 1 z).trans (H.symm.apply_one z)

private def axis (t : I) : ℝ := 2 * t.val - 1

private lemma abs_axis (t : I) : |axis t| ≤ 1 :=
  abs_le.mpr ⟨by unfold axis; linarith [t.2.1], by unfold axis; linarith [t.2.2]⟩

private lemma axis_inj : Injective axis := fun s t h ↦ Subtype.ext (by unfold axis at h; linarith)

private lemma axis_zero : axis 0 = -1 := by norm_num [axis]

private lemma axis_one : axis 1 = 1 := by norm_num [axis]

private def cap (t : I) (ht : |axis t| = 1) (x : D E) : S (ℝ × E) :=
  ⟨(axis t, x.val), by rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, ht,
    max_eq_left (mem_closedBall_zero_iff.mp x.2)]⟩

private def side (p : I × S E) : S (ℝ × E) :=
  ⟨(axis p.1, p.2.val), by rw
    [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, norm_eq_of_mem_sphere p.2,
    max_eq_right (abs_axis p.1)]⟩

private def faces (E : Type*) [NormedAddCommGroup E] : C(D E ⊕ D E ⊕ (I × S E), S (ℝ × E)) := by
  let a : D E → S (ℝ × E) := cap 0 (by rw [axis_zero, abs_neg, abs_one])
  let b : D E → S (ℝ × E) := cap 1 (by rw [axis_one, abs_one])
  have ca : Continuous a := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have cb : Continuous b := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have cs : Continuous (side (E := E)) := by apply Continuous.subtype_mk; unfold axis; fun_prop
  exact ⟨Sum.elim a (Sum.elim b side), ca.sumElim (cb.sumElim cs)⟩
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma faces_onto : Surjective (faces E) := by
  rintro ⟨⟨t, x⟩, ht⟩; rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs] at ht
  have atmost := max_le_iff.mp ht.le
  have hx : x ∈ D E := mem_closedBall_zero_iff.mpr atmost.2
  by_cases h : |t| = 1
  · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h | h
    · exact ⟨Sum.inr (Sum.inl ⟨x, hx⟩), Subtype.ext (Prod.ext (axis_one.trans h.symm) rfl)⟩
    · exact ⟨Sum.inl ⟨x, hx⟩, Subtype.ext (Prod.ext (axis_zero.trans h.symm) rfl)⟩
  · have hy : ‖x‖ = 1 := by
      rcases le_total |t| ‖x‖ with u | u
      · simpa [max_eq_right u] using ht
      · exact (h ((max_eq_left u).symm.trans ht)).elim
    let s : I := ⟨(t + 1) / 2, by have u := abs_le.mp atmost.1; constructor <;> linarith [u.1, u.2]⟩
    exact ⟨Sum.inr (Sum.inr (s, ⟨x, mem_sphere_zero_iff_norm.mpr hy⟩)), Subtype.ext (Prod.ext
      (by change 2 * ((t + 1) / 2) - 1 = t; ring) rfl)⟩

private def cylinder (p : D E × I) : D (ℝ × E) :=
  ⟨(axis p.2, p.1.val), mem_closedBall_zero_iff.mpr (max_le (abs_axis _)
    (mem_closedBall_zero_iff.mp p.1.2))⟩

/-- **Extending a path family over a cell with both ends prescribed.**
Let $E$ be a finite-dimensional real normed space. Given two maps from its closed unit
ball, prescribe a path between their values at each boundary point, continuously in that
point. If every map from the unit sphere of $\mathbb R\times E$ with its maximum norm
to the target is nullhomotopic, the paths extend across the ball with both ends unchanged.

Source: Derived here in connection with A. Hatcher, *Algebraic Topology*, author's online
edition, §4.1, Exercise 11, pp. 358–359
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem tracks_on_disk (ends : Bool → C(D E, Y)) (s : C(S E, C(I, Y)))
    (h₀ : ∀ a : S E, s a 0 = ends false ⟨a.val, sphere_subset_closedBall a.2⟩)
    (h₁ : ∀ a : S E, s a 1 = ends true ⟨a.val, sphere_subset_closedBall a.2⟩)
    (null : ∀ f : C(S (ℝ × E), Y), f.Nullhomotopic) :
    ∃ G : C(D E, C(I, Y)), (∀ a : S E, G ⟨a.val, sphere_subset_closedBall a.2⟩ = s a) ∧
      ∀ x, G x 0 = ends false x ∧ G x 1 = ends true x := by
  let q := faces E
  have hq := q.continuous.isClosedMap.isQuotientMap q.continuous faces_onto
  let u := s.uncurry.comp ContinuousMap.prodSwap
  let v := Sum.elim (ends false) (Sum.elim (ends true) u)
  let f : C(_, Y) :=
    ⟨v, (ends false).continuous.sumElim ((ends true).continuous.sumElim u.continuous)⟩
  have fac : FactorsThrough f q := by
    rintro (a | b | ⟨t, c⟩) (a' | b' | ⟨t', c'⟩) eq <;> have ht :=
      congrArg (fun z : S (ℝ × E) ↦ z.val.1) eq <;> have hx :=
      congrArg (fun z : S (ℝ × E) ↦ z.val.2) eq
    · exact congrArg (ends false) (Subtype.ext hx)
    · exact (zero_ne_one (axis_inj ht)).elim
    · obtain rfl : t' = 0 := (axis_inj ht).symm
      exact (congrArg (ends false) (Subtype.ext hx)).trans (h₀ c').symm
    · exact (one_ne_zero (axis_inj ht)).elim
    · exact congrArg (ends true) (Subtype.ext hx)
    · obtain rfl : t' = 1 := (axis_inj ht).symm
      exact (congrArg (ends true) (Subtype.ext hx)).trans (h₁ c').symm
    · obtain rfl : t = 0 := axis_inj ht; exact (h₀ c).trans (congrArg (ends false) (Subtype.ext hx))
    · obtain rfl : t = 1 := axis_inj ht; exact (h₁ c).trans (congrArg (ends true) (Subtype.ext hx))
    · obtain rfl : t = t' := axis_inj ht; obtain rfl : c = c' := Subtype.ext hx; rfl
  let F := hq.lift f fac
  obtain ⟨g, hg⟩ := ball_fill F (null F)
  have cc : Continuous (cylinder (E := E)) := by apply Continuous.subtype_mk; unfold axis; fun_prop
  let G := (g.comp ⟨cylinder, cc⟩).curry
  have read (a) : g ⟨(q a).val, sphere_subset_closedBall (q a).2⟩ = f a :=
    (hg (q a)).trans (DFunLike.congr_fun (hq.lift_comp f fac) a)
  exact ⟨G, fun a ↦ ContinuousMap.ext fun t ↦ read (.inr (.inr (t, a))), fun x ↦ ⟨read
    (.inl x), read (.inr (.inl x))⟩⟩

end CWContraction
end
