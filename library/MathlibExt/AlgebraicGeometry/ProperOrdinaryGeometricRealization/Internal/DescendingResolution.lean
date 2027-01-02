/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Resolving bounded-above complexes using a generating class

At degree `i` choose a cover of the pullback of the differential in the given complex along
the map from the already constructed cycles in degree `i+1`. The two projections give the
augmentation and the next differential. No projectivity of the covering terms is needed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingResolution

open _root_.CategoryTheory _root_.CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/- A choice, for each object, of an epimorphism onto it from an object of `P`. -/
structure Covers (P : ObjectProperty C) where
  /- The zero object lies in `P`. -/
  zero : P 0
  /- The object covering `X`. -/
  obj (X : C) : C
  /- The covering objects lie in `P`. -/
  good (X : C) : P (obj X)
  /- The epimorphism onto `X`. -/
  map (X : C) : obj X ⟶ X
  /- The map onto `X` is an epimorphism. -/
  epi (X : C) : Epi (map X)

variable {P : ObjectProperty C} (E : Covers P) (K : CochainComplex C ℤ) (n : ℤ)

private structure Cell (i : ℤ) (Z : Over (K.X (i + 1))) where
  obj : C
  toTarget : obj ⟶ K.X i
  toCycles : obj ⟶ Z.left
  square : toTarget ≫ K.d i (i + 1) = toCycles ≫ Z.hom

variable {K} in
private def syzygy {i : ℤ} {Z : Over (K.X (i + 1))} (c : Cell K i Z) : Over (K.X i) :=
  Over.mk (kernel.ι c.toCycles ≫ c.toTarget)

private def step (i : ℤ) (Z : Over (K.X (i + 1))) : Cell K i Z :=
  let T := pullback (K.d i (i + 1)) Z.hom
  ⟨E.obj T, E.map T ≫ pullback.fst _ _, E.map T ≫ pullback.snd _ _, by
    rw [Category.assoc, Category.assoc, pullback.condition]⟩

private def emptyCell (i : ℤ) (Z : Over (K.X (i + 1))) : Cell K i Z := ⟨0, 0, 0, by simp⟩

private def cycles (i : ℤ) : Over (K.X i) :=
  if _ : i ≤ n then syzygy (step E K i (cycles (i + 1))) else Over.mk (0 : 0 ⟶ K.X i)
termination_by (n + 1 - i).toNat
decreasing_by omega

private def cell (i : ℤ) := if i ≤ n then step E K i (cycles E K n (i + 1))
  else emptyCell K i (cycles E K n (i + 1))

private abbrev term (i : ℤ) := (cell E K n i).obj
private abbrev aug (i : ℤ) : term E K n i ⟶ K.X i := (cell E K n i).toTarget
private abbrev boundary (i : ℤ) : term E K n i ⟶ (cycles E K n (i + 1)).left :=
  (cell E K n i).toCycles

private theorem good (i : ℤ) : P (term E K n i) := by
  unfold term cell
  split
  · exact E.good _
  · exact E.zero

private theorem zero_term (i : ℤ) (hi : n < i) : IsZero (term E K n i) := by
  unfold term cell
  rw [ite_eq_right (not_le.mpr hi)]
  exact isZero_zero _

private theorem zero_cycles (i : ℤ) (hi : n < i) : IsZero (cycles E K n i).left := by
  rw [cycles, dite_eq_right (not_le.mpr hi)]
  exact isZero_zero _

private structure Identifies {A B D : C} (f : A ⟶ B) (a : A ⟶ D) (Z : Over D) where
  ι : Z.left ⟶ A
  mono : Mono ι
  vanishes : ι ≫ f = 0
  toTarget : ι ≫ a = Z.hom
  lift : ∀ {T : C} (g : T ⟶ A), g ≫ f = 0 → ∃ h : T ⟶ Z.left, h ≫ ι = g

private def identifies (i : ℤ) : Identifies (boundary E K n i) (aug E K n i) (cycles E K n i) := by
  by_cases hi : i ≤ n
  · have e : cycles E K n i = syzygy (cell E K n i) := by
      rw [cycles, dite_eq_left hi, cell, ite_eq_left hi]
    rw [e]
    exact ⟨kernel.ι _, inferInstance, kernel.condition _, rfl,
      fun g hg => ⟨kernel.lift _ g hg, kernel.lift_ι _ _ hg⟩⟩
  · have hz := zero_cycles E K n i (lt_of_not_ge hi)
    have ht := zero_term E K n i (lt_of_not_ge hi)
    exact ⟨0, ⟨fun _ _ _ => hz.eq_of_tgt _ _⟩, zero_comp, hz.eq_of_src _ _,
      fun _ _ => ⟨0, ht.eq_of_tgt _ _⟩⟩

private def diff (i : ℤ) : term E K n i ⟶ term E K n (i + 1) :=
  boundary E K n i ≫ (identifies E K n (i + 1)).ι

private theorem sq (i : ℤ) : diff E K n i ≫ diff E K n (i + 1) = 0 := by
  unfold diff
  rw [Category.assoc, ← Category.assoc (identifies E K n _).ι, Identifies.vanishes,
    zero_comp, comp_zero]

private abbrev complex : CochainComplex C ℤ :=
    CochainComplex.of (term E K n) (diff E K n) (sq E K n)

private theorem d_eq (i : ℤ) : (complex E K n).d i (i + 1) = diff E K n i :=
  CochainComplex.of_d _ _ _

private def augmentation : complex E K n ⟶ K where
  f := aug E K n
  comm' i j h := by
    obtain rfl : i + 1 = j := h
    rw [d_eq, diff, Category.assoc, Identifies.toTarget]
    exact (cell E K n i).square

variable [K.IsStrictlyLE n]

include E in
private theorem refine_step (i : ℤ) {A : C} (a : A ⟶ K.X i) (b : A ⟶ (cycles E K n (i + 1)).left)
    (e : a ≫ K.d i (i + 1) = b ≫ (cycles E K n (i + 1)).hom) :
    ∃ (B : C) (π : B ⟶ A) (_ : Epi π) (y : B ⟶ term E K n i),
      π ≫ a = y ≫ aug E K n i ∧ π ≫ b = y ≫ boundary E K n i := by
  by_cases hi : i ≤ n
  · let T := pullback (K.d i (i + 1)) (cycles E K n (i + 1)).hom
    obtain ⟨B, π, hp, y, hy⟩ := (epi_iff_surjective_up_to_refinements _).1 (E.epi T)
      (pullback.lift a b e)
    unfold term aug boundary cell
    rw [ite_eq_left hi]
    refine ⟨B, π, hp, y, ?_, ?_⟩
    · change π ≫ a = y ≫ E.map T ≫ pullback.fst _ _
      rw [← Category.assoc, ← hy, Category.assoc, pullback.lift_fst]
    · change π ≫ b = y ≫ E.map T ≫ pullback.snd _ _
      rw [← Category.assoc, ← hy, Category.assoc, pullback.lift_snd]
  · exact ⟨A, 𝟙 _, inferInstance, 0, (K.isZero_of_isStrictlyLE n i (by omega)).eq_of_tgt _ _,
      (zero_cycles E K n (i + 1) (by omega)).eq_of_tgt _ _⟩

omit [K.IsStrictlyLE n] in
private theorem lift_cycle (j : ℤ) {A : C} (x : A ⟶ (complex E K n).X j)
    (hx : x ≫ (complex E K n).d j (j + 1) = 0) :
    ∃ t : A ⟶ (cycles E K n j).left, t ≫ (identifies E K n j).ι = x := by
  apply (identifies E K n j).lift
  have := (identifies E K n (j + 1)).mono
  rw [← cancel_mono (identifies E K n (j + 1)).ι, zero_comp, Category.assoc]
  rw [d_eq] at hx
  exact hx

private theorem mono_map (i : ℤ) : Mono (homologyMap (augmentation E K n) (i + 1)) := by
  apply (mono_homologyMap_iff_up_to_refinements _ i (i + 1) (i + 1 + 1)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)).2
  intro A x hx y hy
  obtain ⟨t, ht⟩ := lift_cycle E K n _ x hx
  have e : y ≫ K.d i (i + 1) = t ≫ (cycles E K n (i + 1)).hom := by
    rw [← (identifies E K n _).toTarget, ← Category.assoc, ht]
    exact hy.symm
  obtain ⟨B, π, hp, u, _, h⟩ := refine_step E K n i y t e
  refine ⟨B, π, hp, u, ?_⟩
  rw [d_eq, diff, ← Category.assoc, ← h, Category.assoc, ht]

private theorem epi_map (i : ℤ) : Epi (homologyMap (augmentation E K n) (i + 1)) := by
  apply (epi_homologyMap_iff_up_to_refinements _ i (i + 1) (i + 1 + 1)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)).2
  intro A y hy
  obtain ⟨B, π, hp, u, h, h'⟩ := refine_step E K n (i + 1) y 0 (by rw [hy, zero_comp])
  refine ⟨B, π, hp, u, ?_, 0, ?_⟩
  · rw [d_eq, diff, ← Category.assoc, ← h', comp_zero, zero_comp]
  · rw [zero_comp, add_zero]
    exact h

include E in
/- A complex bounded above has a resolution by objects of `P`, with the same bound. -/
theorem exists_resolution : ∃ (W : CochainComplex C ℤ) (t : W ⟶ K),
    QuasiIso t ∧ W.IsStrictlyLE n ∧ ∀ i, P (W.X i) := by
  refine ⟨complex E K n, augmentation E K n, ?_, (CochainComplex.isStrictlyLE_iff _ _).2
    (zero_term E K n), good E K n⟩
  rw [quasiIso_iff]
  intro j
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, j = i + 1 := ⟨j - 1, by omega⟩
  have := mono_map E K n i
  have := epi_map E K n i
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).2 (isIso_of_mono_of_epi _)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingResolution
