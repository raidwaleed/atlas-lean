/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.JointCycles
public import MathlibExt.Algebra.Homology.MixedComplex.Functoriality

/-!
# Coefficient comparisons for joint cycles

An additive functor sends the two vanishing equations of a joint cycle to
vanishing equations in the coefficient mixed complex. This gives a canonical
comparison of joint kernels without a kernel-preservation assumption. The
comparison respects mixed-complex maps and arbitrary natural transformations
of additive coefficient functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace MixedComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E]

/-- The coefficient comparison for the joint kernel of b and B. -/
def jointCyclesCoefficientComparison (F : C ⥤ D) [F.Additive]
    (M : MixedComplex C) (n : ℕ) :
    F.obj (jointCycles M n) ⟶ jointCycles (F.mapMixedComplex.obj M) n :=
  kernel.lift (jointCyclesArrow (F.mapMixedComplex.obj M) n)
    (F.map (kernel.ι (jointCyclesArrow M n))) (by
      let N := F.mapMixedComplex.obj M
      let X := N.underlying.X n
      let Y := N.underlying.X ((ComplexShape.down ℕ).next n)
      let Z := N.underlying.X (n + 1)
      let ι : F.obj (jointCycles M n) ⟶ X := F.map (kernel.ι (jointCyclesArrow M n))
      let d : X ⟶ Y := N.underlying.d n ((ComplexShape.down ℕ).next n)
      let B : X ⟶ Z := N.B n
      have hd : ι ≫ d = 0 := by
        change F.map (kernel.ι (jointCyclesArrow M n)) ≫
          F.map (M.underlying.d n ((ComplexShape.down ℕ).next n)) = 0
        rw [← F.map_comp, jointCycles_ι_d, F.map_zero]
      have hB : ι ≫ B = 0 := by
        change F.map (kernel.ι (jointCyclesArrow M n)) ≫ F.map (M.B n) = 0
        rw [← F.map_comp, jointCycles_ι_B, F.map_zero]
      change ι ≫ (prod.lift d B : X ⟶ Y ⨯ Z) = 0
      apply Limits.prod.hom_ext
      · let π : Y ⨯ Z ⟶ Y := prod.fst
        have hπ : prod.lift d B ≫ π = d := Limits.prod.lift_fst d B
        have hz : (0 : F.obj (jointCycles M n) ⟶ Y ⨯ Z) ≫ π = 0 := Limits.zero_comp
        exact Eq.trans (Category.assoc ι (prod.lift d B) π)
          (Eq.trans (congrArg (fun f : X ⟶ Y => ι ≫ f) hπ) (Eq.trans hd hz.symm))
      · let π : Y ⨯ Z ⟶ Z := prod.snd
        have hπ : prod.lift d B ≫ π = B := Limits.prod.lift_snd d B
        have hz : (0 : F.obj (jointCycles M n) ⟶ Y ⨯ Z) ≫ π = 0 := Limits.zero_comp
        exact Eq.trans (Category.assoc ι (prod.lift d B) π)
          (Eq.trans (congrArg (fun f : X ⟶ Z => ι ≫ f) hπ) (Eq.trans hB hz.symm)))

/-- The coefficient comparison retains the image of the joint-cycle inclusion. -/
@[reassoc (attr := simp)]
lemma jointCyclesCoefficientComparison_ι (F : C ⥤ D) [F.Additive]
    (M : MixedComplex C) (n : ℕ) :
    jointCyclesCoefficientComparison F M n ≫
        kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj M) n) =
      F.map (kernel.ι (jointCyclesArrow M n)) := by
  unfold jointCyclesCoefficientComparison
  exact Limits.kernel.lift_ι (jointCyclesArrow (F.mapMixedComplex.obj M) n)
    (F.map (kernel.ι (jointCyclesArrow M n))) _

/-- Coefficient comparison commutes with mixed-complex maps. -/
lemma jointCyclesCoefficientComparison_naturality (F : C ⥤ D) [F.Additive]
    {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    F.map (jointCyclesMap f n) ≫ jointCyclesCoefficientComparison F N n =
      jointCyclesCoefficientComparison F M n ≫
        jointCyclesMap (F.mapMixedComplex.map f) n := by
  let ι := kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj N) n)
  apply (cancel_mono ι).1
  have hLeft :
      (F.map (jointCyclesMap f n) ≫ jointCyclesCoefficientComparison F N n) ≫ ι =
        F.map (kernel.ι (jointCyclesArrow M n)) ≫ F.map (f.underlying.f n) := by
    rw [Category.assoc, jointCyclesCoefficientComparison_ι]
    have hCycle := congrArg (fun k : jointCycles M n ⟶ N.underlying.X n => F.map k)
      (jointCyclesMap_ι f n)
    exact Eq.trans (F.map_comp (jointCyclesMap f n) (kernel.ι (jointCyclesArrow N n))).symm
      (Eq.trans hCycle (F.map_comp (kernel.ι (jointCyclesArrow M n)) (f.underlying.f n)))
  have hComponent :
      (F.mapMixedComplex.map f).underlying.f n = F.map (f.underlying.f n) := rfl
  have hRight :
      (jointCyclesCoefficientComparison F M n ≫
        jointCyclesMap (F.mapMixedComplex.map f) n) ≫ ι =
        F.map (kernel.ι (jointCyclesArrow M n)) ≫ F.map (f.underlying.f n) := by
    rw [Category.assoc, jointCyclesMap_ι, ← Category.assoc,
      jointCyclesCoefficientComparison_ι, hComponent]
    rfl
  exact Eq.trans hLeft hRight.symm

/-- Joint-cycle coefficient comparisons form a natural transformation. -/
def jointCyclesCoefficientNatTrans (F : C ⥤ D) [F.Additive] (n : ℕ) :
    jointCyclesFunctor C n ⋙ F ⟶ F.mapMixedComplex ⋙ jointCyclesFunctor D n where
  app M := jointCyclesCoefficientComparison F M n
  naturality {_M _N} f := jointCyclesCoefficientComparison_naturality F f n

/-- A transformation of coefficient functors commutes with joint-cycle comparison. -/
lemma jointCyclesCoefficientComparison_transformation
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)
    (M : MixedComplex C) (n : ℕ) :
    α.app (jointCycles M n) ≫ jointCyclesCoefficientComparison G M n =
      jointCyclesCoefficientComparison F M n ≫
        jointCyclesMap (α.mapMixedComplex.app M) n := by
  apply (cancel_mono
    (kernel.ι (jointCyclesArrow (G.mapMixedComplex.obj M) n))).1
  rw [Category.assoc, jointCyclesCoefficientComparison_ι,
    Category.assoc, jointCyclesMap_ι, ← Category.assoc,
    jointCyclesCoefficientComparison_ι]
  change α.app (jointCycles M n) ≫ G.map (kernel.ι (jointCyclesArrow M n)) =
    F.map (kernel.ι (jointCyclesArrow M n)) ≫ α.app (M.underlying.X n)
  exact (α.naturality (kernel.ι (jointCyclesArrow M n))).symm

/-- The two coefficient routes agree after the canonical functor-composition comparison. -/
lemma jointCyclesCoefficientComparison_comp
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
    [F.Additive] [G.Additive] [H.Additive] (e : F ⋙ G ≅ H)
    (M : MixedComplex C) (n : ℕ) :
    (G.map (jointCyclesCoefficientComparison F M n) ≫
        jointCyclesCoefficientComparison G (F.mapMixedComplex.obj M) n) ≫
      jointCyclesMap ((Functor.mapMixedComplexCompIso e).hom.app M) n =
      e.hom.app (jointCycles M n) ≫ jointCyclesCoefficientComparison H M n := by
  let ι := kernel.ι (jointCyclesArrow M n)
  let ιF := kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj M) n)
  let ιFG := kernel.ι (jointCyclesArrow (G.mapMixedComplex.obj (F.mapMixedComplex.obj M)) n)
  let ιH := kernel.ι (jointCyclesArrow (H.mapMixedComplex.obj M) n)
  let cF := jointCyclesCoefficientComparison F M n
  let cG := jointCyclesCoefficientComparison G (F.mapMixedComplex.obj M) n
  let cH := jointCyclesCoefficientComparison H M n
  let φ : G.mapMixedComplex.obj (F.mapMixedComplex.obj M) ⟶ H.mapMixedComplex.obj M :=
    (Functor.mapMixedComplexCompIso e).hom.app M
  apply (cancel_mono ιH).1
  have hComponent : φ.underlying.f n = e.hom.app (M.underlying.X n) := rfl
  have hφ : jointCyclesMap φ n ≫ ιH = ιFG ≫ e.hom.app (M.underlying.X n) :=
    Eq.trans (jointCyclesMap_ι φ n) (congrArg (fun k => ιFG ≫ k) hComponent)
  have hG : cG ≫ ιFG = G.map ιF :=
    jointCyclesCoefficientComparison_ι G (F.mapMixedComplex.obj M) n
  have hF : cF ≫ ιF = F.map ι :=
    jointCyclesCoefficientComparison_ι F M n
  have hMapped : (G.map cF ≫ cG) ≫ ιFG = G.map (F.map ι) := by
    rw [Category.assoc (G.map cF) cG ιFG, hG]
    exact Eq.trans (G.map_comp cF ιF).symm
      (congrArg (fun k : F.obj (jointCycles M n) ⟶
        (F.mapMixedComplex.obj M).underlying.X n => G.map k) hF)
  have hLeft :
      ((G.map cF ≫ cG) ≫ jointCyclesMap φ n) ≫ ιH =
        G.map (F.map ι) ≫ e.hom.app (M.underlying.X n) := by
    rw [Category.assoc (G.map cF ≫ cG) (jointCyclesMap φ n) ιH, hφ]
    exact Eq.trans (Category.assoc (G.map cF ≫ cG) ιFG (e.hom.app (M.underlying.X n))).symm
      (congrArg (fun k : G.obj (F.obj (jointCycles M n)) ⟶
        (G.mapMixedComplex.obj (F.mapMixedComplex.obj M)).underlying.X n =>
          k ≫ e.hom.app (M.underlying.X n)) hMapped)
  have hNat :
      G.map (F.map ι) ≫ e.hom.app (M.underlying.X n) =
        e.hom.app (jointCycles M n) ≫ H.map ι :=
    e.hom.naturality ι
  have hRight :
      (e.hom.app (jointCycles M n) ≫ cH) ≫ ιH =
        e.hom.app (jointCycles M n) ≫ H.map ι :=
    Eq.trans (Category.assoc (e.hom.app (jointCycles M n)) cH ιH)
      (congrArg (fun k => e.hom.app (jointCycles M n) ≫ k)
        (jointCyclesCoefficientComparison_ι H M n))
  exact Eq.trans hLeft (Eq.trans hNat hRight.symm)

end MixedComplex
