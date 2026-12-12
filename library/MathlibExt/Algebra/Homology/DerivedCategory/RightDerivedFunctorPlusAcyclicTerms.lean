/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusAcyclicSingle
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusLeftTExact
public import MathlibExt.Algebra.Homology.CochainComplex.StupidCutSequence
public import MathlibExt.Algebra.Homology.CochainComplex.PlusMappingConeTriangle
public import MathlibExt.CategoryTheory.Triangulated.NatTransTriangle
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
meta import Lean.Elab.Tactic.Omega

/-!
# The bounded-derived unit on complexes of acyclic terms

Let `F : C → D` be an additive left exact functor between abelian categories,
where `C` has enough injectives and both derived categories are chosen. If a
cochain complex is supported in a finite interval and every term is acyclic
for the positive ordinary right-derived functors of `F`, its bounded-derived
unit is an isomorphism.

The induction uses the degreewise-split stupid-cut sequence. Its cone maps
to the prefix by the canonical short-complex map. Both this map and its
image under `F` are quasi-isomorphisms: the latter follows from the mapped
degreewise splittings, without an assumption that `F` preserves arbitrary
quasi-isomorphisms. The distinguished cone triangle then propagates the
same derived-unit components from the tail and prefix to the middle term.

For a bounded-below complex, degree `i` is reduced to the finite prefix through
`i+1`. The complementary tail begins at `i+2`, so both of its adjacent
cohomology groups vanish, before and after applying the right-derived functor.
The long exact sequence and unit naturality give the result without a
continuity or colimit assumption.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v u' v' w w'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

private def unitSourceComparison :
    F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      HomotopyCategory.Plus.quotient C ⋙
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) :=
  isoWhiskerLeft F.mapCochainComplexPlus (DerivedCategory.Plus.quotientCompQhIso D).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight F.quotientCompMapHomotopyCategoryPlusIso.symm DerivedCategory.Plus.Qh ≪≫
    Functor.associator _ _ _

private def unitTargetComparison :
    HomotopyCategory.Plus.quotient C ⋙
        (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus) ≅
      DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (DerivedCategory.Plus.quotientCompQhIso C) F.rightDerivedFunctorPlus

private theorem isIso_unit_iff_unith (K : CochainComplex.Plus C) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) ↔
      IsIso (F.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.quotient C).obj K)) := by
  let Qh := HomotopyCategory.Plus.quotient C
  let QD : HomotopyCategory.Plus D ⥤ DerivedCategory.Plus D := DerivedCategory.Plus.Qh
  let R := F.rightDerivedFunctorPlus
  let a := (unitSourceComparison F).app K
  let b := (unitTargetComparison F).app K
  let u := F.rightDerivedFunctorPlusUnit.app K
  let t := F.rightDerivedFunctorPlusUnith.app (Qh.obj K)
  let X := QD.obj ((HomotopyCategory.Plus.quotient D).obj (F.mapCochainComplexPlus.obj K))
  let Y := QD.obj (F.mapHomotopyCategoryPlus.obj (Qh.obj K))
  let p := (DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj K)
  let q : X ⟶ Y := QD.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K)
  let w := R.map ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K)
  have hu : u = p ≫ q ≫ t ≫ w := F.rightDerivedFunctorPlusUnit_app K
  have ha : a.hom = p ≫ q := by
    change p ≫ 𝟙 X ≫ q ≫ 𝟙 Y = p ≫ q
    exact Eq.trans (congrArg (fun k : X ⟶ Y => p ≫ 𝟙 X ≫ k) (Category.comp_id q))
      (congrArg (fun k : X ⟶ Y => p ≫ k) (Category.id_comp q))
  have hb : b.hom = w := by
    change 𝟙 _ ≫ w = w
    exact Category.id_comp w
  have h : u = a.hom ≫ t ≫ b.hom :=
    Eq.trans hu (Eq.trans (Category.assoc p q (t ≫ w)).symm
      (Eq.trans (congrArg (fun k => k ≫ t ≫ w) ha.symm)
        (congrArg (fun k => a.hom ≫ t ≫ k) hb.symm)))
  change IsIso u ↔ IsIso t
  constructor
  · intro hK
    letI : IsIso (a.hom ≫ t ≫ b.hom) := Eq.mp (congrArg (fun k => IsIso k) h) hK
    letI : IsIso (t ≫ b.hom) := IsIso.of_isIso_comp_left a.hom (t ≫ b.hom)
    exact IsIso.of_isIso_comp_right t b.hom
  · intro hK
    let et := @CategoryTheory.asIso (DerivedCategory.Plus D) _ _ _ t hK
    let e := a ≪≫ et ≪≫ b
    have he : u = e.hom := h
    exact Eq.mpr (congrArg (fun k => IsIso k) he) e.isIso_hom

private theorem isIso_unit_of_quasiIso_pair {K L : CochainComplex.Plus C}
    (f : K ⟶ L) [QuasiIso f.hom]
    [QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f.hom)]
    [IsIso (F.rightDerivedFunctorPlusUnit.app L)] :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  let A := F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q
  let B := DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus
  let u := F.rightDerivedFunctorPlusUnit.app K
  let v := F.rightDerivedFunctorPlusUnit.app L
  let p := A.map f
  let q := B.map f
  have hp : IsIso p :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D)
      (F.mapCochainComplexPlus.map f) (inferInstanceAs
        (QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f.hom)))
  have hQ : IsIso (DerivedCategory.Plus.Q.map f) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
      f (inferInstanceAs (QuasiIso f.hom))
  let eQ := @CategoryTheory.asIso (DerivedCategory.Plus C) _ _ _ (DerivedCategory.Plus.Q.map f) hQ
  letI : IsIso q := (F.rightDerivedFunctorPlus.mapIso eQ).isIso_hom
  have h : p ≫ v = u ≫ q := F.rightDerivedFunctorPlusUnit.naturality f
  let eP := @CategoryTheory.asIso (DerivedCategory.Plus D) _ _ _ p hp
  let eV := @CategoryTheory.asIso (DerivedCategory.Plus D) _ _ _ v
    (inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app L)))
  have he : (eP ≪≫ eV).hom = u ≫ q := h
  letI : IsIso (u ≫ q) := Eq.mp (congrArg (fun k => IsIso k) he) (eP ≪≫ eV).isIso_hom
  exact IsIso.of_isIso_comp_right u q

private theorem acyclic_stupidTrunc {ι : Type*} {c : ComplexShape ι}
    (K : CochainComplex C ℤ) (e : c.Embedding (.up ℤ)) [e.IsRelIff]
    (hK : ∀ (i : ℤ) (n : ℕ), IsZero ((F.rightDerived (n + 1)).obj (K.X i))) :
    ∀ (i : ℤ) (n : ℕ),
      IsZero ((F.rightDerived (n + 1)).obj ((K.stupidTrunc e).X i)) := by
  intro i n
  by_cases hi : ∃ j, e.f j = i
  · obtain ⟨j, hj⟩ := hi
    exact IsZero.of_iso (hK i n)
      ((F.rightDerived (n + 1)).mapIso (K.stupidTruncXIso e hj))
  · have hz : IsZero ((K.stupidTrunc e).X i) :=
      K.isZero_stupidTrunc_X e i (fun j hj => hi ⟨j, hj⟩)
    letI : Injective ((K.stupidTrunc e).X i) := hz.injective
    exact F.isZero_rightDerived_obj_injective_succ n ((K.stupidTrunc e).X i)

/-- An additive left exact functor has invertible bounded-derived unit on a complex
supported in `[a, a+n]` when each original term is acyclic for its positive
ordinary right-derived functors. No exactness on arbitrary complexes is assumed. -/
theorem isIso_rightDerivedFunctorPlusUnit_of_finite_acyclic_terms
    [PreservesFiniteLimits F] (a : ℤ) (n : ℕ) (K : CochainComplex.Plus C)
    [K.obj.IsStrictlyGE a] [K.obj.IsStrictlyLE (a + n)]
    (hK : ∀ (i : ℤ) (r : ℕ), IsZero ((F.rightDerived (r + 1)).obj (K.obj.X i))) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  induction n generalizing K with
  | zero =>
      have hBound : CochainComplex.IsStrictlyLE K.obj (a + ((0 : ℕ) : ℤ)) :=
        inferInstance
      have hDegree : a + ((0 : ℕ) : ℤ) = a := add_zero a
      letI : CochainComplex.IsStrictlyLE K.obj a :=
        Eq.mp (congrArg (fun k : ℤ => CochainComplex.IsStrictlyLE K.obj k) hDegree) hBound
      exact F.isIso_rightDerivedFunctorPlusUnit_of_single_support K a (hK a)
  | succ n ih =>
      let b : ℤ := a + (n + 1 : ℕ)
      let S := CochainComplex.stupidCutSequence K.obj b
      let T : CochainComplex.Plus C :=
        ⟨CochainComplex.stupidTail K.obj b, ⟨b, inferInstance⟩⟩
      let P : CochainComplex.Plus C :=
        ⟨CochainComplex.stupidPrefix K.obj (b - 1), ⟨a, inferInstance⟩⟩
      let f : T ⟶ K := ObjectProperty.homMk S.f
      let u : CochainComplex.Plus.mappingCone f ⟶ P :=
        ObjectProperty.homMk (CochainComplex.mappingCone.descShortComplex S)
      have hb : b - 1 = a + (n : ℤ) := by dsimp [b]; omega
      letI : T.obj.IsStrictlyGE b := inferInstanceAs
        ((CochainComplex.stupidTail K.obj b).IsStrictlyGE b)
      letI : T.obj.IsStrictlyLE b := inferInstanceAs
        ((CochainComplex.stupidTail K.obj b).IsStrictlyLE b)
      letI : P.obj.IsStrictlyGE a := inferInstanceAs
        ((CochainComplex.stupidPrefix K.obj (b - 1)).IsStrictlyGE a)
      letI : P.obj.IsStrictlyLE (a + (n : ℤ)) := by
        simpa only [← hb] using (inferInstanceAs
          ((CochainComplex.stupidPrefix K.obj (b - 1)).IsStrictlyLE (b - 1)))
      letI : IsIso (F.rightDerivedFunctorPlusUnit.app T) :=
        F.isIso_rightDerivedFunctorPlusUnit_of_single_support T b
          (acyclic_stupidTrunc F K.obj (ComplexShape.embeddingUpIntGE b) hK b)
      letI : IsIso (F.rightDerivedFunctorPlusUnit.app P) :=
        ih P (acyclic_stupidTrunc F K.obj (ComplexShape.embeddingUpIntLE (b - 1)) hK)
      letI : QuasiIso u.hom :=
        CochainComplex.mappingCone.quasiIso_descShortComplex
          (CochainComplex.stupidCutSequence_shortExact K.obj b)
      letI : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map u.hom) := by
        letI : QuasiIso (CochainComplex.mappingCone.descShortComplex
            (S.map (F.mapHomologicalComplex (.up ℤ)))) :=
          CochainComplex.mappingCone.quasiIso_descShortComplex
            (CochainComplex.mappedStupidCutSequence_shortExact F K.obj b)
        change QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map
          (CochainComplex.mappingCone.descShortComplex S))
        rw [← CochainComplex.mappingCone.mapHomologicalComplexIso_hom_descShortComplex F S]
        infer_instance
      letI : IsIso (F.rightDerivedFunctorPlusUnit.app
          (CochainComplex.Plus.mappingCone f)) := isIso_unit_of_quasiIso_pair F u
      apply (isIso_unit_iff_unith F K).2
      exact F.rightDerivedFunctorPlusUnith.isIso_app_middle_of_distinguished
        (CochainComplex.Plus.mappingConeTriangleh f)
        (CochainComplex.Plus.mappingConeTriangleh_distinguished f)
        ((isIso_unit_iff_unith F T).1 inferInstance)
        ((isIso_unit_iff_unith F (CochainComplex.Plus.mappingCone f)).1 inferInstance)

private theorem unit_source_isZero_of_strictlyGE (K : CochainComplex.Plus C)
    (a i : ℤ) [K.obj.IsStrictlyGE a] (hi : i < a) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D i).obj
      (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K))) := by
  let L : CochainComplex D ℤ := (F.mapHomologicalComplex (.up ℤ)).obj K.obj
  letI : CochainComplex.IsStrictlyGE L a :=
    (CochainComplex.isStrictlyGE_iff L a).2 (fun j hj =>
      F.map_isZero (CochainComplex.isZero_of_isStrictlyGE K.obj a j hj))
  exact IsZero.of_iso (CochainComplex.isZero_of_isGE L a i hi)
    ((DerivedCategory.homologyFunctorFactors D i).app L)

private theorem unit_target_isZero_of_strictlyGE (K : CochainComplex.Plus C)
    (a i : ℤ) [K.obj.IsStrictlyGE a] (hi : i < a) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D i).obj
      (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K))) := by
  letI : (DerivedCategory.Plus.Q.obj K).IsGE a := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj K.obj).IsGE a
    infer_instance
  exact F.isZero_rightDerivedFunctorPlus_homology_of_lt
    (DerivedCategory.Plus.Q.obj K) a i hi

private theorem isIso_homology_second_of_isZero
    (T : Triangle (DerivedCategory.Plus D)) (hT : T ∈ distTriang (DerivedCategory.Plus D))
    (i : ℤ)
    (h₀ : IsZero ((DerivedCategory.Plus.homologyFunctor D i).obj T.obj₁))
    (h₁ : IsZero ((DerivedCategory.Plus.homologyFunctor D (i + 1)).obj T.obj₁)) :
    IsIso ((DerivedCategory.Plus.homologyFunctor D i).map T.mor₂) := by
  let H := DerivedCategory.Plus.homologyFunctor D 0
  letI : Mono ((DerivedCategory.Plus.homologyFunctor D i).map T.mor₂) :=
    (H.homologySequence_mono_shift_map_mor₂_iff T hT i).2 (h₀.eq_of_src _ _)
  letI : Epi ((DerivedCategory.Plus.homologyFunctor D i).map T.mor₂) :=
    (H.homologySequence_epi_shift_map_mor₂_iff T hT i (i + 1) rfl).2
      (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- If `K` is bounded below and each original term is acyclic for an additive left
exact functor `F`, its bounded-derived unit is invertible. The degree-`i` proof
uses the finite prefix through `i+1` and the tail starting at `i+2`; the two
adjacent tail cohomology groups vanish on both sides of the unit. -/
theorem isIso_rightDerivedFunctorPlusUnit_of_boundedBelow_acyclic_terms
    [PreservesFiniteLimits F] (K : CochainComplex.Plus C) (a : ℤ)
    [K.obj.IsStrictlyGE a]
    (hK : ∀ (i : ℤ) (r : ℕ), IsZero ((F.rightDerived (r + 1)).obj (K.obj.X i))) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  apply (DerivedCategory.Plus.isIso_iff _).2
  intro i
  by_cases hi : i < a
  · exact IsZero.isIso (unit_source_isZero_of_strictlyGE F K a i hi)
      (unit_target_isZero_of_strictlyGE F K a i hi) _
  · let b : ℤ := i + 2
    let d : ℕ := (i + 1 - a).toNat
    let S := CochainComplex.stupidCutSequence K.obj b
    let T : CochainComplex.Plus C :=
      ⟨CochainComplex.stupidTail K.obj b, ⟨b, inferInstance⟩⟩
    let P : CochainComplex.Plus C :=
      ⟨CochainComplex.stupidPrefix K.obj (b - 1), ⟨a, inferInstance⟩⟩
    let f : T ⟶ K := ObjectProperty.homMk S.f
    let g : K ⟶ P := ObjectProperty.homMk S.g
    let Q := CochainComplex.Plus.mappingCone f
    let j : K ⟶ Q := ObjectProperty.homMk (CochainComplex.mappingCone.inr f.hom)
    let u : Q ⟶ P :=
      ObjectProperty.homMk (CochainComplex.mappingCone.descShortComplex S)
    have hj : j ≫ u = g := by
      apply ObjectProperty.hom_ext
      exact CochainComplex.mappingCone.inr_descShortComplex S
    have hd : a + (d : ℤ) = b - 1 := by dsimp [b, d]; omega
    letI : T.obj.IsStrictlyGE b := inferInstanceAs
      ((CochainComplex.stupidTail K.obj b).IsStrictlyGE b)
    letI : P.obj.IsStrictlyGE a := inferInstanceAs
      ((CochainComplex.stupidPrefix K.obj (b - 1)).IsStrictlyGE a)
    letI : P.obj.IsStrictlyLE (a + (d : ℤ)) := by
      rw [hd]
      exact inferInstanceAs
        ((CochainComplex.stupidPrefix K.obj (b - 1)).IsStrictlyLE (b - 1))
    letI : IsIso (F.rightDerivedFunctorPlusUnit.app P) :=
      F.isIso_rightDerivedFunctorPlusUnit_of_finite_acyclic_terms a d P
        (acyclic_stupidTrunc F K.obj (ComplexShape.embeddingUpIntLE (b - 1)) hK)
    letI : QuasiIso u.hom := CochainComplex.mappingCone.quasiIso_descShortComplex
      (CochainComplex.stupidCutSequence_shortExact K.obj b)
    letI : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map u.hom) := by
      letI : QuasiIso (CochainComplex.mappingCone.descShortComplex
          (S.map (F.mapHomologicalComplex (.up ℤ)))) :=
        CochainComplex.mappingCone.quasiIso_descShortComplex
          (CochainComplex.mappedStupidCutSequence_shortExact F K.obj b)
      change QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map
        (CochainComplex.mappingCone.descShortComplex S))
      rw [← CochainComplex.mappingCone.mapHomologicalComplexIso_hom_descShortComplex F S]
      infer_instance
    let L := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
    let R := DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus
    let H := DerivedCategory.Plus.homologyFunctor D i
    let A := F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q
    let B := DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus
    let t := CochainComplex.Plus.mappingConeTriangleh f
    have ht : t ∈ distTriang (HomotopyCategory.Plus C) :=
      CochainComplex.Plus.mappingConeTriangleh_distinguished f
    have hL₀ : IsZero (H.obj (L.obj ((HomotopyCategory.Plus.quotient C).obj T))) :=
      IsZero.of_iso (unit_source_isZero_of_strictlyGE F T b i (by dsimp [b]; omega))
        (H.mapIso ((unitSourceComparison F).app T)).symm
    have hL₁ : IsZero ((DerivedCategory.Plus.homologyFunctor D (i + 1)).obj
        (L.obj ((HomotopyCategory.Plus.quotient C).obj T))) :=
      IsZero.of_iso (unit_source_isZero_of_strictlyGE F T b (i + 1)
          (by dsimp [b]; omega))
        ((DerivedCategory.Plus.homologyFunctor D (i + 1)).mapIso
          ((unitSourceComparison F).app T)).symm
    have hR₀ : IsZero (H.obj (R.obj ((HomotopyCategory.Plus.quotient C).obj T))) :=
      IsZero.of_iso (unit_target_isZero_of_strictlyGE F T b i (by dsimp [b]; omega))
        (H.mapIso ((unitTargetComparison F).app T))
    have hR₁ : IsZero ((DerivedCategory.Plus.homologyFunctor D (i + 1)).obj
        (R.obj ((HomotopyCategory.Plus.quotient C).obj T))) :=
      IsZero.of_iso (unit_target_isZero_of_strictlyGE F T b (i + 1)
          (by dsimp [b]; omega))
        ((DerivedCategory.Plus.homologyFunctor D (i + 1)).mapIso
          ((unitTargetComparison F).app T))
    let Cq := HomotopyCategory.Plus.quotient C
    let LH := (Cq ⋙ L) ⋙ H
    let RH := (Cq ⋙ R) ⋙ H
    have hjL : IsIso (LH.map j) :=
      isIso_homology_second_of_isZero (L.mapTriangle.obj t)
        (L.map_distinguished t ht) i hL₀ hL₁
    have hjR : IsIso (RH.map j) :=
      isIso_homology_second_of_isZero (R.mapTriangle.obj t)
        (R.map_distinguished t ht) i hR₀ hR₁
    have huA : IsIso (A.map u) :=
      Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D)
        (F.mapCochainComplexPlus.map u) (inferInstanceAs
          (QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map u.hom)))
    have hQ : IsIso (DerivedCategory.Plus.Q.map u) :=
      Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
        u (inferInstanceAs (QuasiIso u.hom))
    let eQ := @CategoryTheory.asIso (DerivedCategory.Plus C) _ _ _ (DerivedCategory.Plus.Q.map u) hQ
    have huB : IsIso (B.map u) := (F.rightDerivedFunctorPlus.mapIso eQ).isIso_hom
    have huL : IsIso ((Cq ⋙ L).map u) :=
      (NatIso.isIso_map_iff (unitSourceComparison F) u).1 huA
    have huR : IsIso ((Cq ⋙ R).map u) :=
      (NatIso.isIso_map_iff (unitTargetComparison F) u).2 huB
    let eJL := @CategoryTheory.asIso D _ _ _ (LH.map j) hjL
    let eJR := @CategoryTheory.asIso D _ _ _ (RH.map j) hjR
    let eUL := H.mapIso (@CategoryTheory.asIso (DerivedCategory.Plus D) _ _ _ ((Cq ⋙ L).map u) huL)
    let eUR := H.mapIso (@CategoryTheory.asIso (DerivedCategory.Plus D) _ _ _ ((Cq ⋙ R).map u) huR)
    have hL : LH.map g = (eJL ≪≫ eUL).hom :=
      Eq.trans (congrArg LH.map hj.symm) (LH.map_comp j u)
    have hR : RH.map g = (eJR ≪≫ eUR).hom :=
      Eq.trans (congrArg RH.map hj.symm) (RH.map_comp j u)
    have hgL : IsIso (LH.map g) :=
      Eq.mpr (congrArg (fun k => IsIso k) hL) (eJL ≪≫ eUL).isIso_hom
    have hgR : IsIso (RH.map g) :=
      Eq.mpr (congrArg (fun k => IsIso k) hR) (eJR ≪≫ eUR).isIso_hom
    have hgA : IsIso (H.map (A.map g)) :=
      (NatIso.isIso_map_iff (isoWhiskerRight (unitSourceComparison F) H) g).2 hgL
    letI : IsIso (H.map (B.map g)) :=
      (NatIso.isIso_map_iff (isoWhiskerRight (unitTargetComparison F) H) g).1 hgR
    let x := F.rightDerivedFunctorPlusUnit.app K
    let y := F.rightDerivedFunctorPlusUnit.app P
    have h : H.map (A.map g) ≫ H.map y = H.map x ≫ H.map (B.map g) :=
      Eq.trans (H.map_comp (A.map g) y).symm
        (Eq.trans (congrArg H.map (F.rightDerivedFunctorPlusUnit.naturality g))
          (H.map_comp x (B.map g)))
    let eG := @CategoryTheory.asIso D _ _ _ (H.map (A.map g)) hgA
    let eU := H.mapIso (@CategoryTheory.asIso (DerivedCategory.Plus D) _ _ _ y
      (inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app P))))
    have he : (eG ≪≫ eU).hom = H.map x ≫ H.map (B.map g) := h
    letI : IsIso (H.map x ≫ H.map (B.map g)) :=
      Eq.mp (congrArg (fun k => IsIso k) he) (eG ≪≫ eU).isIso_hom
    exact IsIso.of_isIso_comp_right (H.map x) (H.map (B.map g))

/-- The bounded-below category supplies the lower bound: termwise ordinary
acyclicity and structural left exactness suffice for the whole derived unit. -/
theorem isIso_rightDerivedFunctorPlusUnit_of_acyclic_terms
    [PreservesFiniteLimits F] (K : CochainComplex.Plus C)
    (hK : ∀ (i : ℤ) (r : ℕ), IsZero ((F.rightDerived (r + 1)).obj (K.obj.X i))) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨a, ha⟩ := K.property
  letI := ha
  exact F.isIso_rightDerivedFunctorPlusUnit_of_boundedBelow_acyclic_terms K a hK

end CategoryTheory.Functor
