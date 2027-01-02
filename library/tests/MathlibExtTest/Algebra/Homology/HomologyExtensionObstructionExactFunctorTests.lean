/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologyExtensionObstructionExactFunctor
public import MathlibExtTest.Algebra.Homology.HomologyExtensionObstructionTests
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Unequal-universe transport of actual Ext obstructions

Use the nonsplit lifted integer sequence from the companion client, with
source carriers in universe one and native ULift target carriers in universe
two. Fullness, faithfulness and finite-(co)limit preservation are inferred
from the actual ULift functor. Its Ext¹ image and mapped canonical homology
extension class remain nonzero.

The middle, left and right classes are formed in the source before applying
the comparison. Their forward images have decoded coordinates 1,2,1.
Actual affine lifts retain integer coordinate 3, and the inverse coordinate
of the lift with value 5 decodes to 4. Multiplication by two gives 6.
The intrinsic twofold and threefold sequence maps kill and preserve the
extension class through the actual canonical kernel/cokernel map laws.
No target class or comparison is supplied as an outcome premise.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CategoryTheory.ShortComplex.ShortExact
open MathlibExtTest.HomologyExtensionObstruction

namespace MathlibExtTest.HomologyExtensionObstructionExactFunctor

private abbrev D := ModuleCat.{2} ℤ
private abbrev F : C ⥤ D := ModuleCat.uliftFunctor.{2, 1} ℤ
private abbrev mappedSequence := sequence.map (F.mapHomologicalComplex shape)
private theorem mappedSequence_exact : mappedSequence.ShortExact :=
  sequence_exact.map_of_exact (F.mapHomologicalComplex shape)
private abbrev mappedExtension :=
  mappedSequence_exact.homologyExtensionSequence (1 : ℤ) 0 (-1) h10 h0n
private theorem mappedExtension_exact : mappedExtension.ShortExact :=
  mappedSequence_exact.homologyExtensionSequence_shortExact (1 : ℤ) 0 (-1) h10 h0n
private abbrev mappedClass : Ext.{2} mappedExtension.X₃ mappedExtension.X₁ 1 :=
  homologyExtensionClass mappedSequence_exact (1 : ℤ) 0 (-1) h10 h0n

private def comparison : extension.map F ≅ mappedExtension :=
  homologyExtensionMapFunctorIso sequence_exact F (1 : ℤ) 0 (-1) h10 h0n

private lemma map_apply {X Y : C} (f : X ⟶ Y) (x : X) :
    (F.map f).hom (ULift.up x) = ULift.up (f.hom x) := rfl

private lemma cancel_left :
    comparison.hom.τ₁ ≫ comparison.inv.τ₁ = 𝟙 (F.obj extension.X₁) := by
  exact congrArg (fun f : extension.map F ⟶ extension.map F => ShortComplex.Hom.τ₁ f)
    comparison.hom_inv_id

private lemma cancel_middle :
    comparison.hom.τ₂ ≫ comparison.inv.τ₂ = 𝟙 (F.obj extension.X₂) := by
  exact congrArg (fun f : extension.map F ⟶ extension.map F => ShortComplex.Hom.τ₂ f)
    comparison.hom_inv_id

private lemma cancel_right :
    comparison.hom.τ₃ ≫ comparison.inv.τ₃ = 𝟙 (F.obj extension.X₃) := by
  exact congrArg (fun f : extension.map F ⟶ extension.map F => ShortComplex.Hom.τ₃ f)
    comparison.hom_inv_id

private def targetMiddle : mappedExtension.X₂ :=
  comparison.hom.τ₂.hom (ULift.up oneClass)
private def targetLeft : mappedExtension.X₁ :=
  comparison.hom.τ₁.hom (ULift.up leftClass)
private def targetRight : mappedExtension.X₃ :=
  comparison.hom.τ₃.hom (ULift.up rightClass)

private def targetDecodeMiddle : mappedExtension.X₂ ⟶ F.obj Z :=
  comparison.inv.τ₂ ≫ F.map decodeMiddle
private def targetDecodeLeft : mappedExtension.X₁ ⟶ F.obj Z :=
  comparison.inv.τ₁ ≫ F.map decodeLeft
private def targetDecodeRight : mappedExtension.X₃ ⟶ F.obj N :=
  comparison.inv.τ₃ ≫ F.map decodeRight

private lemma comparison_readout {X Y : C} {T : D}
    (a : F.obj X ⟶ T) (b : T ⟶ F.obj X) (hab : a ≫ b = 𝟙 (F.obj X))
    (f : X ⟶ Y) (x : X) :
    ModuleCat.Hom.hom (b ≫ F.map f) (a.hom (ULift.up x)) = ULift.up (f.hom x) := by
  let d : T ⟶ F.obj Y := b ≫ F.map f
  let z : F.obj X := ULift.up x
  have hd : a ≫ d = F.map f :=
    (Category.assoc a b (F.map f)).symm.trans
      ((congrArg (fun t : F.obj X ⟶ F.obj X => t ≫ F.map f) hab).trans
        (Category.id_comp (F.map f)))
  have he : ModuleCat.Hom.hom (a ≫ d) z = d.hom (a.hom z) :=
    congrArg (fun g : F.obj X →ₗ[ℤ] F.obj Y => g z) (ModuleCat.hom_comp a d)
  change d.hom (a.hom z) = _
  exact he.symm.trans
    ((congrArg (fun g : F.obj X ⟶ F.obj Y => g.hom z) hd).trans (map_apply f x))

private lemma target_middle_value : targetDecodeMiddle.hom targetMiddle = ULift.up oneZ := by
  exact (comparison_readout (X := extension.X₂)
    comparison.hom.τ₂ comparison.inv.τ₂ cancel_middle decodeMiddle oneClass).trans
      (congrArg (fun z : Z => (ULift.up z : F.obj Z)) middle_value)

private lemma target_left_value :
    targetDecodeLeft.hom targetLeft = ULift.up (ULift.up (2 : ℤ)) := by
  exact (comparison_readout (X := extension.X₁)
    comparison.hom.τ₁ comparison.inv.τ₁ cancel_left decodeLeft leftClass).trans
      (congrArg (fun z : Z => (ULift.up z : F.obj Z)) (ULift.ext left_value))

private lemma target_right_value : targetDecodeRight.hom targetRight = ULift.up oneN := by
  exact (comparison_readout (X := extension.X₃)
    comparison.hom.τ₃ comparison.inv.τ₃ cancel_right decodeRight rightClass).trans
      (congrArg (fun z : N => (ULift.up z : F.obj N)) right_value)

private lemma lifted_lift_value :
    decodeMiddle.hom (liftOne.val.hom oneClass) = ULift.up (3 : ℤ) := by
  apply ULift.ext
  rw [evaluate_lift, evaluate_q]
  change (2 : ℤ) + (decodeMiddle.hom oneClass).down = 3
  rw [middle_value]
  change (2 : ℤ) + 1 = 3
  decide

private def mappedLiftTwo :
    {l : F.obj extension.X₂ ⟶ F.obj extension.X₂ //
      l ≫ F.map extension.g = F.map (𝟙 extension.X₂) ≫ F.map extension.g} :=
  ⟨F.map liftTwo.val, (F.map_comp liftTwo.val extension.g).symm.trans
    ((congrArg F.map liftTwo.property).trans (F.map_comp (𝟙 extension.X₂) extension.g))⟩

private def mappedCoordinate : F.obj extension.X₂ ⟶ F.obj extension.X₁ :=
  (liftEquiv (extension_exact.map_of_exact F) (F.map (𝟙 extension.X₂))).symm mappedLiftTwo

private lemma mapped_coordinate : mappedCoordinate = F.map (q + q) := by
  have h := liftEquiv_map_coordinate extension_exact F (𝟙 extension.X₂) liftTwo
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

example : mappedClass ≠ 0 := by
  intro h
  exact extensionClass_ne_zero
    ((homologyExtensionClass_eq_zero_iff_map_of_full_faithful sequence_exact F
      (1 : ℤ) 0 (-1) h10 h0n).2 h)

example : (extensionClass.mapExactFunctor F : Ext.{2}
    (F.obj extension.X₃) (F.obj extension.X₁) 1) ≠ 0 := by
  intro h
  exact extensionClass_ne_zero
    ((extClass_mapExactFunctor_eq_zero_iff extension_exact F).1 h)

example : (extensionClass.mapExactFunctor F).comp
    (Ext.mk₀ (connectingCokernelMapFunctorIso sequence_exact F (1 : ℤ) 0 h10).hom)
    (add_zero 1) =
    (Ext.mk₀ (connectingKernelMapFunctorIso sequence_exact F (0 : ℤ) (-1) h0n).hom).comp
      mappedClass (zero_add 1) :=
  homologyExtensionClass_mapExactFunctor sequence_exact F (1 : ℤ) 0 (-1) h10 h0n

example : (Ext.mk₀
    (connectingKernelMapFunctorIso sequence_exact F (0 : ℤ) (-1) h0n).hom).comp
      mappedClass (zero_add 1) ≠ 0 := by
  intro h
  let k : F.obj extension.X₃ ⟶ mappedExtension.X₃ :=
    (connectingKernelMapFunctorIso sequence_exact F (0 : ℤ) (-1) h0n).hom
  have hk : F.map (𝟙 extension.X₃) ≫ k = k :=
    (congrArg (fun f : F.obj extension.X₃ ⟶ F.obj extension.X₃ => f ≫ k)
      (F.map_id extension.X₃)).trans (Category.id_comp k)
  have hh : (Ext.mk₀ (F.map (𝟙 extension.X₃) ≫ k)).comp mappedClass (zero_add 1) = 0 :=
    (congrArg (fun f : F.obj extension.X₃ ⟶ mappedExtension.X₃ =>
      (Ext.mk₀ f).comp mappedClass (zero_add 1)) hk).trans h
  have hs := (homologyExtension_lift_obstruction_map_iff sequence_exact F
    (1 : ℤ) 0 (-1) h10 h0n (𝟙 extension.X₃)).2 hh
  exact extensionClass_ne_zero ((Ext.mk₀_id_comp extensionClass).symm.trans hs)

example : mappedClass.comp (Ext.mk₀
    (connectingCokernelMapFunctorIso sequence_exact F (1 : ℤ) 0 h10).inv)
      (add_zero 1) ≠ 0 := by
  intro h
  let qinv : mappedExtension.X₁ ⟶ F.obj extension.X₁ :=
    (connectingCokernelMapFunctorIso sequence_exact F (1 : ℤ) 0 h10).inv
  have hq : qinv ≫ F.map (𝟙 extension.X₁) = qinv :=
    (congrArg (fun f : F.obj extension.X₁ ⟶ F.obj extension.X₁ => qinv ≫ f)
      (F.map_id extension.X₁)).trans (Category.comp_id qinv)
  have hh : mappedClass.comp (Ext.mk₀ (qinv ≫ F.map (𝟙 extension.X₁))) (add_zero 1) = 0 :=
    (congrArg (fun f : mappedExtension.X₁ ⟶ F.obj extension.X₁ =>
      mappedClass.comp (Ext.mk₀ f) (add_zero 1)) hq).trans h
  have hs := (homologyExtension_extension_obstruction_map_iff sequence_exact F
    (1 : ℤ) 0 (-1) h10 h0n (𝟙 extension.X₁)).2 hh
  exact extensionClass_ne_zero ((Ext.comp_mk₀_id extensionClass).symm.trans hs)

example : (Ext.mk₀ (F.map extension.g ≫
    (connectingKernelMapFunctorIso sequence_exact F (0 : ℤ) (-1) h0n).hom)).comp
      mappedClass (zero_add 1) = 0 :=
  (homologyExtension_lift_obstruction_map_iff sequence_exact F
    (1 : ℤ) 0 (-1) h10 h0n extension.g).1
      ((exists_lift_iff_extClass_comp_eq_zero extension_exact extension.g).1
        ⟨𝟙 extension.X₂, Category.id_comp _⟩)

example : targetDecodeMiddle.hom targetMiddle = ULift.up (ULift.up (1 : ℤ)) :=
  target_middle_value

example : targetDecodeLeft.hom targetLeft = ULift.up (ULift.up (2 : ℤ)) :=
  target_left_value

example : targetDecodeRight.hom targetRight = ULift.up (ULift.up (1 : ZMod 2)) :=
  target_right_value

example : targetMiddle ≠ 0 := by
  intro h
  have hz : ULift.up oneZ = (0 : F.obj Z) := target_middle_value.symm.trans
    ((congrArg targetDecodeMiddle.hom h).trans targetDecodeMiddle.hom.map_zero)
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg (fun z : F.obj Z => z.down.down) hz)

example : targetRight ≠ 0 := by
  intro h
  have hz : ULift.up oneN = (0 : F.obj N) := target_right_value.symm.trans
    ((congrArg targetDecodeRight.hom h).trans targetDecodeRight.hom.map_zero)
  exact one_ne_zero (congrArg (fun z : F.obj N => z.down.down) hz)

example : (F.map decodeMiddle).hom
    ((F.map liftOne.val).hom (ULift.up oneClass)) = ULift.up (ULift.up (3 : ℤ)) := by
  simp only [map_apply]
  exact congrArg (fun z : Z => (ULift.up z : F.obj Z)) lifted_lift_value

example : (F.map double).hom ((F.map decodeMiddle).hom
    ((F.map liftOne.val).hom (ULift.up oneClass))) = ULift.up (ULift.up (6 : ℤ)) := by
  simp only [map_apply]
  let v : Z := decodeMiddle.hom (liftOne.val.hom oneClass)
  change (F.map double).hom (ULift.up v) = ULift.up (ULift.up (6 : ℤ))
  have hv : v = ULift.up (3 : ℤ) := lifted_lift_value
  have hdouble : double.hom (ULift.up (3 : ℤ) : Z) = ULift.up (6 : ℤ) :=
    (double_apply (ULift.up (3 : ℤ))).trans (ULift.ext (by decide : (3 : ℤ) + 3 = 6))
  exact (map_apply double v).trans (congrArg (fun z : Z => (ULift.up z : F.obj Z))
    ((congrArg double.hom hv).trans hdouble))

example : (F.map decodeLeft).hom
    (mappedCoordinate.hom (ULift.up oneClass)) = ULift.up (ULift.up (4 : ℤ)) := by
  rw [mapped_coordinate, map_apply, map_apply]
  apply ULift.ext
  simp only [ModuleCat.hom_add, LinearMap.add_apply, map_add]
  have hq : decodeLeft.hom (q.hom oneClass) = ULift.up (2 : ℤ) := evaluate_q
  exact (congrArg₂ (fun x y : Z => x + y) hq hq).trans
    (ULift.ext (by decide : (2 : ℤ) + 2 = 4))

private def sequenceMap (n : ℕ) : sequence ⟶ sequence := n • 𝟙 sequence
private abbrev extensionMap (n : ℕ) :=
  homologyExtensionSequenceMap (sequenceMap n) sequence_exact sequence_exact
    (1 : ℤ) 0 (-1) h10 h0n

private lemma homology_nsmul (n : ℕ) (K : ChainComplex C ℤ) :
    HomologicalComplex.homologyMap (n • 𝟙 K) (0 : ℤ) = n • 𝟙 (K.homology 0) :=
  (Functor.map_nsmul (HomologicalComplex.homologyFunctor C shape (0 : ℤ))
    (n := n) (f := 𝟙 K)).trans
      (congrArg (fun f : K.homology 0 ⟶ K.homology 0 => n • f)
        ((HomologicalComplex.homologyFunctor C shape (0 : ℤ)).map_id K))

private lemma sequenceMap_right (n : ℕ) : (sequenceMap n).τ₃ = n • 𝟙 sequence.X₃ := by
  let p : (sequence ⟶ sequence) →+ (sequence.X₃ ⟶ sequence.X₃) :=
    { toFun f := f.τ₃
      map_zero' := rfl
      map_add' _ _ := rfl }
  exact map_nsmul p n (𝟙 sequence)

private lemma extensionMap_right (n : ℕ) : (extensionMap n).τ₃ = n • 𝟙 extension.X₃ := by
  apply (cancel_mono (kernel.ι nextBoundary)).1
  have h := homologyExtensionSequenceMap_ι (sequenceMap n)
    sequence_exact sequence_exact (1 : ℤ) 0 (-1) h10 h0n
  have hn := (congrArg (fun f : sequence.X₃ ⟶ sequence.X₃ =>
    HomologicalComplex.homologyMap f (0 : ℤ)) (sequenceMap_right n)).trans
      (homology_nsmul n sequence.X₃)
  rw [hn] at h
  let inclusion : extension.X₃ ⟶ sequence.X₃.homology 0 := kernel.ι nextBoundary
  change (extensionMap n).τ₃ ≫ inclusion = (n • 𝟙 extension.X₃) ≫ inclusion
  have hmap : (extensionMap n).τ₃ ≫ inclusion =
      inclusion ≫ (n • 𝟙 (sequence.X₃.homology 0)) := h
  have hpost : inclusion ≫ (n • 𝟙 (sequence.X₃.homology 0)) = n • inclusion :=
    (Preadditive.comp_nsmul inclusion _ n).trans
      (congrArg (fun f : extension.X₃ ⟶ sequence.X₃.homology 0 => n • f)
        (Category.comp_id inclusion))
  have hpre : (n • 𝟙 extension.X₃) ≫ inclusion = n • inclusion :=
    (Preadditive.nsmul_comp _ inclusion n).trans
      (congrArg (fun f : extension.X₃ ⟶ sequence.X₃.homology 0 => n • f)
        (Category.id_comp inclusion))
  exact hmap.trans (hpost.trans hpre.symm)

private lemma right_twice : (extensionMap 2).τ₃ = 0 := by
  rw [extensionMap_right]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℕ) • x = 0
  exact (two_nsmul x).trans (right_two x)

private lemma right_thrice : (extensionMap 3).τ₃ = 𝟙 extension.X₃ := by
  rw [extensionMap_right]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : ℕ) • x = x
  have ht : (2 : ℕ) • x = 0 := (two_nsmul x).trans (right_two x)
  exact (add_nsmul x 2 1).trans
    ((congrArg (fun y : extension.X₃ => y + (1 : ℕ) • x) ht).trans
      ((zero_add _).trans (one_nsmul x)))

private lemma class_twice :
    extensionClass.comp (Ext.mk₀ (extensionMap 2).τ₁) (add_zero 1) = 0 := by
  have hnat : extensionClass.comp (Ext.mk₀ (extensionMap 2).τ₁) (add_zero 1) =
      (Ext.mk₀ (extensionMap 2).τ₃).comp extensionClass (zero_add 1) :=
    homologyExtensionClass_naturality (sequenceMap 2)
      sequence_exact sequence_exact (1 : ℤ) 0 (-1) h10 h0n
  have hright : (Ext.mk₀ (extensionMap 2).τ₃).comp extensionClass (zero_add 1) =
      (Ext.mk₀ (0 : extension.X₃ ⟶ extension.X₃)).comp extensionClass (zero_add 1) :=
    congrArg (fun f : extension.X₃ ⟶ extension.X₃ =>
      (Ext.mk₀ f).comp extensionClass (zero_add 1)) right_twice
  have hmk : (Ext.mk₀ (0 : extension.X₃ ⟶ extension.X₃)).comp extensionClass (zero_add 1) =
      (0 : Ext.{1} extension.X₃ extension.X₃ 0).comp extensionClass (zero_add 1) :=
    congrArg (fun a : Ext.{1} extension.X₃ extension.X₃ 0 =>
      a.comp extensionClass (zero_add 1)) (Ext.mk₀_zero extension.X₃ extension.X₃)
  have hzero : (0 : Ext.{1} extension.X₃ extension.X₃ 0).comp extensionClass (zero_add 1) = 0 :=
    Ext.zero_comp extension.X₃ 0 extensionClass 1 (zero_add 1)
  exact hnat.trans (hright.trans (hmk.trans hzero))

private lemma class_thrice :
    extensionClass.comp (Ext.mk₀ (extensionMap 3).τ₁) (add_zero 1) = extensionClass := by
  have hnat : extensionClass.comp (Ext.mk₀ (extensionMap 3).τ₁) (add_zero 1) =
      (Ext.mk₀ (extensionMap 3).τ₃).comp extensionClass (zero_add 1) :=
    homologyExtensionClass_naturality (sequenceMap 3)
      sequence_exact sequence_exact (1 : ℤ) 0 (-1) h10 h0n
  have hright : (Ext.mk₀ (extensionMap 3).τ₃).comp extensionClass (zero_add 1) =
      (Ext.mk₀ (𝟙 extension.X₃)).comp extensionClass (zero_add 1) :=
    congrArg (fun f : extension.X₃ ⟶ extension.X₃ =>
      (Ext.mk₀ f).comp extensionClass (zero_add 1)) right_thrice
  have hid : (Ext.mk₀ (𝟙 extension.X₃) : Ext.{1} extension.X₃ extension.X₃ 0).comp
      extensionClass (zero_add 1) = extensionClass :=
    Ext.mk₀_id_comp extensionClass
  exact hnat.trans (hright.trans hid)

example : (extensionClass.comp (Ext.mk₀ (extensionMap 2).τ₁)
    (add_zero 1)).mapExactFunctor F = 0 := by
  rw [class_twice, Ext.mapExactFunctor_zero]

example : (extensionClass.comp (Ext.mk₀ (extensionMap 3).τ₁)
    (add_zero 1)).mapExactFunctor F = extensionClass.mapExactFunctor F := by
  rw [class_thrice]

example : (extensionClass.comp (Ext.mk₀ (extensionMap 3).τ₁)
    (add_zero 1)).mapExactFunctor F ≠ 0 := by
  rw [class_thrice]
  intro h
  exact extensionClass_ne_zero
    ((extClass_mapExactFunctor_eq_zero_iff extension_exact F).1 h)

-- A further independent lift height uses native exact-functor composition.
private abbrev E := ModuleCat.{3} ℤ
private abbrev G : D ⥤ E := ModuleCat.uliftFunctor.{3, 2} ℤ

example : (extensionClass.mapExactFunctor (F ⋙ G) :
    Ext.{3} ((F ⋙ G).obj extension.X₃) ((F ⋙ G).obj extension.X₁) 1) ≠ 0 := by
  intro h
  exact extensionClass_ne_zero
    ((extClass_mapExactFunctor_eq_zero_iff extension_exact (F ⋙ G)).1 h)

example : extensionClass.mapExactFunctor (F ⋙ G) =
    (extensionClass.mapExactFunctor F).mapExactFunctor G :=
  Ext.comp_mapExactFunctor extensionClass F G

example : ((F ⋙ G).map double).hom
    (ULift.up (ULift.up (ULift.up (3 : ℤ) : Z))) =
      ULift.up (ULift.up (ULift.up (6 : ℤ) : Z)) := by
  rfl

end MathlibExtTest.HomologyExtensionObstructionExactFunctor
