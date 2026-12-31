/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Correspondences.CycleProductAssoc
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Correspondences.IsoComposition

/-!
# Associativity of external products of finite cycles

Over a perfect field, external products of finite correspondences are associative along the
associativity isomorphisms of products of schemes (`externalCycles_assoc`). On generators both
sides are the fundamental cycle of one closed subset, the product of the three supports; the
general case follows by additivity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
    MotivicStandardSchemes
open MotivicCycleProducts MotivicFinitePowerCycles GraphProducts

variable {k : Type} [Field k] {P : SmoothProductSystem k} (E : ExternalSystem P)

section Additive
variable {U X V Y : SmoothScheme k}

/- External products are additive in the first factor. -/
def extL (b : Cycles V Y) : Cycles U X →+ Cycles (P.obj U V) (P.obj X Y) :=
  AddMonoidHom.mk' (fun a => externalCycles E a b) fun a a' => by
    unfold externalCycles
    refine Finsupp.sum_add_index' (fun g => ?_) fun g n n' => ?_
    · simp
    · rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun h _ => ?_
      rw [add_mul, add_smul]

/- External products are additive in the second factor. -/
def extR (a : Cycles U X) : Cycles V Y →+ Cycles (P.obj U V) (P.obj X Y) :=
  AddMonoidHom.mk' (fun b => externalCycles E a b) fun b b' => by
    unfold externalCycles
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun g _ => ?_
    refine Finsupp.sum_add_index' (fun h => ?_) fun h n n' => ?_
    · simp
    · rw [mul_add, add_smul]

/- Additive maps out of cycles agree if they agree on generators. -/
lemma cycles_ext {M : Type*} [AddCommGroup M] {φ ψ : Cycles U X →+ M}
    (h : ∀ g, φ (generatorCycle g) = ψ (generatorCycle g)) : φ = ψ := by
  refine Finsupp.addHom_ext fun g n => ?_
  have e : Finsupp.single g n = n • generatorCycle g := by
    rw [generatorCycle, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e, map_zsmul, map_zsmul, h]

end Additive

section Steps
variable {U X V Y S S' T T' : SmoothScheme k} {Q : Scheme.{0}}

private lemma sqL_fst' (h : U.scheme.left ⟶ Q) : sqL P U X V Y ≫ pullback.fst _ _ ≫ h =
    pullback.fst _ _ ≫ (P.geometry U V).fst.left ≫ h := by
  rw [← Category.assoc, sqL_fst, Category.assoc]

private lemma sqL_snd' (h : X.scheme.left ⟶ Q) : sqL P U X V Y ≫ pullback.snd _ _ ≫ h =
    pullback.snd _ _ ≫ (P.geometry X Y).fst.left ≫ h := by
  rw [← Category.assoc, sqL_snd, Category.assoc]

private lemma sqR_fst' (h : V.scheme.left ⟶ Q) : sqR P U X V Y ≫ pullback.fst _ _ ≫ h =
    pullback.fst _ _ ≫ (P.geometry U V).snd.left ≫ h := by
  rw [← Category.assoc, sqR_fst, Category.assoc]

private lemma sqR_snd' (h : Y.scheme.left ⟶ Q) : sqR P U X V Y ≫ pullback.snd _ _ ≫ h =
    pullback.snd _ _ ≫ (P.geometry X Y).snd.left ≫ h := by
  rw [← Category.assoc, sqR_snd, Category.assoc]

private lemma mR_fst' (f : T ⟶ T') (h : S.scheme.left ⟶ Q) : mR S f ≫ pullback.fst _ _ ≫ h =
    pullback.fst _ _ ≫ h := by
  rw [← Category.assoc, mR_fst]

private lemma mR_snd' (f : T ⟶ T') (h : T'.scheme.left ⟶ Q) : mR S f ≫ pullback.snd _ _ ≫ h =
    pullback.snd _ _ ≫ f.left ≫ h := by
  rw [← Category.assoc, mR_snd, Category.assoc]

private lemma mL_fst' (f : S' ⟶ S) (h : S.scheme.left ⟶ Q) : mL f T ≫ pullback.fst _ _ ≫ h =
    pullback.fst _ _ ≫ f.left ≫ h := by
  rw [← Category.assoc, mL_fst, Category.assoc]

private lemma mL_snd' (f : S' ⟶ S) (h : T.scheme.left ⟶ Q) : mL f T ≫ pullback.snd _ _ ≫ h =
    pullback.snd _ _ ≫ h := by
  rw [← Category.assoc, mL_snd]

end Steps

section Sets
variable (P) (U X V Y W Z : SmoothScheme k)

/- The associativity isomorphism of products of smooth schemes. -/
def assocIso (U V W : SmoothScheme k) : P.obj (P.obj U V) W ≅ P.obj U (P.obj V W) :=
  ⟨schemeAssoc P U V W, schemeAssocInv P U V W, schemeAssoc_inv P U V W, schemeAssocInv_hom P U V W⟩

lemma assocInv_fst_fst : schemeAssocInv P U V W ≫ (P.geometry (P.obj U V) W).fst ≫
    (P.geometry U V).fst = (P.geometry U (P.obj V W)).fst := by
  unfold schemeAssocInv
  rw [productLift_fst_assoc, productLift_fst]

lemma assocInv_fst_snd : schemeAssocInv P U V W ≫ (P.geometry (P.obj U V) W).fst ≫
    (P.geometry U V).snd = (P.geometry U (P.obj V W)).snd ≫ (P.geometry V W).fst := by
  unfold schemeAssocInv
  rw [productLift_fst_assoc, productLift_snd]

lemma assocInv_snd : schemeAssocInv P U V W ≫ (P.geometry (P.obj U V) W).snd =
    (P.geometry U (P.obj V W)).snd ≫ (P.geometry V W).snd := by
  unfold schemeAssocInv
  rw [productLift_snd]

/- The first of the three factors, computed in two ways. -/
private lemma square_first : mR (P.obj (P.obj U V) W) (schemeAssocInv P X Y Z) ≫
    sqL P (P.obj U V) (P.obj X Y) W Z ≫ sqL P U X V Y =
      mL (schemeAssoc P U V W) (P.obj X (P.obj Y Z)) ≫ sqL P U X (P.obj V W) (P.obj Y Z) := by
  have h₁ := congrArg (fun f : _ ⟶ X => f.left) (assocInv_fst_fst P X Y Z)
  have h₂ := congrArg (fun f : _ ⟶ U => f.left) (assoc_fst P (U := U) (V := V) (W := W))
  apply pullback.hom_ext
  · simp only [Category.assoc, sqL_fst, sqL_fst', mR_fst', mL_fst']
    exact congrArg (_ ≫ ·) h₂.symm
  · simp only [Category.assoc, sqL_snd, sqL_snd', mR_snd', mL_snd']
    exact congrArg (_ ≫ ·) h₁

/- The second of the three factors, computed in two ways. -/
private lemma square_second : mR (P.obj (P.obj U V) W) (schemeAssocInv P X Y Z) ≫
    sqL P (P.obj U V) (P.obj X Y) W Z ≫ sqR P U X V Y =
      mL (schemeAssoc P U V W) (P.obj X (P.obj Y Z)) ≫ sqR P U X (P.obj V W) (P.obj Y Z) ≫
        sqL P V Y W Z := by
  have h₁ := congrArg (fun f : _ ⟶ Y => f.left) (assocInv_fst_snd P X Y Z)
  have h₂ := congrArg (fun f : _ ⟶ V => f.left) (assoc_snd_fst P (U := U) (V := V) (W := W))
  apply pullback.hom_ext
  · simp only [Category.assoc, sqL_fst, sqR_fst, sqL_fst', sqR_fst',
      mR_fst', mL_fst']
    exact congrArg (_ ≫ ·) h₂.symm
  · simp only [Category.assoc, sqL_snd, sqR_snd, sqL_snd', sqR_snd', mR_snd', mL_snd']
    exact congrArg (_ ≫ ·) h₁

/- The third of the three factors, computed in two ways. -/
private lemma square_third : mR (P.obj (P.obj U V) W) (schemeAssocInv P X Y Z) ≫
    sqR P (P.obj U V) (P.obj X Y) W Z =
      mL (schemeAssoc P U V W) (P.obj X (P.obj Y Z)) ≫ sqR P U X (P.obj V W) (P.obj Y Z) ≫
        sqR P V Y W Z := by
  have h₁ := congrArg (fun f : _ ⟶ Z => f.left) (assocInv_snd P X Y Z)
  have h₂ := congrArg (fun f : _ ⟶ W => f.left) (assoc_snd_snd P (U := U) (V := V) (W := W))
  apply pullback.hom_ext
  · simp only [Category.assoc, sqR_fst, sqR_fst',
      mR_fst', mL_fst']
    exact congrArg (_ ≫ ·) h₂.symm
  · simp only [Category.assoc, sqR_snd, sqR_snd', mR_snd', mL_snd']
    exact congrArg (_ ≫ ·) h₁

/- **The two products of three subsets agree** along the associativity isomorphisms. -/
private lemma prodSet_assoc (A : Set (productScheme U X)) (B : Set (productScheme V Y))
    (C : Set (productScheme W Z)) :
    mR (P.obj (P.obj U V) W) (schemeAssocInv P X Y Z) ⁻¹' prodSet P (prodSet P A B) C =
      mL (schemeAssoc P U V W) (P.obj X (P.obj Y Z)) ⁻¹' prodSet P A (prodSet P B C) := by
  ext t
  have h₁ := congrArg (fun f : _ ⟶ productScheme U X => f t) (square_first P U X V Y W Z)
  have h₂ := congrArg (fun f : _ ⟶ productScheme V Y => f t) (square_second P U X V Y W Z)
  have h₃ := congrArg (fun f : _ ⟶ productScheme W Z => f t) (square_third P U X V Y W Z)
  simp only [Scheme.Hom.comp_apply] at h₁ h₂ h₃
  simp only [prodSet, Set.mem_preimage, Set.mem_inter_iff]
  rw [h₁, h₂, h₃, and_assoc]

end Sets

section Main
variable {D₀ : CompositionSystem k} {G₀ : GraphSystem k} [CorrespondenceLaws D₀ G₀] [PerfectField k]
  {U X V Y W Z : SmoothScheme k}

/- **External products of generators are associative.** -/
private lemma external_generators (g : Generator U X) (h : Generator V Y) (i : Generator W Z) :
    composeCycles D₀ (externalCycles E (externalCycles E (generatorCycle g) (generatorCycle h))
        (generatorCycle i)) (graphCycle G₀ (schemeAssoc P X Y Z)) =
      composeCycles D₀ (graphCycle G₀ (schemeAssoc P U V W))
        (externalCycles E (generatorCycle g) (externalCycles E (generatorCycle h)
          (generatorCycle i))) := by
  have L := (((isFund_generator g).external E (isFund_generator h)).external E
    (isFund_generator i)).push P D₀ G₀ (assocIso P X Y Z)
  have R := ((isFund_generator g).external E ((isFund_generator h).external E
    (isFund_generator i))).pull P D₀ G₀ (assocIso P U V W)
  have e := prodSet_assoc P U X V Y W Z (carrier g) (carrier h) (carrier i)
  change IsFund _ (mR (P.obj (P.obj U V) W) (schemeAssocInv P X Y Z) ⁻¹' _) at L
  rw [e] at L
  exact L.eq R

/- **External products of finite correspondences are associative**, over a perfect field. -/
theorem externalCycles_assoc (a : Cycles U X) (b : Cycles V Y) (c : Cycles W Z) :
    composeCycles D₀ (externalCycles E (externalCycles E a b) c)
        (graphCycle G₀ (schemeAssoc P X Y Z)) =
      composeCycles D₀ (graphCycle G₀ (schemeAssoc P U V W))
        (externalCycles E a (externalCycles E b c)) := by
  let κ := compHom (S := P.obj (P.obj U V) W) D₀ G₀ (graphCycle G₀ (schemeAssoc P X Y Z))
  let μ := homComp (Y := P.obj X (P.obj Y Z)) D₀ G₀ (graphCycle G₀ (schemeAssoc P U V W))
  have h₁ (g : Generator U X) (h : Generator V Y) (c : Cycles W Z) :
      κ (externalCycles E (externalCycles E (generatorCycle g) (generatorCycle h)) c) =
        μ (externalCycles E (generatorCycle g) (externalCycles E (generatorCycle h) c)) :=
    DFunLike.congr_fun (cycles_ext
      (φ := κ.comp (extR E (externalCycles E (generatorCycle g) (generatorCycle h))))
      (ψ := μ.comp ((extR E (generatorCycle g)).comp (extR E (generatorCycle h))))
      fun i => external_generators E g h i) c
  have h₂ (g : Generator U X) (b : Cycles V Y) (c : Cycles W Z) :
      κ (externalCycles E (externalCycles E (generatorCycle g) b) c) =
        μ (externalCycles E (generatorCycle g) (externalCycles E b c)) :=
    DFunLike.congr_fun (cycles_ext (φ := κ.comp ((extL E c).comp (extR E (generatorCycle g))))
      (ψ := μ.comp ((extR E (generatorCycle g)).comp (extL E c)))
      fun h => h₁ g h c) b
  exact DFunLike.congr_fun (cycles_ext (φ := κ.comp ((extL E c).comp (extL E b)))
    (ψ := μ.comp (extL E (externalCycles E b c))) fun g => h₂ g b c) a

variable {E}

/- **The diagonal products of finite cycles into tori are associative**, over a perfect field. -/
theorem diagonalCycleProduct_assoc (C : CorrespondenceProductModel D₀ G₀ P E)
    {A : StandardSchemes P} (J : TorusConcatenation A) (p q r : ℕ) (U : SmoothScheme k)
    (z : Cycles U (A.torus p))
    (w : Cycles U (A.torus q)) (v : Cycles U (A.torus r)) :
    cast (congrArg (fun n => Cycles U (A.torus n)) (Nat.add_assoc p q r))
        (diagonalCycleProduct (D := D₀) (G := G₀) (E := E) J (p + q) r U
          (diagonalCycleProduct (D := D₀) (G := G₀) (E := E) J p q U z w) v) =
      diagonalCycleProduct (D := D₀) (G := G₀) (E := E) J p (q + r) U z
        (diagonalCycleProduct (D := D₀) (G := G₀) (E := E) J q r U w v) :=
  diagonalCycleProduct_assoc_of_ext C J (externalCycles_assoc E) p q r U z w v

end Main

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
