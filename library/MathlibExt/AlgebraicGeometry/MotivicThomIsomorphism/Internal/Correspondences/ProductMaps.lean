/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicFinitePowerCycles
import MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient.Powers

/-!
# Maps to products of smooth schemes

Formal rules for the maps to a chosen product of smooth schemes: they are determined by their
components (`smooth_ext`), composition with a map to a product (`comp_productLift`), and the
associativity isomorphism (`schemeAssoc`, `schemeAssocInv`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
open MotivicFinitePowerCycles

variable {k : Type} [Field k]

section Lift
variable {P : SmoothProductSystem k}

theorem productLift_fst_assoc {S X Y Z : SmoothScheme k} (f : S ⟶ X) (g : S ⟶ Y) (h : X ⟶ Z) :
    productLift P f g ≫ (P.geometry X Y).fst ≫ h = f ≫ h := by
  rw [← Category.assoc, productLift_fst]

theorem productLift_snd_assoc {S X Y Z : SmoothScheme k} (f : S ⟶ X) (g : S ⟶ Y) (h : Y ⟶ Z) :
    productLift P f g ≫ (P.geometry X Y).snd ≫ h = g ≫ h := by
  rw [← Category.assoc, productLift_snd]

end Lift

namespace Cylinder
variable (P : SmoothProductSystem k)

/- Maps to a product of smooth schemes are determined by their components: the lemma `pairExt` for
the maps of the category of smooth schemes. -/
lemma smooth_ext {V U T : SmoothScheme k} (a b : V ⟶ P.obj U T)
    (h₁ : a ≫ (P.geometry U T).fst = b ≫ (P.geometry U T).fst)
    (h₂ : a ≫ (P.geometry U T).snd = b ≫ (P.geometry U T).snd) : a = b :=
  MotivicAffinePowerQuotient.pairExt P h₁ h₂

end Cylinder

theorem comp_productLift {P : SmoothProductSystem k} {S T X Y : SmoothScheme k} (t : S ⟶ T)
    (f : T ⟶ X) (g : T ⟶ Y) : t ≫ productLift P f g = productLift P (t ≫ f) (t ≫ g) := by
  apply Cylinder.smooth_ext P
  · rw [Category.assoc, productLift_fst, productLift_fst]
  · rw [Category.assoc, productLift_snd, productLift_snd]

namespace Cylinder
variable (P : SmoothProductSystem k)

/- The associativity map of products of smooth schemes. -/
def schemeAssoc (U V W : SmoothScheme k) : P.obj (P.obj U V) W ⟶ P.obj U (P.obj V W) :=
  productLift P ((P.geometry _ _).fst ≫ (P.geometry U V).fst)
    (productLift P ((P.geometry _ _).fst ≫ (P.geometry U V).snd) (P.geometry _ _).snd)

/- Its inverse. -/
def schemeAssocInv (U V W : SmoothScheme k) : P.obj U (P.obj V W) ⟶ P.obj (P.obj U V) W :=
  productLift P (productLift P (P.geometry _ _).fst ((P.geometry _ _).snd ≫ (P.geometry V W).fst))
    ((P.geometry _ _).snd ≫ (P.geometry V W).snd)

lemma schemeAssoc_inv (U V W : SmoothScheme k) :
    schemeAssoc P U V W ≫ schemeAssocInv P U V W = 𝟙 _ := by
  unfold schemeAssoc schemeAssocInv
  apply smooth_ext P
  · apply smooth_ext P
    · simp only [Category.assoc, productLift_fst, Category.id_comp]
    · simp only [Category.assoc, productLift_fst, productLift_snd, productLift_snd_assoc,
        Category.id_comp]
  · simp only [Category.assoc, productLift_snd, productLift_snd_assoc, Category.id_comp]

lemma schemeAssocInv_hom (U V W : SmoothScheme k) :
    schemeAssocInv P U V W ≫ schemeAssoc P U V W = 𝟙 _ := by
  unfold schemeAssoc schemeAssocInv
  apply smooth_ext P
  · simp only [Category.assoc, productLift_fst, productLift_fst_assoc, Category.id_comp]
  · apply smooth_ext P
    · simp only [Category.assoc, productLift_fst, productLift_snd, productLift_fst_assoc,
        Category.id_comp]
    · simp only [Category.assoc, productLift_snd, Category.id_comp]

lemma assoc_fst {U V W : SmoothScheme k} :
    schemeAssoc P U V W ≫ (P.geometry U (P.obj V W)).fst =
      (P.geometry (P.obj U V) W).fst ≫ (P.geometry U V).fst :=
  productLift_fst P _ _

lemma assoc_snd_fst {U V W : SmoothScheme k} :
    schemeAssoc P U V W ≫ (P.geometry U (P.obj V W)).snd ≫ (P.geometry V W).fst =
      (P.geometry (P.obj U V) W).fst ≫ (P.geometry U V).snd := by
  unfold schemeAssoc
  rw [productLift_snd_assoc, productLift_fst]

lemma assoc_snd_snd {U V W : SmoothScheme k} :
    schemeAssoc P U V W ≫ (P.geometry U (P.obj V W)).snd ≫ (P.geometry V W).snd =
      (P.geometry (P.obj U V) W).snd := by
  unfold schemeAssoc
  rw [productLift_snd_assoc, productLift_snd]

end Cylinder

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
