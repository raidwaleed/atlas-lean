/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Functor
public import MathlibExt.CategoryTheory.Functor.BifunctorPowers

/-!
# Finite tensor powers and coherent ordered pairings

In any monoidal category, define the left-associated finite power by `X^0 = 𝟙` and `X^(n+1) =
X^n ⊗ X`. Applying a morphism to each factor gives its power map and a power functor.

The coherent splitting `X^(m+n) ≅ X^m ⊗ X^n` is natural and satisfies the unit and
associativity equations. A lax monoidal functor gives ordered pairing maps on the family of
images of these powers, with its unit and associative multiplication coherence.
-/

@[expose] public section

universe v u vD uD

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory.TensorPower

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Left associated finite tensor power.

Recursively set power zero to the tensor unit and the successor power to the preceding power
tensored with `X`. -/
noncomputable abbrev tensorPowObj (X : C) (n : ℕ) : C :=
  (Functor.BinaryPower.powerFunctor (MonoidalCategory.tensor C) (𝟙_ C) n).obj X

/-- Tensor power zero is the tensor unit.

The power-zero object is `𝟙_ C`. -/
@[simp]
theorem tensorPowObj_zero (X : C) : tensorPowObj X 0 = 𝟙_ C :=
  rfl

/-- Successor tensor power appends one factor.

The successor power is `tensorPowObj X n ⊗ X`. -/
@[simp]
theorem tensorPowObj_succ (X : C) (n : ℕ) :
    tensorPowObj X (n + 1) = tensorPowObj X n ⊗ X :=
  rfl

/-- Morphisms act on every finite tensor factor.

Define the power map recursively by the identity at zero and tensoring the preceding power map
with `f` at a successor. -/
noncomputable abbrev tensorPowMap {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    tensorPowObj X n ⟶ tensorPowObj Y n :=
  (Functor.BinaryPower.powerFunctor (MonoidalCategory.tensor C) (𝟙_ C) n).map f

/-- Power zero map is the unit identity.

Every morphism's power-zero map is the identity of the tensor unit. -/
@[simp]
theorem tensorPowMap_zero {X Y : C} (f : X ⟶ Y) :
    tensorPowMap f 0 = 𝟙 _ :=
  rfl

/-- Successor power map appends the given morphism.

The successor map is `tensorPowMap f n ⊗ₘ f`. -/
@[simp]
theorem tensorPowMap_succ {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    tensorPowMap f (n + 1) = tensorPowMap f n ⊗ₘ f :=
  rfl

/-- Finite tensor powers preserve identity morphisms.

The power of an identity morphism is the identity of that power object. -/
@[simp]
theorem tensorPowMap_id (X : C) (n : ℕ) :
    tensorPowMap (𝟙 X) n = 𝟙 _ := by
  exact (Functor.BinaryPower.powerFunctor (MonoidalCategory.tensor C) (𝟙_ C) n).map_id X

/-- Finite tensor powers preserve composition.

The power of `f ≫ g` is the power of `f` followed by the power of `g`. -/
theorem tensorPowMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    tensorPowMap (f ≫ g) n = tensorPowMap f n ≫ tensorPowMap g n := by
  exact (Functor.BinaryPower.powerFunctor (MonoidalCategory.tensor C) (𝟙_ C) n).map_comp f g

/-- Finite tensor power functor.

The recursively defined power objects and maps form an endofunctor for each natural power. -/
noncomputable abbrev tensorPowFunctor (n : ℕ) : C ⥤ C :=
  Functor.BinaryPower.powerFunctor (MonoidalCategory.tensor C) (𝟙_ C) n

/-- Object formula of the tensor power functor.

The power functor takes `X` to its recursively left-associated finite power. -/
@[simp]
theorem tensorPowFunctor_obj (n : ℕ) (X : C) :
    (tensorPowFunctor n).obj X = tensorPowObj X n :=
  rfl

/-- Map formula of the tensor power functor.

The power functor sends `f` to `tensorPowMap f n`. -/
@[simp]
theorem tensorPowFunctor_map (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (tensorPowFunctor n).map f = tensorPowMap f n :=
  rfl

/-- Splitting a finite tensor power into two blocks.

The coherent isomorphism takes power `m+n` to the tensor product of powers `m` and `n`. -/
noncomputable def tensorPowAddIso (X : C) (m : ℕ) : ∀ (n : ℕ),
    tensorPowObj X (m + n) ≅ tensorPowObj X m ⊗ tensorPowObj X n
  | 0 => (rightUnitor _).symm
  | n + 1 =>
      (tensorIso (tensorPowAddIso X m n) (Iso.refl X)) ≪≫
        associator _ _ _

/-- Right zero block splitting is the inverse right unitor.

The forward split map for a zero right block is the inverse right unitor. -/
theorem tensorPowAddIso_hom_zero_right (X : C) (m : ℕ) :
    (tensorPowAddIso X m 0).hom = (rightUnitor _).inv :=
  rfl

/-- Left zero block splitting agrees with the left unitor.

Splitting `0+n` and applying the left unitor gives the power-index equality transport to `n`. -/
theorem tensorPowAddIso_hom_zero_left (X : C) (n : ℕ) :
    (tensorPowAddIso X 0 n).hom ≫
        (leftUnitor (tensorPowObj X n)).hom =
      eqToHom (congrArg (tensorPowObj X) (Nat.zero_add n)) := by
  induction n with
  | zero =>
    rw [tensorPowAddIso_hom_zero_right] at ⊢
    change (rightUnitor (𝟙_ C)).inv ≫ (leftUnitor (𝟙_ C)).hom =
      𝟙 (𝟙_ C)
    have hUE : (leftUnitor (𝟙_ C)).hom = (rightUnitor (𝟙_ C)).hom :=
      unitors_equal
    rw [hUE, Iso.inv_hom_id]
  | succ n ih =>
    have hAdd : (tensorPowAddIso X 0 (n + 1)).hom =
          (tensorIso (tensorPowAddIso X 0 n) (Iso.refl X)).hom ≫
          (associator (tensorPowObj X 0)
            (tensorPowObj X n) X).hom := rfl
    have hIso : (tensorIso (tensorPowAddIso X 0 n) (Iso.refl X)).hom =
        (tensorPowAddIso X 0 n).hom ⊗ₘ 𝟙 X := rfl
    rw [hAdd, hIso] at ⊢
    let a2 : tensorPowObj X (0 + n) ⟶ 𝟙_ C ⊗ tensorPowObj X n :=
      Eq.mpr
        (congrArg (fun U => tensorPowObj X (0 + n) ⟶ U ⊗ tensorPowObj X n)
          (rfl : tensorPowObj X 0 = 𝟙_ C)) (tensorPowAddIso X 0 n).hom
    have hTri := leftUnitor_tensor_hom (tensorPowObj X n) X
    have hTriW : (leftUnitor (tensorPowObj X n ⊗ X)).hom =
        (associator (𝟙_ C) (tensorPowObj X n) X).inv ≫
        ((leftUnitor (tensorPowObj X n)).hom ⊗ₘ 𝟙 X) := by
      rw [hTri, ← tensorHom_id]
    have ih_t : a2 ≫ (leftUnitor (tensorPowObj X n)).hom =
        (eqToIso (congrArg (tensorPowObj X) (Nat.zero_add n))).hom := ih
    change ((a2 ⊗ₘ 𝟙 X) ≫ (associator (𝟙_ C) (tensorPowObj X n) X).hom) ≫
        (leftUnitor (tensorPowObj X n ⊗ X)).hom =
        (eqToIso (congrArg (tensorPowObj X) (Nat.zero_add (n + 1)))).hom
    rw [hTriW, Category.assoc, ← Category.assoc
      (associator (𝟙_ C) (tensorPowObj X n) X).hom
      (associator (𝟙_ C) (tensorPowObj X n) X).inv _,
      Iso.hom_inv_id, Category.id_comp, tensorHom_comp_tensorHom,
      Category.comp_id, ih_t]
    rw [eqToIso.hom, tensorHom_id, MonoidalCategory.eqToHom_whiskerRight]
    have hindex :
        congrArg (fun T => T ⊗ X) (congrArg (tensorPowObj X) (Nat.zero_add n)) =
          congrArg (fun k => tensorPowObj X k ⊗ X) (Nat.zero_add n) := by rfl
    rw [hindex]
    have hD : Nat.zero_add (n + 1) = congrArg Nat.succ (Nat.zero_add n) :=
      rfl
    rw [hD]
    rfl

/-- Power block splitting is natural in the powered object.

A morphism's full power map commutes with the splitting and the tensor of its two block power
maps. -/
theorem tensorPowAddIso_hom_naturality {X Y : C} (f : X ⟶ Y) (m n : ℕ) :
    tensorPowMap f (m + n) ≫ (tensorPowAddIso Y m n).hom =
      (tensorPowAddIso X m n).hom ≫
        ((tensorPowMap f m) ⊗ₘ (tensorPowMap f n)) := by
  induction n generalizing m with
  | zero =>
    rw [tensorPowAddIso_hom_zero_right, tensorPowAddIso_hom_zero_right]
    change tensorPowMap f m ≫ (rightUnitor _).inv =
      (rightUnitor _).inv ≫ (tensorPowMap f m ⊗ₘ 𝟙 _)
    have h := rightUnitor_naturality (tensorPowMap f m)
    have h' : (tensorPowMap f m ⊗ₘ 𝟙 _) ≫ (rightUnitor _).hom =
        (rightUnitor _).hom ≫ tensorPowMap f m := by
      rw [tensorHom_id]
      exact h
    rw [Iso.comp_inv_eq, Category.assoc, h',
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  | succ n ih =>
    have hMap : tensorPowMap f (m + (n + 1)) =
        tensorPowMap f (m + n) ⊗ₘ f := rfl
    have hMapN : tensorPowMap f (n + 1) =
        tensorPowMap f n ⊗ₘ f := rfl
    have hAddY : (tensorPowAddIso Y m (n + 1)).hom =
          (tensorIso (tensorPowAddIso Y m n) (Iso.refl Y)).hom ≫
          (associator (tensorPowObj Y m)
            (tensorPowObj Y n) Y).hom := rfl
    have hAddX : (tensorPowAddIso X m (n + 1)).hom =
          (tensorIso (tensorPowAddIso X m n) (Iso.refl X)).hom ≫
          (associator (tensorPowObj X m)
            (tensorPowObj X n) X).hom := rfl
    have hIsoY : (tensorIso (tensorPowAddIso Y m n) (Iso.refl Y)).hom =
        (tensorPowAddIso Y m n).hom ⊗ₘ 𝟙 Y := rfl
    have hIsoX : (tensorIso (tensorPowAddIso X m n) (Iso.refl X)).hom =
        (tensorPowAddIso X m n).hom ⊗ₘ 𝟙 X := rfl
    rw [hMap, hAddY, hAddX, hIsoY, hIsoX, hMapN]
    change (tensorPowMap f (m + n) ⊗ₘ f) ≫
        (((tensorPowAddIso Y m n).hom ⊗ₘ 𝟙 Y) ≫
          (associator (tensorPowObj Y m)
            (tensorPowObj Y n) Y).hom) =
      (((tensorPowAddIso X m n).hom ⊗ₘ 𝟙 X) ≫
        (associator (tensorPowObj X m)
          (tensorPowObj X n) X).hom) ≫
        (tensorPowMap f m ⊗ₘ (tensorPowMap f n ⊗ₘ f))
    have hNat := associator_naturality
      (tensorPowMap f m) (tensorPowMap f n) f
    simp only [← Category.assoc, tensorHom_comp_tensorHom,
      Category.comp_id, ih] at ⊢
    nth_rewrite 3 [← Category.id_comp f] at ⊢
    rw [← tensorHom_comp_tensorHom, Category.assoc, hNat,
      ← Category.assoc] at ⊢

/-- Natural isomorphism for tensor power block splitting.

The block-splitting isomorphisms assemble naturally over all objects. -/
noncomputable def tensorPowAddNatIso (m n : ℕ) :
    tensorPowFunctor (C := C) (m + n) ≅
      (tensorPowFunctor (C := C) m).prod' (tensorPowFunctor (C := C) n) ⋙
        MonoidalCategory.tensor C :=
  NatIso.ofComponents (fun X ↦ tensorPowAddIso X m n)
    (fun f ↦ tensorPowAddIso_hom_naturality f m n)

/-- Tensor power block splitting is associative.

The two splitting routes for three blocks agree after the associator and natural-number
addition transport. -/
theorem tensorPowAddIso_hom_assoc (X : C) (m n k : ℕ) :
    eqToHom (congrArg (tensorPowObj X) (Nat.add_assoc m n k)) ≫
        (tensorPowAddIso X m (n + k)).hom ≫
        (tensorPowObj X m ◁ (tensorPowAddIso X n k).hom) =
      (tensorPowAddIso X (m + n) k).hom ≫
        ((tensorPowAddIso X m n).hom ▷ tensorPowObj X k) ≫
        (associator _ _ _).hom := by
  induction k with
  | zero =>
    change 𝟙 _ ≫ (tensorPowAddIso X m n).hom ≫ tensorPowObj X m ◁ (ρ_ (tensorPowObj X n)).inv =
      (ρ_ (tensorPowObj X (m + n))).inv ≫ (tensorPowAddIso X m n).hom ▷ (𝟙_ C) ≫
        (α_ (tensorPowObj X m) (tensorPowObj X n) (𝟙_ C)).hom
    rw [Category.id_comp, ← rightUnitor_inv_naturality_assoc, rightUnitor_tensor_inv,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  | succ k ih =>
    have hsplit (a b : ℕ) : (tensorPowAddIso X a (b + 1)).hom =
        (tensorPowAddIso X a b).hom ▷ X ≫ (α_ (tensorPowObj X a) (tensorPowObj X b) X).hom := by
      rw [← tensorHom_id]
      rfl
    have hcast : eqToHom (congrArg (tensorPowObj X) (Nat.add_assoc m n (k + 1))) =
        eqToHom (congrArg (tensorPowObj X) (Nat.add_assoc m n k)) ▷ X := by
      rw [eqToHom_whiskerRight]
      rfl
    rw [hcast]
    change eqToHom (congrArg (tensorPowObj X) (Nat.add_assoc m n k)) ▷ X ≫
        (tensorPowAddIso X m (n + k + 1)).hom ≫
        tensorPowObj X m ◁ (tensorPowAddIso X n (k + 1)).hom =
      (tensorPowAddIso X (m + n) (k + 1)).hom ≫
        (tensorPowAddIso X m n).hom ▷ (tensorPowObj X k ⊗ X) ≫
        (α_ (tensorPowObj X m) (tensorPowObj X n) (tensorPowObj X k ⊗ X)).hom
    rw [hsplit m (n + k), hsplit n k, hsplit (m + n) k]
    -- Whisker the induction square by X and use the pentagon to reassociate its target.
    have step {A B M N K U V : C} (f : A ⟶ B) (g : B ⟶ M ⊗ U) (h : U ⟶ N ⊗ K)
        (p : A ⟶ V ⊗ K) (q : V ⟶ M ⊗ N)
        (e : f ≫ g ≫ M ◁ h = p ≫ q ▷ K ≫ (α_ M N K).hom) :
        f ▷ X ≫ (g ▷ X ≫ (α_ M U X).hom) ≫ M ◁ (h ▷ X ≫ (α_ N K X).hom) =
          (p ▷ X ≫ (α_ V K X).hom) ≫ q ▷ (K ⊗ X) ≫ (α_ M N (K ⊗ X)).hom := by
      simp only [Category.assoc, whiskerLeft_comp]
      rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, Category.assoc, e]
      simp only [comp_whiskerRight, Category.assoc, pentagon, associator_naturality_left_assoc]
    exact step _ _ _ _ _ ih

section LaxMonoidalImage

variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D]

/-- Ordered pairing on tensor powers under a lax monoidal functor.

Apply the lax tensor map and then the image of the inverse block split to pair image degrees
`p` and `q` into degree `p+q`. -/
noncomputable def laxTensorPowerPairing (G : C ⥤ D) [G.LaxMonoidal]
    (X : C) (p q : ℕ) :
    G.obj (TensorPower.tensorPowObj X p) ⊗
        G.obj (TensorPower.tensorPowObj X q) ⟶
      G.obj (TensorPower.tensorPowObj X (p + q)) :=
  Functor.LaxMonoidal.μ G _ _ ≫
    G.map (TensorPower.tensorPowAddIso X p q).inv

/-- Unit for the image tensor power family.

The lax monoidal unit maps the target tensor unit to the image of power zero. -/
noncomputable def laxTensorPowerUnit (G : C ⥤ D) [G.LaxMonoidal] (X : C) :
    𝟙_ D ⟶ G.obj (TensorPower.tensorPowObj X 0) :=
  Functor.LaxMonoidal.ε G

/-- Lax power pairings are natural in the base object.

The tensor of the two image power maps commutes with the ordered pairing and the full image
power map. -/
theorem laxTensorPowerPairing_naturality (G : C ⥤ D) [G.LaxMonoidal]
    {X Y : C} (f : X ⟶ Y) (p q : ℕ) :
    (G.map (TensorPower.tensorPowMap f p) ⊗ₘ
        G.map (TensorPower.tensorPowMap f q)) ≫
        laxTensorPowerPairing G Y p q =
      laxTensorPowerPairing G X p q ≫
        G.map (TensorPower.tensorPowMap f (p + q)) := by
  unfold laxTensorPowerPairing
  rw [Functor.LaxMonoidal.μ_natural_assoc]
  simp only [Category.assoc, ← G.map_comp]
  congr 1
  apply congrArg G.map
  apply (cancel_mono (TensorPower.tensorPowAddIso Y p q).hom).mp
  simp [TensorPower.tensorPowAddIso_hom_naturality]

set_option backward.isDefEq.respectTransparency false in
/-- Lax power pairing satisfies the left unit equation.

The unit in degree zero paired on the left gives the left unitor followed by the required
`0+p` index transport. -/
theorem laxTensorPowerPairing_zero_left (G : C ⥤ D) [G.LaxMonoidal]
    (X : C) (p : ℕ) :
    (laxTensorPowerUnit G X ▷ G.obj (TensorPower.tensorPowObj X p)) ≫
        laxTensorPowerPairing G X 0 p =
      (λ_ (G.obj (TensorPower.tensorPowObj X p))).hom ≫
        eqToHom (congrArg
          (fun n ↦ G.obj (TensorPower.tensorPowObj X n))
          (Nat.zero_add p).symm) := by
  have hAdd : (TensorPower.tensorPowAddIso X 0 p).inv =
      (λ_ (TensorPower.tensorPowObj X p)).hom ≫
        eqToHom (congrArg (TensorPower.tensorPowObj X)
          (Nat.zero_add p).symm) := by
    let e := eqToIso
      (congrArg (TensorPower.tensorPowObj X) (Nat.zero_add p))
    have h₁ : (λ_ (TensorPower.tensorPowObj X p)).hom =
        (TensorPower.tensorPowAddIso X 0 p).inv ≫ e.hom :=
      (Iso.eq_inv_comp (TensorPower.tensorPowAddIso X 0 p)).2
        (TensorPower.tensorPowAddIso_hom_zero_left X p)
    exact ((Iso.comp_inv_eq e).2 h₁).symm
  change (Functor.LaxMonoidal.ε G ▷
      G.obj (TensorPower.tensorPowObj X p)) ≫
      Functor.LaxMonoidal.μ G (𝟙_ C) (TensorPower.tensorPowObj X p) ≫
      G.map (TensorPower.tensorPowAddIso X 0 p).inv = _
  rw [hAdd, G.map_comp]
  rw [← Functor.LaxMonoidal.left_unitality_assoc, eqToHom_map]

set_option backward.isDefEq.respectTransparency false in
/-- Lax power pairing satisfies the right unit equation.

Pairing the unit on the right gives the right unitor. -/
theorem laxTensorPowerPairing_zero_right (G : C ⥤ D) [G.LaxMonoidal]
    (X : C) (p : ℕ) :
    (G.obj (TensorPower.tensorPowObj X p) ◁ laxTensorPowerUnit G X) ≫
        laxTensorPowerPairing G X p 0 =
      (ρ_ (G.obj (TensorPower.tensorPowObj X p))).hom := by
  change (G.obj (TensorPower.tensorPowObj X p) ◁
      Functor.LaxMonoidal.ε G) ≫
      Functor.LaxMonoidal.μ G (TensorPower.tensorPowObj X p) (𝟙_ C) ≫
      G.map (TensorPower.tensorPowAddIso X p 0).inv = _
  have hAdd : (TensorPower.tensorPowAddIso X p 0).inv =
      (ρ_ (TensorPower.tensorPowObj X p)).hom :=
    (Iso.inv_eq_inv (TensorPower.tensorPowAddIso X p 0)
      (ρ_ (TensorPower.tensorPowObj X p)).symm).2
        (TensorPower.tensorPowAddIso_hom_zero_right X p)
  rw [hAdd]
  simpa only [← Category.assoc] using
      (Functor.LaxMonoidal.right_unitality G
        (TensorPower.tensorPowObj X p)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Lax power pairings satisfy ordered associativity.

The two triple pairing routes agree after the associator and the degree equality `(p+q)+r =
p+(q+r)`. -/
theorem laxTensorPowerPairing_assoc (G : C ⥤ D) [G.LaxMonoidal]
    (X : C) (p q r : ℕ) :
    (laxTensorPowerPairing G X p q ▷ G.obj (TensorPower.tensorPowObj X r)) ≫
        laxTensorPowerPairing G X (p + q) r ≫
        eqToHom (congrArg
          (fun n ↦ G.obj (TensorPower.tensorPowObj X n))
          (Nat.add_assoc p q r)) =
      (α_ (G.obj (TensorPower.tensorPowObj X p))
        (G.obj (TensorPower.tensorPowObj X q))
        (G.obj (TensorPower.tensorPowObj X r))).hom ≫
        (G.obj (TensorPower.tensorPowObj X p) ◁ laxTensorPowerPairing G X q r) ≫
        laxTensorPowerPairing G X p (q + r) := by
  simp only [← tensorHom_id, ← id_tensorHom]
  have hSource :
      ((TensorPower.tensorPowAddIso X p q).inv ▷
          TensorPower.tensorPowObj X r) ≫
          (TensorPower.tensorPowAddIso X (p + q) r).inv ≫
          eqToHom (congrArg (TensorPower.tensorPowObj X)
            (Nat.add_assoc p q r)) =
        (α_ (TensorPower.tensorPowObj X p)
          (TensorPower.tensorPowObj X q)
          (TensorPower.tensorPowObj X r)).hom ≫
          (TensorPower.tensorPowObj X p ◁
            (TensorPower.tensorPowAddIso X q r).inv) ≫
          (TensorPower.tensorPowAddIso X p (q + r)).inv := by
    apply (cancel_mono
      ((TensorPower.tensorPowAddIso X p (q + r)).hom ≫
        (𝟙 (TensorPower.tensorPowObj X p) ⊗ₘ
          (TensorPower.tensorPowAddIso X q r).hom))).mp
    simp only [Category.assoc]
    have hAssoc := TensorPower.tensorPowAddIso_hom_assoc X p q r
    simp only [id_tensorHom] at ⊢
    slice_lhs 3 5 =>
      rw [hAssoc]
    simp
  unfold laxTensorPowerPairing
  simp only [tensorHom_id, comp_whiskerRight, id_tensorHom,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc]
  rw [← Functor.LaxMonoidal.associativity_assoc]
  rw [← eqToHom_map G
    (congrArg (TensorPower.tensorPowObj X) (Nat.add_assoc p q r))]
  simp only [← G.map_comp]
  rw [hSource]

end LaxMonoidalImage

end CategoryTheory.MonoidalCategory.TensorPower
