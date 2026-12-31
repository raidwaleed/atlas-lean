/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Correspondences.ExternalGraph
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.RepresentedCylinder
public import MathlibExt.AlgebraicGeometry.MotivicCycleProducts

/-!
# Associativity of the products of finite cycles

External products of finite cycles are functorial for the composition of correspondences
(`externalCycles_comp`, from the tensor product of correspondences). From this and the
associativity of external products on generators (`externalCycles_assoc`, stated as a hypothesis),
the diagonal products of cycles into tori are associative.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
    MotivicStandardSchemes
open MotivicCycleProducts MotivicFinitePowerCycles GraphProducts

variable {k : Type} [Field k] {D : CompositionSystem k} {G : GraphSystem k} [CorrespondenceLaws D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}

/- **External products are functorial for composition.** -/
private theorem externalCycles_comp (C : CorrespondenceProductModel D G P E) {U X X' V Y Y' :
    SmoothScheme k}
    (a : Cycles U X) (a' : Cycles X X') (b : Cycles V Y) (b' : Cycles Y Y') :
    externalCycles E (composeCycles D a a') (composeCycles D b b') =
      composeCycles D (externalCycles E a b) (externalCycles E a' b') := by
  let T := C.tensor
  have h₁ := C.maps_eq ⟨U⟩ ⟨X⟩ ⟨V⟩ ⟨Y⟩ a b
  have h₂ := C.maps_eq ⟨X⟩ ⟨X'⟩ ⟨Y⟩ ⟨Y'⟩ a' b'
  have h₃ := C.maps_eq ⟨U⟩ ⟨X'⟩ ⟨V⟩ ⟨Y'⟩ (show (⟨U⟩ : CorrespondenceObject D G) ⟶ ⟨X'⟩ from
    (show (⟨U⟩ : CorrespondenceObject D G) ⟶ ⟨X⟩ from a)
        ≫ (show (⟨X⟩ : CorrespondenceObject D G) ⟶ ⟨X'⟩ from a'))
    ((show (⟨V⟩ : CorrespondenceObject D G) ⟶ ⟨Y⟩ from b)
        ≫ (show (⟨Y⟩ : CorrespondenceObject D G) ⟶ ⟨Y'⟩ from b'))
  change _ = (show (⟨P.obj U V⟩ : CorrespondenceObject D G) ⟶ ⟨P.obj X Y⟩
      from externalCycles E a b) ≫
    (show (⟨P.obj X Y⟩ : CorrespondenceObject D G) ⟶ ⟨P.obj X' Y'⟩ from externalCycles E a' b')
  refine h₃.symm.trans ?_
  rw [← h₁, ← h₂]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  congr 2
  rw [← Category.assoc ((T.map a').app _), ← NatTrans.naturality, Category.assoc]

section Schemes
variable (P)

lemma productMap_eq {U X V Y : SmoothScheme k} (a : U ⟶ X) (b : V ⟶ Y) :
    productMap P a b = productLift P ((P.geometry U V).fst ≫ a) ((P.geometry U V).snd ≫ b) := by
  apply smooth_ext P
  · exact (productMap_fst a b).trans (productLift_fst P _ _).symm
  · exact (productMap_snd a b).trans (productLift_snd P _ _).symm

/- The two ways of forming the triple diagonal agree. -/
private lemma diagonal_assoc (U : SmoothScheme k) :
    smoothDiagonal P U ≫ productMap P (smoothDiagonal P U) (𝟙 U) ≫ schemeAssoc P U U U =
      smoothDiagonal P U ≫ productMap P (𝟙 U) (smoothDiagonal P U) := by
  have hd : smoothDiagonal P U = productLift P (𝟙 U) (𝟙 U) := rfl
  rw [productMap_eq, productMap_eq]
  unfold schemeAssoc
  simp only [comp_productLift, hd, productLift_fst, productLift_snd, productLift_fst_assoc,
    Category.comp_id]

end Schemes

section Assembly
variable {A : StandardSchemes P}

/- Transport of cycles along an equality of exponents is composition with the graph of `eqToHom`. -/
private lemma cycles_cast {U : SmoothScheme k} {n m : ℕ} (h : n = m) (x : Cycles U (A.torus n)) :
    cast (congrArg (fun n => Cycles U (A.torus n)) h) x =
      composeCycles D x (graphCycle G (eqToHom (congrArg A.torus h))) := by
  subst h
  exact (CorrespondenceLaws.right_unit _ _ x).symm

/- External products as a function on correspondences. -/
abbrev extCor {U X V Y : SmoothScheme k} (a : (⟨U⟩ : CorrespondenceObject D G) ⟶ ⟨X⟩)
    (b : (⟨V⟩ : CorrespondenceObject D G) ⟶ ⟨Y⟩) : (⟨P.obj U V⟩ : CorrespondenceObject D G) ⟶ ⟨P.obj
        X Y⟩ :=
  externalCycles E a b

lemma extCor_comp (C : CorrespondenceProductModel D G P E) {U X X' V Y Y' : SmoothScheme k}
    (a : (⟨U⟩ : CorrespondenceObject D G) ⟶ ⟨X⟩) (a' : (⟨X⟩ : CorrespondenceObject D G) ⟶ ⟨X'⟩)
    (b : (⟨V⟩ : CorrespondenceObject D G) ⟶ ⟨Y⟩) (b' : (⟨Y⟩ : CorrespondenceObject D G) ⟶ ⟨Y'⟩) :
    extCor (E := E) (a ≫ a') (b ≫ b') = extCor (E := E) a b ≫ extCor (E := E) a' b' :=
  externalCycles_comp C a a' b b'

lemma extCor_graph {U X V Y : SmoothScheme k} (f : U ⟶ X) (g : V ⟶ Y) :
    extCor (E := E) (D := D) ((graphFunctor D G).map f) ((graphFunctor D G).map g)
        = (graphFunctor D G).map (productMap P f g) :=
  external_graph E G f g

/- **The diagonal products of cycles into tori are associative**, given the associativity of
external products of cycles and of the concatenation of tori. -/
private theorem diagonalCycleProduct_assoc_of (C : CorrespondenceProductModel D G P E) (J :
    TorusConcatenation A)
    (hassoc : ∀ {U X V Y W Z : SmoothScheme k} (a : Cycles U X) (b : Cycles V Y) (c : Cycles W Z),
      composeCycles D (externalCycles E (externalCycles E a b) c) (graphCycle G (schemeAssoc P X Y
          Z)) =
        composeCycles D (graphCycle G (schemeAssoc P U V W))
            (externalCycles E a (externalCycles E b c)))
    (p q r : ℕ)
    (htorus : schemeAssocInv P (A.torus p) (A.torus q) (A.torus r) ≫
        productMap P (J.iso p q).hom (𝟙 _) ≫ (J.iso (p + q) r).hom ≫
          eqToHom (congrArg A.torus (Nat.add_assoc p q r)) =
      productMap P (𝟙 _) (J.iso q r).hom ≫ (J.iso p (q + r)).hom)
    (U : SmoothScheme k) (z : Cycles U (A.torus p)) (w : Cycles U (A.torus q))
    (v : Cycles U (A.torus r)) :
    cast (congrArg (fun n => Cycles U (A.torus n)) (Nat.add_assoc p q r))
        (diagonalCycleProduct (D := D) (G := G) (E := E) J (p + q) r U
          (diagonalCycleProduct (D := D) (G := G) (E := E) J p q U z w) v) =
      diagonalCycleProduct (D := D) (G := G) (E := E) J p (q + r) U z
        (diagonalCycleProduct (D := D) (G := G) (E := E) J q r U w v) := by
  rw [cycles_cast (D := D) (G := G) (Nat.add_assoc p q r)]
  let z' : (⟨U⟩ : CorrespondenceObject D G) ⟶ ⟨A.torus p⟩ := z
  let w' : (⟨U⟩ : CorrespondenceObject D G) ⟶ ⟨A.torus q⟩ := w
  let v' : (⟨U⟩ : CorrespondenceObject D G) ⟶ ⟨A.torus r⟩ := v
  have hz : z' = (graphFunctor D G).map (𝟙 U) ≫ z' ≫ (graphFunctor D G).map (𝟙 _) := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id z').symm
  have hv : v' = (graphFunctor D G).map (𝟙 U) ≫ v' ≫ (graphFunctor D G).map (𝟙 _) := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id v').symm
  -- the left side
  have hL : extCor (E := E) ((graphFunctor D G).map (smoothDiagonal P U) ≫ extCor (E := E) z' w'
      ≫ (graphFunctor D G).map (J.iso p q).hom) v' =
      (graphFunctor D G).map (productMap P (smoothDiagonal P U) (𝟙 U)) ≫ extCor (E := E)
          (extCor (E := E) z' w') v' ≫
        (graphFunctor D G).map (productMap P (J.iso p q).hom (𝟙 _)) := by
    conv_lhs => rw [hv]
    rw [extCor_comp C, extCor_comp C, extCor_graph, extCor_graph]
  -- the right side
  have hR : extCor (E := E) z' ((graphFunctor D G).map (smoothDiagonal P U) ≫ extCor (E := E) w' v'
      ≫ (graphFunctor D G).map (J.iso q r).hom) =
      (graphFunctor D G).map (productMap P (𝟙 U) (smoothDiagonal P U)) ≫ extCor (E := E) z'
          (extCor (E := E) w' v') ≫
        (graphFunctor D G).map (productMap P (𝟙 _) (J.iso q r).hom) := by
    conv_lhs => rw [hz]
    rw [extCor_comp C, extCor_comp C, extCor_graph, extCor_graph]
  -- associativity of external products
  have hA : extCor (E := E) (extCor (E := E) z' w') v'
      = (graphFunctor D G).map (schemeAssoc P U U U) ≫
      extCor (E := E) z' (extCor (E := E) w' v')
          ≫ (graphFunctor D G).map (schemeAssocInv P (A.torus p) (A.torus q) (A.torus r)) := by
    have h := hassoc z w v
    change extCor (E := E) (extCor (E := E) z' w') v' ≫
        (graphFunctor D G).map (schemeAssoc P _ _ _) =
      (graphFunctor D G).map (schemeAssoc P U U U) ≫ extCor (E := E) z' (extCor (E := E) w' v') at h
    rw [← Category.assoc, ← h, Category.assoc, ← CategoryTheory.Functor.map_comp, schemeAssoc_inv,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  change ((graphFunctor D G).map (smoothDiagonal P U) ≫ extCor (E := E)
      ((graphFunctor D G).map (smoothDiagonal P U) ≫ extCor (E := E) z' w' ≫
      (graphFunctor D G).map (J.iso p q).hom) v' ≫ (graphFunctor D G).map (J.iso (p + q) r).hom)
          ≫ (graphFunctor D G).map (eqToHom (congrArg A.torus (Nat.add_assoc p q r))) =
    (graphFunctor D G).map (smoothDiagonal P U) ≫ extCor (E := E) z'
        ((graphFunctor D G).map (smoothDiagonal P U) ≫ extCor (E := E) w' v' ≫
      (graphFunctor D G).map (J.iso q r).hom) ≫ (graphFunctor D G).map (J.iso p (q + r)).hom
  have e₁ : (graphFunctor D G).map (smoothDiagonal P U) ≫ (graphFunctor D G).map
      (productMap P (smoothDiagonal P U) (𝟙 U)) ≫ (graphFunctor D G).map (schemeAssoc P U U U) =
      (graphFunctor D G).map (smoothDiagonal P U)
          ≫ (graphFunctor D G).map (productMap P (𝟙 U) (smoothDiagonal P U)) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp,
      diagonal_assoc]
  have e₂ : (graphFunctor D G).map (schemeAssocInv P (A.torus p) (A.torus q) (A.torus r)) ≫
      (graphFunctor D G).map (productMap P (J.iso p q).hom (𝟙 _))
          ≫ (graphFunctor D G).map (J.iso (p + q) r).hom ≫
        (graphFunctor D G).map (eqToHom (congrArg A.torus (Nat.add_assoc p q r))) =
      (graphFunctor D G).map (productMap P (𝟙 _) (J.iso q r).hom)
          ≫ (graphFunctor D G).map (J.iso p (q + r)).hom := by
    simp only [← CategoryTheory.Functor.map_comp]
    rw [htorus]
  rw [hL, hR, hA]
  simp only [Category.assoc]
  rw [e₂, reassoc_of% e₁]

end Assembly

section TorusRings

/- The identification of Laurent polynomial rings along an equality of numbers of variables. -/
def castR {n m : ℕ} (h : n = m) : torusRing k n →ₐ[k] torusRing k m := by
  subst h
  exact AlgHom.id k _

private lemma castR_single {n m : ℕ} (h : n = m) (v : Fin n → ℤ) (a : k) :
    castR h (AddMonoidAlgebra.single v a) = AddMonoidAlgebra.single (fun i =>
        v (Fin.cast h.symm i)) a := by
  subst h
  rfl

variable {A : StandardSchemes P} (J : TorusConcatenation A) (p q r : ℕ)

/- The first coordinates, two ways. -/
private lemma first_first :
    ((J.firstRing (p + q) r).comp (J.firstRing p q) : torusRing k p →ₐ[k] torusRing k (p + q + r)) =
      (castR (Nat.add_assoc p q r).symm).comp (J.firstRing p (q + r)) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro v
    simp only [AlgHom.comp_apply, J.first_monomial, castR_single]
    congr 1
    funext i
    rw [Fin.append_assoc]
    congr 1
    funext j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simp [Fin.append_left]
    · simp only [Fin.append_right]
      refine Fin.addCases (fun c => ?_) (fun c => ?_) b <;> simp [Fin.append_left, Fin.append_right]
  · exact Subsingleton.elim _ _

/- The middle coordinates, two ways. -/
private lemma second_first :
    ((J.firstRing (p + q) r).comp (J.secondRing p q) : torusRing k q →ₐ[k] torusRing k
        (p + q + r)) =
      (castR (Nat.add_assoc p q r).symm).comp
          ((J.secondRing p (q + r)).comp (J.firstRing q r)) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro v
    simp only [AlgHom.comp_apply, J.first_monomial, J.second_monomial, castR_single]
    congr 1
    funext i
    rw [Fin.append_assoc]
    rfl
  · exact Subsingleton.elim _ _

/- The last coordinates, two ways. -/
private lemma second_second :
    (J.secondRing (p + q) r : torusRing k r →ₐ[k] torusRing k (p + q + r)) =
      (castR (Nat.add_assoc p q r).symm).comp
          ((J.secondRing p (q + r)).comp (J.secondRing q r)) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro v
    simp only [AlgHom.comp_apply, J.second_monomial, castR_single]
    congr 1
    funext i
    have e : (fun _ : Fin (p + q) => (0 : ℤ)) = Fin.append (fun _ : Fin p => (0 : ℤ)) (fun _ : Fin q
        => 0) := by
      funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp [Fin.append_left, Fin.append_right]
    rw [e, Fin.append_assoc]
    rfl
  · exact Subsingleton.elim _ _

/- The identification of tori along an equality, in coordinates. -/
private lemma eqToHom_torus {n m : ℕ} (h : n = m) :
    (eqToHom (congrArg A.torus h)).left ≫ (A.torusIso m).hom =
      (A.torusIso n).hom ≫ Spec.map (CommRingCat.ofHom (castR (k := k) h.symm).toRingHom) := by
  subst h
  change 𝟙 _ ≫ _ = _ ≫ Spec.map (𝟙 _)
  rw [Spec.map_id, Category.id_comp, Category.comp_id]

/- Composites of coordinate maps. -/
lemma spec_comp {a b c : ℕ} (f : torusRing k a →ₐ[k] torusRing k b) (g : torusRing k b →ₐ[k]
    torusRing k c) :
    Spec.map (CommRingCat.ofHom (g.comp f).toRingHom) =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
  rw [← Spec.map_comp]
  rfl

/- **The first coordinates of the reassociation of tori.** -/
private lemma torus_first :
    (eqToHom (congrArg A.torus (Nat.add_assoc p q r))).left ≫ (J.iso p (q + r)).inv.left ≫
        (P.geometry (A.torus p) (A.torus (q + r))).fst.left =
      (J.iso (p + q) r).inv.left ≫ (P.geometry (A.torus (p + q)) (A.torus r)).fst.left ≫
        (J.iso p q).inv.left ≫ (P.geometry (A.torus p) (A.torus q)).fst.left := by
  rw [J.first_coordinate, J.first_coordinate, ← Category.assoc (J.iso (p + q) r).inv.left,
      J.first_coordinate]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, eqToHom_torus (A := A) (Nat.add_assoc p q r), Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc, ← spec_comp, ← spec_comp, first_first]

private lemma first_assoc (a b : ℕ) {Z : Scheme.{0}} (h : (A.torus a).scheme.left ⟶ Z) :
    (J.iso a b).inv.left ≫ (P.geometry (A.torus a) (A.torus b)).fst.left ≫ h =
      (A.torusIso (a + b)).hom ≫ Spec.map (CommRingCat.ofHom (J.firstRing a b).toRingHom) ≫
        (A.torusIso a).inv ≫ h := by
  rw [← Category.assoc, J.first_coordinate]
  simp only [Category.assoc]

private lemma second_assoc (a b : ℕ) {Z : Scheme.{0}} (h : (A.torus b).scheme.left ⟶ Z) :
    (J.iso a b).inv.left ≫ (P.geometry (A.torus a) (A.torus b)).snd.left ≫ h =
      (A.torusIso (a + b)).hom ≫ Spec.map (CommRingCat.ofHom (J.secondRing a b).toRingHom) ≫
        (A.torusIso b).inv ≫ h := by
  rw [← Category.assoc, J.second_coordinate]
  simp only [Category.assoc]

/- **The middle coordinates of the reassociation of tori.** -/
private lemma torus_second :
    (eqToHom (congrArg A.torus (Nat.add_assoc p q r))).left ≫ (J.iso p (q + r)).inv.left ≫
        (P.geometry (A.torus p) (A.torus (q + r))).snd.left ≫ (J.iso q r).inv.left ≫
          (P.geometry (A.torus q) (A.torus r)).fst.left =
      (J.iso (p + q) r).inv.left ≫ (P.geometry (A.torus (p + q)) (A.torus r)).fst.left ≫
        (J.iso p q).inv.left ≫ (P.geometry (A.torus p) (A.torus q)).snd.left := by
  rw [second_assoc, J.first_coordinate, first_assoc, J.second_coordinate]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc, eqToHom_torus (A := A) (Nat.add_assoc p q r), Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← spec_comp, ← spec_comp, ← spec_comp,
    second_first, AlgHom.comp_assoc]

/- **The last coordinates of the reassociation of tori.** -/
private lemma torus_third :
    (eqToHom (congrArg A.torus (Nat.add_assoc p q r))).left ≫ (J.iso p (q + r)).inv.left ≫
        (P.geometry (A.torus p) (A.torus (q + r))).snd.left ≫ (J.iso q r).inv.left ≫
          (P.geometry (A.torus q) (A.torus r)).snd.left =
      (J.iso (p + q) r).inv.left ≫ (P.geometry (A.torus (p + q)) (A.torus r)).snd.left := by
  rw [second_assoc, J.second_coordinate, J.second_coordinate]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc, eqToHom_torus (A := A) (Nat.add_assoc p q r), Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc, ← spec_comp, ← spec_comp, second_second,
      AlgHom.comp_assoc]

private lemma torus_first' :
    eqToHom (congrArg A.torus (Nat.add_assoc p q r)) ≫ (J.iso p (q + r)).inv ≫
        (P.geometry (A.torus p) (A.torus (q + r))).fst =
      (J.iso (p + q) r).inv ≫ (P.geometry (A.torus (p + q)) (A.torus r)).fst ≫
        (J.iso p q).inv ≫ (P.geometry (A.torus p) (A.torus q)).fst :=
  Over.OverMorphism.ext (torus_first J p q r)

private lemma torus_second' :
    eqToHom (congrArg A.torus (Nat.add_assoc p q r)) ≫ (J.iso p (q + r)).inv ≫
        (P.geometry (A.torus p) (A.torus (q + r))).snd ≫ (J.iso q r).inv ≫
          (P.geometry (A.torus q) (A.torus r)).fst =
      (J.iso (p + q) r).inv ≫ (P.geometry (A.torus (p + q)) (A.torus r)).fst ≫
        (J.iso p q).inv ≫ (P.geometry (A.torus p) (A.torus q)).snd :=
  Over.OverMorphism.ext (torus_second J p q r)

private lemma torus_third' :
    eqToHom (congrArg A.torus (Nat.add_assoc p q r)) ≫ (J.iso p (q + r)).inv ≫
        (P.geometry (A.torus p) (A.torus (q + r))).snd ≫ (J.iso q r).inv ≫
          (P.geometry (A.torus q) (A.torus r)).snd =
      (J.iso (p + q) r).inv ≫ (P.geometry (A.torus (p + q)) (A.torus r)).snd :=
  Over.OverMorphism.ext (torus_third J p q r)

/- **Concatenation of tori is associative.** -/
private theorem torus_assoc :
    schemeAssocInv P (A.torus p) (A.torus q) (A.torus r) ≫ productMap P (J.iso p q).hom (𝟙 _) ≫
        (J.iso (p + q) r).hom ≫ eqToHom (congrArg A.torus (Nat.add_assoc p q r)) =
      productMap P (𝟙 _) (J.iso q r).hom ≫ (J.iso p (q + r)).hom := by
  rw [productMap_eq, productMap_eq, ← cancel_mono (J.iso p (q + r)).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold schemeAssocInv
  apply smooth_ext P
  · simp only [Category.assoc, productLift_fst, torus_first', productLift_fst_assoc,
      Iso.hom_inv_id_assoc,
      ]
  · rw [← cancel_mono (J.iso q r).inv]
    apply smooth_ext P
    · simp only [Category.assoc, productLift_snd, torus_second', productLift_fst_assoc,
        Iso.hom_inv_id_assoc]
    · simp only [Category.assoc, productLift_snd, torus_third', Iso.hom_inv_id_assoc,
        ]

end TorusRings

/- **The diagonal products of cycles into tori are associative**, given the associativity of
external products of cycles (the geometric input). -/
theorem diagonalCycleProduct_assoc_of_ext {A : StandardSchemes P} (C : CorrespondenceProductModel D
    G P E)
    (J : TorusConcatenation A)
    (hassoc : ∀ {U X V Y W Z : SmoothScheme k} (a : Cycles U X) (b : Cycles V Y) (c : Cycles W Z),
      composeCycles D (externalCycles E (externalCycles E a b) c) (graphCycle G (schemeAssoc P X Y
          Z)) =
        composeCycles D (graphCycle G (schemeAssoc P U V W))
            (externalCycles E a (externalCycles E b c)))
    (p q r : ℕ) (U : SmoothScheme k) (z : Cycles U (A.torus p)) (w : Cycles U (A.torus q))
    (v : Cycles U (A.torus r)) :
    cast (congrArg (fun n => Cycles U (A.torus n)) (Nat.add_assoc p q r))
        (diagonalCycleProduct (D := D) (G := G) (E := E) J (p + q) r U
          (diagonalCycleProduct (D := D) (G := G) (E := E) J p q U z w) v) =
      diagonalCycleProduct (D := D) (G := G) (E := E) J p (q + r) U z
        (diagonalCycleProduct (D := D) (G := G) (E := E) J q r U w v) :=
  diagonalCycleProduct_assoc_of C J hassoc p q r (torus_assoc J p q r) U z w v

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
