/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/

module

public import MathlibExt.CategoryTheory.Monad.CartesianClassifyingBarNaturality
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Topological classifying and universal bar constructions

Let G be a monoid with a topology and continuous multiplication. In the cartesian category of
topological spaces, the simplicial bars B(*,G,*) and B(G,G,*) have degree spaces homeomorphic
to Gⁿ and Gⁿ⁺¹, respectively. The universal-to-classifying bar map is a component of a natural
transformation. Continuous homomorphisms between such monoids induce simplicial maps of both
bars, and the maps of universal bars are compatible with the augmentation to the point.

In classifying-bar tuple coordinates, the first and last faces delete the first and last
entries, interior faces multiply adjacent entries in order, and degeneracies insert 1. In
universal-bar coordinates, the regular leading factor is retained by the interior faces and
degeneracies: every face except the last multiplies an adjacent pair, the last deletes the
last entry, and the i-th degeneracy inserts 1 at position i+1. The power-coordinate laws
account for the reversal between monad positions and displayed tuple indices.

The augmented universal bar has an extra degeneracy, a section of its augmentation and a
simplicial contraction homotopy from the augmentation-section composite to its identity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite

namespace CategoryTheory
namespace Monad

universe u

variable (G : Type u) [TopologicalSpace G] [Monoid G] [ContinuousMul G]

/-- The topological space underlying a monoid.

Bundle G with its specified topology as an object of TopCat. -/
@[reducible]
def GTop : TopCat.{u} :=
  TopCat.of G

/-- The unit map of the topological monoid object.

The map from the cartesian tensor unit to G is the constant continuous map with value 1. -/
noncomputable def GTopOne : 𝟙_ (TopCat.{u}) ⟶ GTop G :=
  TopCat.ofHom ⟨fun _ => 1, continuous_const⟩

/-- The multiplication map of the topological monoid object.

For a monoid G with continuous multiplication, this continuous map G × G → G sends (g,h) to
gh. -/
noncomputable def GTopMul : GTop G ⊗ GTop G ⟶ GTop G :=
  TopCat.ofHom ⟨fun p => p.1 * p.2, continuous_mul⟩

/-- The internal monoid structure in topological spaces.

The usual unit and continuous multiplication of G make its bundled space a monoid object in
the cartesian category TopCat. -/
@[instance_reducible]
noncomputable def GTopMonObj : MonObj (GTop G) where
  one := GTopOne G
  mul := GTopMul G
  one_mul := by
    apply TopCat.hom_ext
    ext p
    change 1 * p.2 = p.2
    exact one_mul _
  mul_one := by
    apply TopCat.hom_ext
    ext p
    change p.1 * 1 = p.1
    exact mul_one _
  mul_assoc := by
    apply TopCat.hom_ext
    ext p
    change (p.1.1 * p.1.2) * p.2 = p.1.1 * (p.1.2 * p.2)
    exact mul_assoc _ _ _

attribute [local instance] GTopMonObj

/-- The bundled internal topological monoid.

Bundle G and its internal unit and multiplication as an object of the category of monoid
objects in TopCat. -/
noncomputable abbrev GTopMon : Mon TopCat.{u} where
  X := GTop G

/-- The carrier object of the bundled topological monoid.

The underlying topological object of GTopMon G is GTop G. -/
@[simp]
theorem GTopMon_X : (GTopMon G).X = GTop G :=
  rfl

/-- The cartesian unit topological space.

The space topPoint is the tensor unit of TopCat, hence a one-point space. -/
@[reducible]
def topPoint : TopCat.{u} :=
  𝟙_ (TopCat.{u})

/-- The topological classifying bar of a monoid.

For a topological monoid G with continuous multiplication, this is the two-sided simplicial
bar B(*,G,*) in TopCat. Its degree-n space is homeomorphic to Gⁿ. -/
noncomputable def BBar : SimplicialObject TopCat.{u} :=
  (ClassifyingBar.classifyingBarFunctor TopCat.{u}).obj (GTopMon G)

/-- The topological universal bar of a monoid.

For a topological monoid G with continuous multiplication, this is B(G,G,*) with the regular
right endpoint action. Its degree-n space is homeomorphic to Gⁿ⁺¹. -/
noncomputable def EBar : SimplicialObject TopCat.{u} :=
  (ClassifyingBar.universalBarFunctor TopCat.{u}).obj (GTopMon G)

/-- The map from the universal bar to the classifying bar.

Augment the regular G endpoint to the point in B(G,G,*), giving a simplicial map EBar G → BBar
G. -/
noncomputable def EBarToBBar : EBar G ⟶ BBar G :=
  (ClassifyingBar.universalBundleNatTrans TopCat.{u}).app (GTopMon G)


/-- An extra degeneracy of the augmented universal bar.

The regular-endpoint bar contraction gives extra degeneracy maps for EBar G augmented to the
point. The construction applies to any topological monoid with continuous multiplication. -/
noncomputable def EBarExtraDegeneracy :
    SimplicialObject.Augmented.ExtraDegeneracy (ClassifyingBar.universalBarAugmented (GTopMon G)) :=
  (BarRegularContraction.extraDegeneracySimplicial
    (ClassifyingBar.pointLeftModule (GTopMon G))).map (ClassifyingBar.pointEvaluation TopCat.{u})

/-- The degree-minus-one extra degeneracy of the universal bar.

The extra-degeneracy map from the augmentation object to degree zero is the evaluated regular-
bar contraction map s′. -/
@[simp]
theorem EBarExtraDegeneracy_s' :
    (EBarExtraDegeneracy G).s' =
      (BarRegularContraction.s'
        (ClassifyingBar.pointLeftModule (GTopMon G))).app ClassifyingBar.index :=
  rfl

/-- The higher extra degeneracies of the universal bar.

In degree n, the extra-degeneracy map is the evaluation at the bar index of the regular-bar
contraction map sₙ. -/
@[simp]
theorem EBarExtraDegeneracy_s (n : ℕ) :
    (EBarExtraDegeneracy G).s n =
      (BarRegularContraction.s
        (ClassifyingBar.pointLeftModule (GTopMon G)) n).app ClassifyingBar.index :=
  rfl

/-- A splitting of the universal-bar augmentation.

The extra degeneracy supplies a section of the simplicial augmentation EBar G →
const(topPoint), making that augmentation a split epimorphism. -/
noncomputable def EBarSplitEpi : SplitEpi (ClassifyingBar.universalBarAugmented (GTopMon G)).hom :=
  (EBarExtraDegeneracy G).splitEpi

/-- The contraction homotopy of the universal bar.

The extra degeneracy gives a simplicial homotopy from the augmentation followed by its section
to the identity map of EBar G. -/
noncomputable def EBarHomotopy :
    SimplicialObject.Homotopy
      ((ClassifyingBar.universalBarAugmented (GTopMon G)).hom ≫ (EBarExtraDegeneracy G).section_)
      (𝟙 (ClassifyingBar.universalBarAugmented (GTopMon G)).left) :=
  (EBarExtraDegeneracy G).homotopy

section Functoriality

variable {H : Type u} [TopologicalSpace H] [Monoid H] [ContinuousMul H]

/-- The topological map of a continuous monoid homomorphism.

For a continuous monoid homomorphism φ : G → H, this is its underlying continuous map in
TopCat. -/
noncomputable def GTopMap (phi : ContinuousMonoidHom G H) : GTop G ⟶ GTop H :=
  TopCat.ofHom phi.toContinuousMap

/-- Preservation of the internal monoid operations.

The topological map of φ : G → H preserves the unit and multiplication of their cartesian
internal monoid objects. -/
noncomputable instance GTopMap_isMonHom (phi : ContinuousMonoidHom G H) :
    IsMonHom (GTopMap G phi) where
  one_hom := by
    apply TopCat.hom_ext
    ext p
    change phi 1 = 1
    exact map_one phi
  mul_hom := by
    apply TopCat.hom_ext
    ext p
    change phi (p.1 * p.2) = phi p.1 * phi p.2
    exact map_mul phi _ _

/-- The internal monoid morphism of a continuous homomorphism.

For continuous φ : G → H, bundle its topological map and monoid-operation preservation as a
morphism GTopMon G → GTopMon H. -/
noncomputable def GTopMonMap (phi : ContinuousMonoidHom G H) :
    GTopMon G ⟶ GTopMon H :=
  Mon.ofHom (GTopMap G phi)

/-- The map underlying the internal monoid morphism.

The underlying TopCat morphism of GTopMonMap G φ is GTopMap G φ. -/
@[simp]
theorem GTopMonMap_hom (phi : ContinuousMonoidHom G H) :
    (GTopMonMap G phi).hom = GTopMap G phi :=
  rfl

/-- The internal monoid morphism of the identity homomorphism.

The continuous identity of G induces the identity of GTopMon G. -/
@[simp]
theorem GTopMonMap_id :
    GTopMonMap G (ContinuousMonoidHom.id G) = 𝟙 (GTopMon G) := by
  apply Mon.Hom.ext'
  apply TopCat.hom_ext
  ext x
  rfl

/-- Composition of internal topological monoid morphisms.

For continuous monoid homomorphisms φ : G → H and ψ : H → K, their induced internal monoid
morphisms compose to the morphism induced by ψ ∘ φ. -/
@[simp]
theorem GTopMonMap_comp
    {K : Type u} [TopologicalSpace K] [Monoid K] [ContinuousMul K]
    (phi : ContinuousMonoidHom G H) (psi : ContinuousMonoidHom H K) :
    GTopMonMap G phi ≫ GTopMonMap H psi =
      GTopMonMap G (psi.comp phi) := by
  apply Mon.Hom.ext'
  apply TopCat.hom_ext
  ext x
  rfl

/-- The tensor-monad morphism of a continuous monoid homomorphism.

A continuous monoid map φ : G → H gives a morphism of cartesian tensor monads G × − → H × −,
acting by φ on the monoid factor. -/
noncomputable def topTensorMonadHom (phi : ContinuousMonoidHom G H) :
    tensorMonad (GTop G) ⟶ tensorMonad (GTop H) :=
  tensorMonadHom (GTopMonMap G phi)

/-- Coordinates of the tensor-monad morphism.

At a topological space X, the tensor-monad morphism of φ sends (g,x) to (φ(g),x). -/
@[simp]
theorem topTensorMonadHom_app (phi : ContinuousMonoidHom G H)
    (X : TopCat.{u}) (p : G × X) :
    (topTensorMonadHom G phi).app X p = (phi p.1, p.2) :=
  rfl

/-- The tensor-monad morphism of the identity map.

The continuous identity monoid homomorphism induces the identity tensor-monad morphism. -/
@[simp]
theorem topTensorMonadHom_id :
    topTensorMonadHom G (ContinuousMonoidHom.id G) = 𝟙 _ := by
  unfold topTensorMonadHom
  rw [GTopMonMap_id, tensorMonadHom_id]

/-- Composition of topological tensor-monad morphisms.

The tensor-monad morphism of ψ ∘ φ is the composite of the tensor-monad morphisms of φ and ψ. -/
@[simp]
theorem topTensorMonadHom_comp
    {K : Type u} [TopologicalSpace K] [Monoid K] [ContinuousMul K]
    (phi : ContinuousMonoidHom G H) (psi : ContinuousMonoidHom H K) :
    topTensorMonadHom G (psi.comp phi) =
      topTensorMonadHom G phi ≫ topTensorMonadHom H psi := by
  unfold topTensorMonadHom
  rw [← GTopMonMap_comp, tensorMonadHom_comp]

/-- The classifying-bar map of a continuous monoid homomorphism.

For continuous φ : G → H, functoriality of B(*,−,*) gives a simplicial map BBar G → BBar H. -/
noncomputable def BBarMap (phi : ContinuousMonoidHom G H) : BBar G ⟶ BBar H :=
  (ClassifyingBar.classifyingBarFunctor TopCat.{u}).map (GTopMonMap G phi)


/-- The classifying-bar map of an identity homomorphism.

The continuous identity of G induces the identity of BBar G. -/
theorem BBarMap_id :
    BBarMap G (ContinuousMonoidHom.id G) = 𝟙 (BBar G) := by
  unfold BBarMap BBar
  rw [GTopMonMap_id, Functor.map_id]

/-- Composition of topological classifying-bar maps.

For continuous monoid maps φ and ψ, BBarMap φ followed by BBarMap ψ equals BBarMap of ψ ∘ φ. -/
theorem BBarMap_comp
    {K : Type u} [TopologicalSpace K] [Monoid K] [ContinuousMul K]
    (phi : ContinuousMonoidHom G H) (psi : ContinuousMonoidHom H K) :
    BBarMap G phi ≫ BBarMap H psi = BBarMap G (psi.comp phi) := by
  unfold BBarMap BBar
  rw [← Functor.map_comp, GTopMonMap_comp]


/-- The universal-bar map of a continuous monoid homomorphism.

For continuous φ : G → H, functoriality of B(−,−,*) gives a simplicial map EBar G → EBar H. -/
noncomputable def EBarMap (phi : ContinuousMonoidHom G H) : EBar G ⟶ EBar H :=
  (ClassifyingBar.universalBarFunctor TopCat.{u}).map (GTopMonMap G phi)


/-- The universal-bar map of an identity homomorphism.

The continuous identity of G induces the identity of EBar G. -/
theorem EBarMap_id :
    EBarMap G (ContinuousMonoidHom.id G) = 𝟙 (EBar G) := by
  unfold EBarMap EBar
  rw [GTopMonMap_id, Functor.map_id]

/-- Composition of topological universal-bar maps.

For continuous monoid maps φ and ψ, EBarMap φ followed by EBarMap ψ equals EBarMap of ψ ∘ φ. -/
theorem EBarMap_comp
    {K : Type u} [TopologicalSpace K] [Monoid K] [ContinuousMul K]
    (phi : ContinuousMonoidHom G H) (psi : ContinuousMonoidHom H K) :
    EBarMap G phi ≫ EBarMap H psi = EBarMap G (psi.comp phi) := by
  unfold EBarMap EBar
  rw [← Functor.map_comp, GTopMonMap_comp]


/-- The induced map of augmented universal bars.

A continuous monoid homomorphism induces the universal-bar simplicial map on the left and the
identity on the common augmentation point. -/
noncomputable def EBarAugmentedMap (phi : ContinuousMonoidHom G H) :
    ClassifyingBar.universalBarAugmented (GTopMon G) ⟶ ClassifyingBar.universalBarAugmented (GTopMon H) where
  left := EBarMap G phi
  right := 𝟙 topPoint.{u}
  w := by
    change ClassifyingBar.universalBarMap (GTopMonMap G phi) ≫
        ClassifyingBar.universalBarAugmentationMap (GTopMon H) =
      ClassifyingBar.universalBarAugmentationMap (GTopMon G) ≫
        (SimplicialObject.const TopCat.{u}).map (𝟙 topPoint.{u})
    rw [ClassifyingBar.universalBarAugmentation_naturality,
      Functor.map_id, Category.comp_id]

/-- The simplicial component of an augmented bar map.

The left component of EBarAugmentedMap φ is EBarMap φ. -/
@[simp]
theorem EBarAugmentedMap_left (phi : ContinuousMonoidHom G H) :
    (EBarAugmentedMap G phi).left = EBarMap G phi :=
  rfl

/-- The augmentation component of an augmented bar map.

The right component of EBarAugmentedMap φ is the identity of topPoint. -/
@[simp]
theorem EBarAugmentedMap_right (phi : ContinuousMonoidHom G H) :
    (EBarAugmentedMap G phi).right = 𝟙 topPoint.{u} :=
  rfl

/-- Naturality of the universal-bar augmentation.

The universal-bar map induced by φ commutes with the augmentations to the point, whose induced
map is the identity. -/
theorem EBarAugmentation_naturality (phi : ContinuousMonoidHom G H) :
    EBarMap G phi ≫ (ClassifyingBar.universalBarAugmented (GTopMon H)).hom =
      (ClassifyingBar.universalBarAugmented (GTopMon G)).hom ≫
        (SimplicialObject.const TopCat.{u}).map (𝟙 topPoint.{u}) :=
  (EBarAugmentedMap G phi).w

end Functoriality


/-- The homeomorphism appending one tuple coordinate.

For a topological space G, the product Gⁿ × G is homeomorphic to Gⁿ⁺¹ by appending the final
coordinate. -/
noncomputable def topFinSnocHomeomorph (n : ℕ) :
    ((Fin n → G) × G) ≃ₜ (Fin (n + 1) → G) :=
  ((Homeomorph.refl (Fin n → G)).prodCongr
      (Homeomorph.piUnique (fun _ : Fin 1 ↦ G)).symm).trans
    (Fin.appendHomeomorph (X := G) n 1)

/-- The homeomorphism prepending one tuple coordinate.

For a topological space G, the product G × Gⁿ is homeomorphic to Gⁿ⁺¹ by inserting the first
coordinate. -/
noncomputable def topFinConsHomeomorph (n : ℕ) :
    (G × (Fin n → G)) ≃ₜ (Fin (n + 1) → G) where
  toEquiv := Fin.consEquiv (fun _ : Fin (n + 1) ↦ G)
  continuous_toFun := continuous_pi fun i => Fin.cases continuous_fst
    (fun j => (continuous_apply j).comp continuous_snd) i
  continuous_invFun := (continuous_apply (0 : Fin (n + 1))).prodMk
    (continuous_pi fun i : Fin n => continuous_apply i.succ)

/-- Topological tuple coordinates for tensor-monad powers.

For T = G × −, the carrier of Tⁿ(X) is homeomorphic to Gⁿ × X. The equivalence orders monoid
factors from outermost to innermost and retains the X-coordinate. -/
noncomputable def topMonadPowTupleHomeomorph (X : TopCat.{u}) :
    (n : ℕ) →
      ((monadPow (tensorMonad (GTop G)) n).obj X : Type _) ≃ₜ
        (Fin n → G) × X
  | 0 =>
      { toEquiv :=
          { toFun := fun x => (fun i => Fin.elim0 i, x)
            invFun := fun p => p.2
            left_inv := fun _ => rfl
            right_inv := fun p => by
              rcases p with ⟨f, x⟩
              apply Prod.ext
              · funext i
                exact Fin.elim0 i
              · rfl }
        continuous_toFun := continuous_const.prodMk continuous_id
        continuous_invFun := continuous_snd }
  | n + 1 =>
      (topMonadPowTupleHomeomorph ((tensorMonad (GTop G)).obj X) n).trans
        ((Homeomorph.prodAssoc (Fin n → G) G X).symm.trans
          ((topFinSnocHomeomorph (G := G) n).prodCongr (Homeomorph.refl X)))

/-- The classifying-bar degree homeomorphism.

The degree-n space BBar G is homeomorphic to the finite product Gⁿ, by removing its point
factors and reading the tensor-monad power coordinates. -/
noncomputable def BBarDegreeHomeomorph (n : ℕ) :
    ((BBar G).obj (Opposite.op (SimplexCategory.mk n)) : Type _) ≃ₜ
      (Fin n → G) :=
  (TopCat.homeoOfIso
      (λ_ ((monadPow (tensorMonad (GTop G)) n).obj topPoint.{u}))).trans
    ((topMonadPowTupleHomeomorph (G := G) topPoint.{u} n).trans
      (TopCat.homeoOfIso (ρ_ (TopCat.of (Fin n → G)))))

/-- The universal-bar degree homeomorphism.

The degree-n space EBar G is homeomorphic to Gⁿ⁺¹. The regular outer G-factor is coordinate 0,
followed by the n tensor-monad coordinates. -/
noncomputable def EBarDegreeHomeomorph (n : ℕ) :
    ((EBar G).obj (Opposite.op (SimplexCategory.mk n)) : Type _) ≃ₜ
      (Fin (n + 1) → G) :=
  ((Homeomorph.refl G).prodCongr
      (topMonadPowTupleHomeomorph (G := G) topPoint.{u} n)).trans
    ((Homeomorph.prodAssoc G (Fin n → G) topPoint.{u}).symm.trans
      (((topFinConsHomeomorph (G := G) n).prodCongr
          (Homeomorph.refl topPoint.{u})).trans
        (TopCat.homeoOfIso (ρ_ (TopCat.of (Fin (n + 1) → G))))))

omit [Monoid G] [ContinuousMul G] in
/-- Coordinates of the tuple-appending homeomorphism.

The homeomorphism Gⁿ × G → Gⁿ⁺¹ sends (t,g) to Fin.snoc t g. -/
@[simp]
theorem topFinSnocHomeomorph_apply (n : ℕ) (t : Fin n → G) (g : G) :
    topFinSnocHomeomorph (G := G) n (t, g) = Fin.snoc t g := by
  change Fin.append t (fun _ => g) = Fin.snoc t g
  rw [Fin.append_right_eq_snoc]

omit [Monoid G] [ContinuousMul G] in
/-- Coordinates of the tuple-prepending homeomorphism.

The homeomorphism G × Gⁿ → Gⁿ⁺¹ sends (g,t) to Fin.cons g t. -/
@[simp]
theorem topFinConsHomeomorph_apply (n : ℕ) (g : G) (t : Fin n → G) :
    topFinConsHomeomorph (G := G) n (g, t) = Fin.cons g t :=
  rfl

/-- Coordinates at tensor-monad power zero.

The degree-zero tensor-monad power sends x ∈ X to the pair consisting of the empty G-tuple and
x. -/
@[simp]
theorem topMonadPowTupleHomeomorph_zero_apply (X : TopCat.{u}) (x : X) :
    topMonadPowTupleHomeomorph (G := G) X 0 x = (fun i => Fin.elim0 i, x) :=
  rfl

/-- The successor formula for topological power coordinates.

Read Tⁿ⁺¹(X) first through the level-n homeomorphism at TX. If the result is (t,(g,x)), its
level-(n+1) coordinates are (Fin.snoc t g,x). -/
theorem topMonadPowTupleHomeomorph_succ_apply (X : TopCat.{u}) (n : ℕ)
    (x : ((monadPow (tensorMonad (GTop G)) (n + 1)).obj X : Type _)) :
    let p := topMonadPowTupleHomeomorph (G := G)
      ((tensorMonad (GTop G)).obj X) n x
    topMonadPowTupleHomeomorph (G := G) X (n + 1) x =
      (Fin.snoc p.1 p.2.1, p.2.2) :=
  Prod.ext (topFinSnocHomeomorph_apply G n _ _) rfl

omit [ContinuousMul G] in
/-- Values of the topological monoid unit map.

Every point of the cartesian unit is sent to 1 ∈ G. -/
@[simp]
theorem GTopOne_apply (p : (𝟙_ (TopCat.{u}) : Type _)) :
    GTopOne G p = 1 :=
  rfl

/-- Values of the topological monoid multiplication map.

The multiplication map sends (g,h) to gh. -/
@[simp]
theorem GTopMul_apply (p : G × G) :
    GTopMul G p = p.1 * p.2 :=
  rfl

/-- Naturality of topological power coordinates in the base space.

For a continuous map f : X → Y, the map Tⁿ(f) preserves the G-tuple and applies f to the final
base coordinate. -/
theorem topMonadPowTupleHomeomorph_map
    {X Y : TopCat.{u}} (f : X ⟶ Y) :
    ∀ (n : ℕ) (x : ((monadPow (tensorMonad (GTop G)) n).obj X : Type _)),
      topMonadPowTupleHomeomorph (G := G) Y n
          (((monadPow (tensorMonad (GTop G)) n).map f) x) =
        ((topMonadPowTupleHomeomorph (G := G) X n x).1,
          f (topMonadPowTupleHomeomorph (G := G) X n x).2) := by
  intro n
  induction n generalizing X Y with
  | zero =>
      intro x
      rfl
  | succ n ih =>
      intro x
      change topMonadPowTupleHomeomorph (G := G) Y (n + 1)
          (((monadPow (tensorMonad (GTop G)) n).map
            ((tensorMonad (GTop G)).map f)) x) = _
      rw [topMonadPowTupleHomeomorph_succ_apply,
        topMonadPowTupleHomeomorph_succ_apply]
      rw [ih ((tensorMonad (GTop G)).map f) x]
      rfl

/-- Coordinates of a classifying-bar element.

Read the inner tensor-monad power factor of a degree-n classifying-bar element and take its
G-tuple, discarding the point coordinate. -/
@[simp]
theorem BBarDegreeHomeomorph_apply (n : ℕ)
    (x : ((BBar G).obj (Opposite.op (SimplexCategory.mk n)) : Type _)) :
    BBarDegreeHomeomorph G n x =
      (topMonadPowTupleHomeomorph (G := G) topPoint.{u} n x.2).1 :=
  rfl

/-- Coordinates of a universal-bar element.

For a degree-n universal-bar element (g,y), prepend the regular coordinate g to the G-tuple
read from y. -/
@[simp]
theorem EBarDegreeHomeomorph_apply (n : ℕ)
    (x : ((EBar G).obj (Opposite.op (SimplexCategory.mk n)) : Type _)) :
    EBarDegreeHomeomorph G n x =
      Fin.cons x.1
        (topMonadPowTupleHomeomorph (G := G) topPoint.{u} n x.2).1 :=
  rfl

/-- Removal of a finite tuple coordinate.

For i : Fin (n+1), remove entry i from a tuple of length n+1 to obtain a tuple of length n. -/
abbrev topTupleRemove {n : ℕ} (i : Fin (n + 1)) (t : Fin (n + 1) → G) :
    Fin n → G :=
  Fin.removeNth i t

/-- Contraction of adjacent topological monoid coordinates.

For i : Fin n, replace entries i and i+1 of a tuple of length n+1 by their ordered product,
producing a tuple of length n. -/
abbrev topTupleContract {n : ℕ} (i : Fin n) (t : Fin (n + 1) → G) :
    Fin n → G :=
  Fin.contractNth i.castSucc (fun x y => x * y) t

/-- Insertion of a monoid unit into a finite tuple.

For i : Fin (n+1), insert 1 at position i of a tuple of length n. -/
abbrev topTupleInsert {n : ℕ} (i : Fin (n + 1)) (t : Fin n → G) :
    Fin (n + 1) → G :=
  Fin.insertNth i 1 t

/-- Coordinates of the topological tensor-monad unit.

The unit at X sends x to (1,x) in G × X. -/
@[simp]
theorem topTensorMonad_eta_apply (X : TopCat.{u}) (x : X) :
    (tensorMonad (GTop G)).η.app X x = (1, x) :=
  rfl

/-- Coordinates of the topological tensor-monad multiplication.

The multiplication at X sends (g,(h,x)) to (gh,x). -/
@[simp]
theorem topTensorMonad_mu_apply (X : TopCat.{u})
    (p : G × G × X) :
    (tensorMonad (GTop G)).μ.app X p = (p.1 * p.2.1, p.2.2) :=
  rfl

omit [TopologicalSpace G] [ContinuousMul G] in
/-- Adjacent contraction before an appended coordinate.

Contracting at the inherited index i in Fin.snoc t g equals appending g after contracting t at
i. -/
theorem topTupleContract_snoc (n : ℕ) (t : Fin (n + 1) → G) (g : G)
    (i : Fin n) :
    topTupleContract G i.castSucc (Fin.snoc t g) =
      Fin.snoc (topTupleContract G i t) g := by
  funext j
  cases j using Fin.lastCases with
  | last => simp [Fin.contractNth, i.isLt.not_gt, i.isLt.ne']
  | cast j => simp [Fin.contractNth, ← Fin.castSucc_succ]

omit [TopologicalSpace G] [ContinuousMul G] in
/-- Adjacent contraction after a prepended coordinate.

Contracting Fin.cons g t at index i+1 equals prepending g to the contraction of t at i. -/
theorem topTupleContract_cons (n : ℕ) (t : Fin (n + 1) → G) (g : G)
    (i : Fin n) :
    topTupleContract G i.succ (Fin.cons (α := fun _ => G) g t) =
      Fin.cons (α := fun _ => G) g (topTupleContract G i t) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [Fin.contractNth, Fin.val_succ, Fin.val_castSucc, Nat.add_lt_add_iff_right,
      Nat.add_right_cancel_iff, Fin.cons_succ, ← Fin.succ_castSucc]

private theorem finMk_sub_one_sub_eq_rev {n : ℕ} (j : Fin n) :
    (⟨n - 1 - j.val, by have := j.isLt; omega⟩ : Fin n) = j.rev :=
  Fin.ext (Nat.sub_right_comm n 1 j)

/-- Power coordinates of monad multiplication at a position.

For j : Fin n, multiplying at monad position j contracts tuple entries at index n−1−j and
retains the base coordinate. The reversed index reflects the monad-position convention. -/
theorem topMonadPowTupleHomeomorph_muAtPos (n : ℕ) (X : TopCat.{u})
    (j : Fin n)
    (x : ((monadPow (tensorMonad (GTop G)) (n + 1)).obj X : Type _)) :
    topMonadPowTupleHomeomorph (G := G) X n
        ((tensorMonad (GTop G)).muAtPos n j X x) =
      (topTupleContract G ⟨n - 1 - j.val, by have := j.isLt; omega⟩
          (topMonadPowTupleHomeomorph (G := G) X (n + 1) x).1,
        (topMonadPowTupleHomeomorph (G := G) X (n + 1) x).2) := by
  rw [finMk_sub_one_sub_eq_rev]
  induction n generalizing X with
  | zero => exact j.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      have h (t : Fin n → G) (a b : G) : topTupleContract G (Fin.last n)
          (Fin.snoc (Fin.snoc (α := fun _ => G) t a) b) = Fin.snoc t (a * b) := by
        funext p
        cases p using Fin.lastCases <;> simp [Fin.contractNth]
      change topMonadPowTupleHomeomorph (G := G) X (n + 1)
        ((monadPow (tensorMonad (GTop G)) n).map ((tensorMonad (GTop G)).μ.app X) x) = _
      rw [topMonadPowTupleHomeomorph_succ_apply, topMonadPowTupleHomeomorph_map,
        topMonadPowTupleHomeomorph_succ_apply G X (n + 1),
        topMonadPowTupleHomeomorph_succ_apply G _ n, Fin.rev_zero, h]
      rfl
    | succ j =>
      change topMonadPowTupleHomeomorph (G := G) X (n + 1)
        ((tensorMonad (GTop G)).muAtPos n j ((tensorMonad (GTop G)).obj X) x) = _
      rw [topMonadPowTupleHomeomorph_succ_apply, ih, Fin.rev_succ,
        topMonadPowTupleHomeomorph_succ_apply G X (n + 1), topTupleContract_snoc]

/-- Power coordinates of bar multiplication at a position.

The bar multiplication at index j contracts tuple entries j and j+1 in their displayed order
and retains the base coordinate. -/
theorem topMonadPowTupleHomeomorph_barMuAtPos (n : ℕ) (X : TopCat.{u})
    (j : Fin n)
    (x : ((monadPow (tensorMonad (GTop G)) (n + 1)).obj X : Type _)) :
    topMonadPowTupleHomeomorph (G := G) X n
        (barMuAtPos (tensorMonad (GTop G)) n j X x) =
      (topTupleContract G j
          (topMonadPowTupleHomeomorph (G := G) X (n + 1) x).1,
        (topMonadPowTupleHomeomorph (G := G) X (n + 1) x).2) := by
  rw [barMuAtPos_rev, topMonadPowTupleHomeomorph_muAtPos, finMk_sub_one_sub_eq_rev, Fin.rev_rev]

omit [TopologicalSpace G] [ContinuousMul G] in
/-- Unit insertion before an appended coordinate.

Inserting 1 into Fin.snoc t g at the inherited index i equals appending g after inserting 1
into t at i. -/
theorem topTupleInsert_snoc (n : ℕ) (t : Fin n → G) (g : G)
    (i : Fin (n + 1)) :
    topTupleInsert G i.castSucc (Fin.snoc t g) =
      Fin.snoc (topTupleInsert G i t) g := by
  funext j
  cases j using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last, Fin.insertNth_apply_above (Fin.castSucc_lt_last i), eq_rec_constant]
    exact Fin.snoc_last (α := fun _ => G) g t
  | cast j =>
    simp only [Fin.snoc_castSucc, Fin.insertNth, Fin.succAboveCases, eq_rec_constant,
      Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff]
    split_ifs
    · rfl
    · exact Fin.snoc_castSucc (α := fun _ => G) g t (j.castPred _)
    · exact Fin.snoc_castSucc (α := fun _ => G) g t (j.pred _)

private theorem finMk_sub_eq_rev {n : ℕ} (j : Fin (n + 1)) :
    (⟨n - j.val, by have := j.isLt; omega⟩ : Fin (n + 1)) = j.rev :=
  Fin.ext (Nat.add_sub_add_right n 1 j).symm

/-- Power coordinates of monad unit insertion at a position.

For j : Fin (n+1), insertion at monad position j inserts 1 into the tuple at index n−j and
retains the base coordinate. -/
theorem topMonadPowTupleHomeomorph_etaAtPos (n : ℕ) (X : TopCat.{u})
    (j : Fin (n + 1))
    (x : ((monadPow (tensorMonad (GTop G)) n).obj X : Type _)) :
    topMonadPowTupleHomeomorph (G := G) X (n + 1)
        ((tensorMonad (GTop G)).etaAtPos n j X x) =
      (topTupleInsert G ⟨n - j.val, by have := j.isLt; omega⟩
          (topMonadPowTupleHomeomorph (G := G) X n x).1,
        (topMonadPowTupleHomeomorph (G := G) X n x).2) := by
  rw [finMk_sub_eq_rev]
  induction n generalizing X with
  | zero =>
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact Prod.ext (funext (Fin.forall_fin_one.2 rfl)) rfl
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      change topMonadPowTupleHomeomorph (G := G) X (n + 2)
        ((monadPow (tensorMonad (GTop G)) (n + 1)).map ((tensorMonad (GTop G)).η.app X) x) = _
      rw [topMonadPowTupleHomeomorph_succ_apply, topMonadPowTupleHomeomorph_map, Fin.rev_zero]
      exact Prod.ext (Fin.insertNth_last' (1 : G) _).symm rfl
    | succ j =>
      change topMonadPowTupleHomeomorph (G := G) X (n + 2)
        ((tensorMonad (GTop G)).etaAtPos n j ((tensorMonad (GTop G)).obj X) x) = _
      rw [topMonadPowTupleHomeomorph_succ_apply, ih, Fin.rev_succ,
        topMonadPowTupleHomeomorph_succ_apply G X n, topTupleInsert_snoc]

/-- Power coordinates of bar unit insertion at a position.

The bar unit insertion at index j inserts 1 at tuple position j and retains the base
coordinate. -/
theorem topMonadPowTupleHomeomorph_barEtaAtPos (n : ℕ) (X : TopCat.{u})
    (j : Fin (n + 1))
    (x : ((monadPow (tensorMonad (GTop G)) n).obj X : Type _)) :
    topMonadPowTupleHomeomorph (G := G) X (n + 1)
        (barEtaAtPos (tensorMonad (GTop G)) n j X x) =
      (topTupleInsert G j
          (topMonadPowTupleHomeomorph (G := G) X n x).1,
        (topMonadPowTupleHomeomorph (G := G) X n x).2) := by
  rw [barEtaAtPos_rev, topMonadPowTupleHomeomorph_etaAtPos, finMk_sub_eq_rev, Fin.rev_rev]


omit [TopologicalSpace G] [Monoid G] [ContinuousMul G] in
private theorem topFinInit_cons {n : ℕ} (g : G) (t : Fin (n + 1) → G) :
    Fin.init (Fin.cons (α := fun _ => G) g t) =
      Fin.cons (α := fun _ => G) g (Fin.init t) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- The tuple remaining after a map on the innermost pair.

For a continuous map f : TX → Y, the tuple component of Tⁿ(f) on Tⁿ⁺¹(X) is the initial n
entries of the source tuple. -/
theorem topMonadPowTupleHomeomorph_map_last_fst
    (n : ℕ) {X Y : TopCat.{u}} (f : (tensorMonad (GTop G)).obj X ⟶ Y)
    (x : ((monadPow (tensorMonad (GTop G)) (n + 1)).obj X : Type _)) :
    (topMonadPowTupleHomeomorph (G := G) Y n
      (((monadPow (tensorMonad (GTop G)) n).map f) x)).1 =
      Fin.init (topMonadPowTupleHomeomorph (G := G) X (n + 1) x).1 := by
  rw [topMonadPowTupleHomeomorph_map, topMonadPowTupleHomeomorph_succ_apply, Fin.init_snoc]

omit [TopologicalSpace G] [Monoid G] [ContinuousMul G] in
private theorem topFinTail_snoc {n : ℕ} (t : Fin (n + 1) → G) (g : G) :
    Fin.tail (Fin.snoc (α := fun _ => G) t g) =
      Fin.snoc (α := fun _ => G) (Fin.tail t) g := by
  funext j
  cases j using Fin.lastCases <;> simp [Fin.tail, ← Fin.castSucc_succ]

private theorem topMonadPowTupleHomeomorph_rightActionPow {A : TopCat.{u}}
    (act : A ⊗ GTop G ⟶ A) (h_one h_assoc) (n : ℕ) (X : TopCat.{u})
    (x : ((tensorLeft A).obj ((monadPow (tensorMonad (GTop G)) (n + 1)).obj X) : Type _)) :
    let y := rightActionPow (tensorMonad (GTop G))
      (rightModuleOfRightAction A (GTop G) act h_one h_assoc) n X x
    let t := topMonadPowTupleHomeomorph (G := G) X (n + 1) x.2
    (y.1, topMonadPowTupleHomeomorph (G := G) X n y.2) =
      (act (x.1, t.1 0), Fin.tail t.1, t.2) := by
  induction n generalizing X with
  | zero => exact Prod.ext rfl (Prod.ext (funext fun i => i.elim0) rfl)
  | succ n ih =>
    dsimp only
    rw [rightActionPow_succ, topMonadPowTupleHomeomorph_succ_apply G X (n + 1),
      topMonadPowTupleHomeomorph_succ_apply G X n, topFinTail_snoc]
    exact congrArg (fun p => (p.1, Fin.snoc (α := fun _ => G) p.2.1 p.2.2.1, p.2.2.2)) (ih _ x)

/-- The classifying-bar degree isomorphism in topological spaces.

The degree-n object of BBar G is isomorphic in TopCat to the finite product space Gⁿ via its
degree homeomorphism. -/
noncomputable def BBarDegreeIso (n : ℕ) :
    (BBar G).obj (Opposite.op (SimplexCategory.mk n)) ≅
      TopCat.of (Fin n → G) :=
  TopCat.isoOfHomeo (BBarDegreeHomeomorph G n)

/-- The universal-bar degree isomorphism in topological spaces.

The degree-n object of EBar G is isomorphic in TopCat to the finite product space Gⁿ⁺¹ via its
degree homeomorphism. -/
noncomputable def EBarDegreeIso (n : ℕ) :
    (EBar G).obj (Opposite.op (SimplexCategory.mk n)) ≅
      TopCat.of (Fin (n + 1) → G) :=
  TopCat.isoOfHomeo (EBarDegreeHomeomorph G n)

/-- The initial classifying-bar face in tuple coordinates.

For t of length n+1, the zeroth face has tuple Fin.tail t, removing the first entry. -/
theorem BBarDegreeHomeomorph_d0 (n : ℕ)
    (x : ((BBar G).obj (Opposite.op (SimplexCategory.mk (n + 1))) : Type _)) :
    BBarDegreeHomeomorph G n
        ((BBar G).map (SimplexCategory.δ (0 : Fin (n + 2))).op x) =
      Fin.tail (BBarDegreeHomeomorph G (n + 1) x) := by
  let := ClassifyingBar.pointModObj (GTopMon G)
  rw [show (BBar G).map (SimplexCategory.δ (0 : Fin (n + 2))).op = _ from
    classifyingBar_d0 (GTop G) topPoint.{u} _ _ _ n ClassifyingBar.index,
    barFaceApp_of_val_zero (hi := rfl)]
  exact congrArg (fun p => p.2.1)
    (topMonadPowTupleHomeomorph_rightActionPow G _ _ _ n topPoint.{u} x)

/-- The terminal classifying-bar face in tuple coordinates.

For t of length n+1, the last face has tuple Fin.init t, removing the last entry. -/
theorem BBarDegreeHomeomorph_dLast (n : ℕ)
    (x : ((BBar G).obj (Opposite.op (SimplexCategory.mk (n + 1))) : Type _)) :
    BBarDegreeHomeomorph G n
        ((BBar G).map (SimplexCategory.δ (Fin.last (n + 1))).op x) =
      Fin.init (BBarDegreeHomeomorph G (n + 1) x) := by
  let := ClassifyingBar.pointModObj (GTopMon G)
  rw [show (BBar G).map (SimplexCategory.δ (Fin.last (n + 1))).op = _ from
    classifyingBar_dLast (GTop G) topPoint.{u} _ _ _ n ClassifyingBar.index,
    barFaceApp_of_val_last (hi := rfl)]
  exact topMonadPowTupleHomeomorph_map_last_fst G n _ x.2

/-- An interior classifying-bar face in tuple coordinates.

The face at k+1 contracts entries k and k+1 by their product gₖgₖ₊₁, with the remaining
entries in their original order. -/
theorem BBarDegreeHomeomorph_dInterior (n : ℕ) (k : Fin n)
    (x : ((BBar G).obj (Opposite.op (SimplexCategory.mk (n + 1))) : Type _)) :
    BBarDegreeHomeomorph G n
        ((BBar G).map
          (SimplexCategory.δ (k.succ.castSucc : Fin (n + 2))).op x) =
      topTupleContract G k (BBarDegreeHomeomorph G (n + 1) x) := by
  let := ClassifyingBar.pointModObj (GTopMon G)
  rw [show (BBar G).map (SimplexCategory.δ (k.succ.castSucc : Fin (n + 2))).op = _ from
    classifyingBar_dInterior (GTop G) topPoint.{u} _ _ _ n k ClassifyingBar.index]
  exact congrArg (fun p => p.1) (topMonadPowTupleHomeomorph_barMuAtPos G n topPoint.{u} k x.2)

/-- A classifying-bar degeneracy in tuple coordinates.

The degeneracy at i inserts the monoid identity at tuple position i. -/
theorem BBarDegreeHomeomorph_s (n : ℕ) (i : Fin (n + 1))
    (x : ((BBar G).obj (Opposite.op (SimplexCategory.mk n)) : Type _)) :
    BBarDegreeHomeomorph G (n + 1)
        ((BBar G).map (SimplexCategory.σ i).op x) =
      topTupleInsert G i (BBarDegreeHomeomorph G n x) := by
  let := ClassifyingBar.pointModObj (GTopMon G)
  rw [show (BBar G).map (SimplexCategory.σ i).op = _ from
    classifyingBar_s (GTop G) topPoint.{u} _ _ _ n i ClassifyingBar.index]
  exact congrArg (fun p => p.1) (topMonadPowTupleHomeomorph_barEtaAtPos G n topPoint.{u} i x.2)

/-- The initial universal-bar face in tuple coordinates.

For the universal-bar tuple of length n+2, the zeroth face multiplies entries 0 and 1 in that
order. -/
theorem EBarDegreeHomeomorph_d0 (n : ℕ)
    (x : ((EBar G).obj (Opposite.op (SimplexCategory.mk (n + 1))) : Type _)) :
    EBarDegreeHomeomorph G n
        ((EBar G).map (SimplexCategory.δ (0 : Fin (n + 2))).op x) =
      topTupleContract G 0 (EBarDegreeHomeomorph G (n + 1) x) := by
  let := ClassifyingBar.pointModObj (GTopMon G)
  rw [show (EBar G).map (SimplexCategory.δ (0 : Fin (n + 2))).op = _ from
    universalBar_d0 (GTop G) topPoint.{u} n ClassifyingBar.index,
    barFaceApp_of_val_zero (hi := rfl)]
  refine (congrArg (fun p => Fin.cons (α := fun _ => G) p.1 p.2.1)
    (topMonadPowTupleHomeomorph_rightActionPow G _ _ _ n topPoint.{u} x)).trans ?_
  exact funext (Fin.cases rfl fun _ => rfl)

/-- An interior universal-bar face in tuple coordinates.

The face at k+1 contracts universal-bar tuple entries k+1 and k+2, retaining the regular
leading coordinate. -/
theorem EBarDegreeHomeomorph_dInterior (n : ℕ) (k : Fin n)
    (x : ((EBar G).obj (Opposite.op (SimplexCategory.mk (n + 1))) : Type _)) :
    EBarDegreeHomeomorph G n
        ((EBar G).map
          (SimplexCategory.δ (k.succ.castSucc : Fin (n + 2))).op x) =
      topTupleContract G k.succ (EBarDegreeHomeomorph G (n + 1) x) := by
  let := ClassifyingBar.pointModObj (GTopMon G)
  rw [show (EBar G).map (SimplexCategory.δ (k.succ.castSucc : Fin (n + 2))).op = _ from
    universalBar_dInterior (GTop G) topPoint.{u} n k ClassifyingBar.index]
  exact (congrArg (fun p => Fin.cons (α := fun _ => G) x.1 p.1)
    (topMonadPowTupleHomeomorph_barMuAtPos G n topPoint.{u} k x.2)).trans
      (topTupleContract_cons G n _ x.1 k).symm

/-- The terminal universal-bar face in tuple coordinates.

The last face removes the final coordinate from the universal-bar tuple by Fin.init. -/
theorem EBarDegreeHomeomorph_dLast (n : ℕ)
    (x : ((EBar G).obj (Opposite.op (SimplexCategory.mk (n + 1))) : Type _)) :
    EBarDegreeHomeomorph G n
        ((EBar G).map (SimplexCategory.δ (Fin.last (n + 1))).op x) =
      Fin.init (EBarDegreeHomeomorph G (n + 1) x) := by
  let := ClassifyingBar.pointModObj (GTopMon G)
  rw [show (EBar G).map (SimplexCategory.δ (Fin.last (n + 1))).op = _ from
    universalBar_dLast (GTop G) topPoint.{u} n ClassifyingBar.index,
    barFaceApp_of_val_last (hi := rfl)]
  exact (congrArg (Fin.cons (α := fun _ => G) x.1)
    (topMonadPowTupleHomeomorph_map_last_fst G n _ x.2)).trans (topFinInit_cons G x.1 _).symm

/-- A universal-bar degeneracy in tuple coordinates.

The degeneracy at i inserts the monoid identity at position i+1 of the universal-bar tuple,
after its regular leading coordinate. -/
theorem EBarDegreeHomeomorph_s (n : ℕ) (i : Fin (n + 1))
    (x : ((EBar G).obj (Opposite.op (SimplexCategory.mk n)) : Type _)) :
    EBarDegreeHomeomorph G (n + 1)
        ((EBar G).map (SimplexCategory.σ i).op x) =
      topTupleInsert G i.succ (EBarDegreeHomeomorph G n x) := by
  let := ClassifyingBar.pointModObj (GTopMon G)
  rw [show (EBar G).map (SimplexCategory.σ i).op = _ from
    universalBar_s (GTop G) topPoint.{u} n i ClassifyingBar.index]
  exact (congrArg (fun p => Fin.cons (α := fun _ => G) x.1 p.1)
    (topMonadPowTupleHomeomorph_barEtaAtPos G n topPoint.{u} i x.2)).trans
      (Fin.insertNth_succ_cons i 1 x.1 _).symm

/-- The tuple formula for every universal-bar face.

For a tuple of length n+2, d₀ contracts entries 0 and 1, every interior dᵢ contracts entries i
and i+1, and dₙ₊₁ removes the final entry. This is the complete case formula for i : Fin
(n+2). -/
theorem EBarDegreeHomeomorph_face (n : ℕ) (i : Fin (n + 2))
    (x : ((EBar G).obj (Opposite.op (SimplexCategory.mk (n + 1))) : Type _)) :
    EBarDegreeHomeomorph G n
        ((EBar G).map (SimplexCategory.δ i).op x) =
      Fin.cases
        (topTupleContract G 0 (EBarDegreeHomeomorph G (n + 1) x))
        (fun j => Fin.lastCases
          (topTupleRemove G (Fin.last (n + 1))
            (EBarDegreeHomeomorph G (n + 1) x))
          (fun k => topTupleContract G k.succ
            (EBarDegreeHomeomorph G (n + 1) x)) j) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cases_zero]
    exact EBarDegreeHomeomorph_d0 G n x
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.cases_succ, Fin.lastCases_last]
      have hLast : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [hLast]
      simpa only [topTupleRemove, Fin.removeNth_last] using EBarDegreeHomeomorph_dLast G n x
    · simp only [Fin.cases_succ, Fin.lastCases_castSucc]
      rw [Fin.succ_castSucc]
      exact EBarDegreeHomeomorph_dInterior G n k x

end Monad
end CategoryTheory

end
