/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryCoefficientTransport
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGModuleDetection

/-!
# The cohomology comparison on a DG roof

A criterion for a leg of a roof of DG functors to be a quasi-isomorphism, and descent of module
morphisms along the change of coefficient universe.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryRoofComparison

open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ProperOrdinaryModuleRealization
open MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open CochainComplex.HomComplex
open scoped Simplicial

universe u v w
attribute [local instance] HasDerivedCategory.standard

section General

variable {k : Type u} [CommRing k] {S : Type v} {E : Type w} {W : DGCat k}
    [DGCategory k S] [DGCategory k E]
    (M : EnrichedFunctor (Cochains k) S (RightModule k W))
    (G : EnrichedFunctor (Cochains k) S E)
    (Y : EnrichedFunctor (Cochains k) E (RightModule k W))
    (c : DGNatTrans M (G.comp (Cochains k) Y))

/-! ## The cohomology comparison on a DG roof -/

/- The cohomology class of the component `c.dgApp x`. -/
def comparisonClass (x : S) : DGExt k 0 (M.obj x) (Y.obj (G.obj x)) :=
  DGExt.mk (c.dgApp x) ((mem_dgCycles k).1 (c.dgApp_mem_dgCycles x))

private theorem comparison_bijective (x y : S) (hM : QuasiIso (M.map x y))
    (hx : IsCofibrantModule (M.obj x))
    (hy : ∀ r, QuasiIso (moduleComponent
      ((DGFunctor.homEquivDGCycles k _ _).symm ⟨c.dgApp y, c.dgApp_mem_dgCycles y⟩) r))
    (n : ℤ) : Function.Bijective (fun a : DGExt k n x y =>
      (comparisonClass M G Y c x).comp (DGExt.map Y (DGExt.map G a)) (zero_add n)) := by
  suffices he : (fun a : DGExt k n x y =>
      (comparisonClass M G Y c x).comp (DGExt.map Y (DGExt.map G a)) (zero_add n)) =
      (fun a : DGExt k n x y => (DGExt.map M a).comp (comparisonClass M G Y c y) (add_zero n)) by
    rw [he]
    exact (bijective_comp_of_cofibrant hx (c.dgApp y) (c.dgApp_mem_dgCycles y) hy n).comp
      (bijective_map_of_quasiIso M x y hM n)
  funext a
  obtain ⟨b, hb, rfl⟩ := a.exists_rep
  simp only [comparisonClass, DGExt.map_mk, DGExt.mk_comp_mk]
  congr 1
  simpa only [EnrichedFunctor.comp_dgMap] using (c.dgComp_dgMap_dgApp b).symm

/- The map of `G` is a quasi-isomorphism iff composition with `comparisonClass` is injective. -/
theorem quasiIso_iff_detect (x y : S) (hM : QuasiIso (M.map x y))
    (hx : IsCofibrantModule (M.obj x))
    (hy : ∀ r, QuasiIso (moduleComponent
      ((DGFunctor.homEquivDGCycles k _ _).symm ⟨c.dgApp y, c.dgApp_mem_dgCycles y⟩) r)) :
    QuasiIso (G.map x y) ↔ ∀ n : ℤ, Function.Injective
      (fun z : DGExt k n (G.obj x) (G.obj y) =>
        (comparisonClass M G Y c x).comp (DGExt.map Y z) (zero_add n)) := by
  have h := comparison_bijective M G Y c x y hM hx hy
  let d (n : ℤ) := fun z : DGExt k n (G.obj x) (G.obj y) =>
    (comparisonClass M G Y c x).comp (DGExt.map Y z) (zero_add n)
  constructor
  · intro hG n
    exact ((Function.Bijective.of_comp_iff (d n) (bijective_map_of_quasiIso G x y hG n)).1 (h n)).1
  · intro hd
    apply quasiIso_map_of_bijective
    intro n
    refine ⟨fun _ _ e => (h n).1 (congrArg (d n) e), fun z => ?_⟩
    obtain ⟨a, ha⟩ := (h n).2 ((comparisonClass M G Y c x).comp (DGExt.map Y z) (zero_add n))
    exact ⟨a, hd n ha⟩

end General

section Lift

variable (k : Type u) [CommRing k]

/-! ## Descent along the change of coefficient universe -/

/- Every cochain between lifted complexes is the lift of a unique cochain. -/
theorem lift_bijective {X Y : Cochains k} {n : ℤ} :
    Function.Bijective (homogeneousLift k : Cochain X Y n → _) := by
  constructor
  · intro a b h
    refine Cochain.ext _ _ fun i j hij => ?_
    ext z
    exact congrArg (fun f : Cochain ((largeCochainLift k).obj X) ((largeCochainLift k).obj Y) n =>
      ((f.v i j hij).hom (ULift.up z)).down) h
  · intro b
    let f (i j : ℤ) (h : i + n = j) : X.X i ⟶ Y.X j := ModuleCat.ofHom
      { toFun := fun z => ((b.v i j h).hom (ULift.up z)).down
        map_add' := fun x y => congrArg ULift.down ((b.v i j h).hom.map_add (ULift.up x)
          (ULift.up y))
        map_smul' := fun a z => congrArg ULift.down ((b.v i j h).hom.map_smul (ULift.up a)
          (ULift.up z)) }
    refine ⟨Cochain.mk f, Cochain.ext _ _ fun i j hij => ?_⟩
    ext z
    rfl

private theorem exists_descent {X Y : Cochains k} {n : ℤ} {U V : Cochains (LargeScalar k)}
    (e : U = (largeCochainLift k).obj X) (e' : V = (largeCochainLift k).obj Y)
    (b : Cochain U V n) : ∃ a : Cochain X Y n, HEq b (homogeneousLift k a) := by
  subst U V
  obtain ⟨a, rfl⟩ := (lift_bijective k).2 b
  exact ⟨a, HEq.rfl⟩

private theorem descend_square {X Y Z T : Cochains k} {p n m : ℤ} (h : p + n = m) (h' : n + p = m)
    {a : DGHom k p X Y} {b : DGHom k n Y T} {c : DGHom k n X Z} {d : DGHom k p Z T}
    {U V W P : Cochains (LargeScalar k)}
    (e : U = (largeCochainLift k).obj X) (e' : V = (largeCochainLift k).obj Y)
    (e'' : W = (largeCochainLift k).obj Z) (e''' : P = (largeCochainLift k).obj T)
    {a' : DGHom (LargeScalar k) p U V} {b' : DGHom (LargeScalar k) n V P}
    {c' : DGHom (LargeScalar k) n U W} {d' : DGHom (LargeScalar k) p W P}
    (ha : HEq a' (homogeneousLift k a)) (hb : HEq b' (homogeneousLift k b))
    (hc : HEq c' (homogeneousLift k c)) (hd : HEq d' (homogeneousLift k d))
    (eq : dgComp (LargeScalar k) a' b' h = (p * n).negOnePow • dgComp (LargeScalar k) c' d' h') :
    dgComp k a b h = (p * n).negOnePow • dgComp k c d h' := by
  subst U V W P
  rw [eq_of_heq ha, eq_of_heq hb, eq_of_heq hc, eq_of_heq hd] at eq
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, mul_comm n p] at eq ⊢
  apply (lift_bijective k).1
  rcases Int.units_eq_one_or (p * n).negOnePow with hs | hs <;>
    simp only [hs, one_smul, Units.neg_smul, homogeneousLift, Cochain.map_neg,
      Cochain.map_comp] at eq ⊢ <;> exact eq

variable {k} {W : DGCat k} (UL : CochainLiftModel k)

/- A morphism between lifted modules descends to one between the original modules. -/
theorem descend_module_hom (M N : RightModule k W)
    (M' N' : RightModule (LargeScalar k) (liftedDGCategory UL W))
    (em : ∀ x : Wᵒᵖ, M'.toEnrichedFunctor.obj (op (ULift.up x.unop)) =
      (largeCochainLift k).obj (M.toEnrichedFunctor.obj x))
    (en : ∀ x : Wᵒᵖ, N'.toEnrichedFunctor.obj (op (ULift.up x.unop)) =
      (largeCochainLift k).obj (N.toEnrichedFunctor.obj x))
    (am : ∀ (x y : Wᵒᵖ) (p : ℤ) (f : DGHom k p x y), HEq
      (M'.toEnrichedFunctor.dgMap p (X := op (ULift.up x.unop)) (Y := op (ULift.up y.unop))
        (ULift.up f)) (homogeneousLift k (M.toEnrichedFunctor.dgMap p f)))
    (an : ∀ (x y : Wᵒᵖ) (p : ℤ) (f : DGHom k p x y), HEq
      (N'.toEnrichedFunctor.dgMap p (X := op (ULift.up x.unop)) (Y := op (ULift.up y.unop))
        (ULift.up f)) (homogeneousLift k (N.toEnrichedFunctor.dgMap p f)))
    {n : ℤ} (z : DGHom (LargeScalar k) n M' N') :
    ∃ a : DGHom k n M N, ∀ x : Wᵒᵖ, HEq
      (DGFunctor.dgApp (LargeScalar k) (C := (liftedDGCategory UL W)ᵒᵖ) n (op (ULift.up x.unop)) z)
      (homogeneousLift k (DGFunctor.dgApp k n x a)) := by
  choose b hb using fun x => exists_descent k (em x) (en x)
    (DGFunctor.dgApp (LargeScalar k) (C := (liftedDGCategory UL W)ᵒᵖ) n (op (ULift.up x.unop)) z)
  have h : DGFunctor.IsNatural (F := M) (G := N) (n := n) (R := k) b := by
    refine DGFunctor.isNatural_def.2 fun x y p m f h₁ h₂ => ?_
    exact descend_square k h₁ h₂ (em x) (em y) (en x) (en y) (am x y p f) (hb y) (hb x)
      (an x y p f) ((DGFunctor.isNatural_dgApp (LargeScalar k) z).dgComp_dgMap
        (X := op (ULift.up x.unop)) (Y := op (ULift.up y.unop)) (p := p) (m := m)
        (ULift.up f) h₁ h₂)
  refine ⟨(DGFunctor.dgHomEquiv k M N n).symm ⟨b, DGFunctor.mem_natTransSubmodule.mpr h⟩,
    fun x => ?_⟩
  rw [DGFunctor.dgApp_dgHomEquiv_symm_apply]
  exact hb x

end Lift

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryRoofComparison
