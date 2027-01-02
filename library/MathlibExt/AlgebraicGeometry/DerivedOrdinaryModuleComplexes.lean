/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
public import MathlibExt.AlgebraicGeometry.DerivedGlobalSectionBaseChange
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# Ordinary DG modules are complexes of modules

Let `A` be a commutative `k`-algebra, regarded as a constant simplicial algebra. Its normalized DG
algebra is concentrated in degree zero (`OrdinaryCoefficientSource`), so that a DG module over it is
the same thing as a cochain complex of `A`-modules. An `OrdinaryModuleSource` contains a functor
from DG modules to complexes. For each pair of DG modules, the comparison from the DG Hom complex
to the Hom complex of the associated complexes of `A`-modules is additive and bijective in each
degree and commutes with the differentials.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedGlobalSectionBaseChange

universe u

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}

/-- The underlying cochain complex of a DG module over the ordinary coefficient category. -/
abbrev moduleValue (M : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))) :
    Cochains k :=
  M.toEnrichedFunctor.obj (op PUnit.unit)

namespace OrdinaryModuleSource

variable {C : OrdinaryCoefficientSource N A} (V : OrdinaryModuleSource C)
  {M M' M'' : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))}

/-- The comparison of the underlying complex of a DG module with the complex of `A`-modules. -/
def toValue (M : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))) (i : ℤ) :
    (V.functor.obj M).X i →+ (moduleValue M).X i :=
  (((V.underlyingIso.hom.app M).f i).hom).toAddMonoidHom

/-- The comparison with the underlying module value is bijective in each degree. -/
theorem toValue_bijective (M : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A)))
    (i : ℤ) : Function.Bijective (V.toValue M i) :=
  ConcreteCategory.bijective_of_isIso (((HomologicalComplex.eval _ _ i).mapIso
    (V.underlyingIso.app M)).hom)

/-- The comparison with the underlying module value commutes with the differential. -/
theorem toValue_d (i j : ℤ) (x : (V.functor.obj M).X i) :
    V.toValue M j ((V.functor.obj M).d i j x) = (moduleValue M).d i j (V.toValue M i x) :=
  (ConcreteCategory.congr_hom ((V.underlyingIso.hom.app M).comm i j) x).symm

/-- Under the comparison, scalar multiplication acts by the corresponding degree-zero map. -/
theorem toValue_smul (i : ℤ) (a : A) (x : (V.functor.obj M).X i) :
    V.toValue M i (a • x) = ((M.toEnrichedFunctor.dgMap 0 (C.degreeZero.symm a) :
      Cochain (moduleValue M) (moduleValue M) 0).v i i (by omega)).hom (V.toValue M i x) :=
  (V.action M i a x).trans (cochainEval_apply k _ 0 i (by omega) _)

private theorem toValue_homogeneousMap (i p q : ℤ) (h : p + i = q) (a : DGHom k i M M')
    (x : (V.functor.obj M).X p) :
    V.toValue M' q (((V.homogeneousMap M M' i a).v p q h).hom x) =
      ((DGFunctor.dgApp k (C := (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ)
          i (op PUnit.unit) a : Cochain (moduleValue M) (moduleValue M') i).v p q h).hom
        (V.toValue M p x) :=
  (V.homogeneousMap_eq M M' i p q h a x).trans (cochainEval_apply k _ i q h _)

/-- On underlying values the image of a module morphism acts by its component at the unit. -/
theorem toValue_map (f : M ⟶ M') (i : ℤ) (x : (V.functor.obj M).X i) :
    V.toValue M' i ((V.functor.map f).f i x) =
      (moduleComponent f (op PUnit.unit)).f i (V.toValue M i x) :=
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (V.underlyingIso.hom.naturality f) i) x

/-- A morphism of DG modules of degree `i` is determined by its component at the unique object. -/
private theorem dgHom_ext_unit {i : ℤ} {a b : DGHom k i M M'}
    (h : DGFunctor.dgApp k (C := (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ)
      i (op PUnit.unit) a = DGFunctor.dgApp k
        (C := (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ) i (op PUnit.unit) b) : a = b :=
  DGFunctor.dgHom_ext k fun ⟨_⟩ ↦ h

/-- A cochain of complexes of `A`-modules and a cochain of underlying complexes are compatible if
they correspond to each other under the comparison `toValue`. -/
def Compatible {i : ℤ} (z : Cochain (V.functor.obj M) (V.functor.obj M') i)
    (w : Cochain (moduleValue M) (moduleValue M') i) : Prop :=
  ∀ (p q : ℤ) (h : p + i = q) (x : (V.functor.obj M).X p),
    V.toValue M' q ((z.v p q h).hom x) = (w.v p q h).hom (V.toValue M p x)

variable {V}

private theorem compatible_homogeneousMap {i : ℤ} (a : DGHom k i M M') :
    V.Compatible (V.homogeneousMap M M' i a)
      (DGFunctor.dgApp k (C := (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ)
          i (op PUnit.unit) a) :=
  fun p q h x ↦ V.toValue_homogeneousMap i p q h a x

private theorem Compatible.eq_left {i : ℤ} {z z' : Cochain (V.functor.obj M) (V.functor.obj M') i}
    {w : Cochain (moduleValue M) (moduleValue M') i} (h : V.Compatible z w)
    (h' : V.Compatible z' w) : z = z' := by
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  ext x
  exact (V.toValue_bijective M' q).injective ((h p q hpq x).trans (h' p q hpq x).symm)

private theorem Compatible.eq_right {i : ℤ} {z : Cochain (V.functor.obj M) (V.functor.obj M') i}
    {w w' : Cochain (moduleValue M) (moduleValue M') i} (h : V.Compatible z w)
    (h' : V.Compatible z w') : w = w' := by
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  ext y
  obtain ⟨x, rfl⟩ := (V.toValue_bijective M p).surjective y
  exact (h p q hpq x).symm.trans (h' p q hpq x)

private theorem Compatible.δ {i j : ℤ} (hij : i + 1 = j)
    {z : Cochain (V.functor.obj M) (V.functor.obj M') i}
    {w : Cochain (moduleValue M) (moduleValue M') i} (h : V.Compatible z w) :
    V.Compatible (CochainComplex.HomComplex.δ i j z) (CochainComplex.HomComplex.δ i j w) := by
  intro p q hpq x
  rw [δ_v i j hij z p q hpq (q - 1) (p + 1) rfl rfl, δ_v i j hij w p q hpq (q - 1) (p + 1) rfl rfl]
  have h₁ : V.toValue M' q ((V.functor.obj M').d (q - 1) q ((z.v p (q - 1) (by omega)).hom x)) =
      (moduleValue M').d (q - 1) q ((w.v p (q - 1) (by omega)).hom (V.toValue M p x)) :=
    (V.toValue_d _ _ _).trans (congrArg _ (h p (q - 1) (by omega) x))
  have h₂ : V.toValue M' q ((z.v (p + 1) q (by omega)).hom ((V.functor.obj M).d p (p + 1) x)) =
      (w.v (p + 1) q (by omega)).hom ((moduleValue M).d p (p + 1) (V.toValue M p x)) :=
    (h (p + 1) q (by omega) _).trans (congrArg _ (V.toValue_d _ _ _))
  refine (map_add (V.toValue M' q) _ _).trans (congrArg₂ (· + ·) h₁ ?_)
  rcases Int.units_eq_one_or j.negOnePow with hj | hj
  · rw [hj, one_smul, one_smul]
    exact h₂
  · rw [hj, Units.neg_smul, one_smul, Units.neg_smul, one_smul]
    exact (map_neg (V.toValue M' q) _).trans (congrArg _ h₂)

private theorem exists_compatible {i : ℤ} (z : Cochain (V.functor.obj M) (V.functor.obj M') i) :
    ∃ w : Cochain (moduleValue M) (moduleValue M') i, V.Compatible z w := by
  refine ⟨Cochain.mk fun p q h ↦ ((V.underlyingIso.app M).inv.f p) ≫
    (ModuleCat.restrictScalars (algebraMap k A)).map (z.v p q h) ≫
      ((V.underlyingIso.app M').hom.f q), fun p q h x ↦ ?_⟩
  have hx : ((V.underlyingIso.app M).inv.f p).hom (V.toValue M p x) = x :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (V.underlyingIso.app M).hom_inv_id p) x
  rw [Cochain.mk_v]
  exact congrArg (fun y ↦ V.toValue M' q ((z.v p q h).hom y)) hx.symm

variable (V)

private theorem homogeneousMap_injective (i : ℤ) :
    Function.Injective (V.homogeneousMap M M' i) := by
  intro a b h
  have h₁ := compatible_homogeneousMap (V := V) a
  rw [h] at h₁
  exact dgHom_ext_unit (h₁.eq_right (compatible_homogeneousMap b))

private theorem homogeneousMap_add (i : ℤ) (a b : DGHom k i M M') :
    V.homogeneousMap M M' i (a + b) = V.homogeneousMap M M' i a + V.homogeneousMap M M' i b := by
  refine (compatible_homogeneousMap (V := V) (a + b)).eq_left fun p q h x ↦ ?_
  have h₁ := compatible_homogeneousMap (V := V) a p q h x
  have h₂ := compatible_homogeneousMap (V := V) b p q h x
  rw [Cochain.add_v, map_add]
  refine (map_add (V.toValue M' q) _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans ?_)
  rfl

/-- The comparison of Hom complexes commutes with the differentials. -/
theorem homogeneousMap_dgDifferential (i : ℤ) (a : DGHom k i M M') :
    V.homogeneousMap M M' (i + 1) (dgDifferential k i a) =
      δ i (i + 1) (V.homogeneousMap M M' i a) := by
  refine (compatible_homogeneousMap (V := V) (dgDifferential k i a)).eq_left ?_
  rw [DGFunctor.dgApp_dgDifferential, dgDifferential_linearHomComplex]
  exact (compatible_homogeneousMap a).δ rfl

variable {V} in
/-- A cochain of underlying complexes which is compatible with a cochain of complexes of
`A`-modules commutes with the action of the coefficient algebra. -/
theorem Compatible.dgComp_dgMap {i : ℤ} {z : Cochain (V.functor.obj M) (V.functor.obj M') i}
    {w : DGHom k i (moduleValue M) (moduleValue M')} (h : V.Compatible z w) (a : A) :
    dgComp k (M.toEnrichedFunctor.dgMap 0 (C.degreeZero.symm a)) w (zero_add i) =
      dgComp k w (M'.toEnrichedFunctor.dgMap 0 (C.degreeZero.symm a)) (add_zero i) := by
  refine Cochain.ext (F := moduleValue M) (G := moduleValue M') _ _ fun r s hrs ↦ ?_
  rw [dgComp_v k _ _ (zero_add i) r r s (by omega) hrs,
    dgComp_v k _ _ (add_zero i) r s s hrs (by omega), zero_mul, mul_zero, Int.negOnePow_zero,
    one_smul, one_smul]
  ext y
  obtain ⟨x, rfl⟩ := (V.toValue_bijective M r).surjective y
  have h₁ := (h r s hrs (a • x)).trans (congrArg _ (V.toValue_smul r a x))
  have h₂ := (V.toValue_smul s a ((z.v r s hrs).hom x)).trans (congrArg _ (h r s hrs x))
  rw [map_smul] at h₁
  exact h₁.symm.trans h₂

variable {V} in
private theorem Compatible.isNatural {i : ℤ} {z : Cochain (V.functor.obj M) (V.functor.obj M') i}
    {w : DGHom k i (moduleValue M) (moduleValue M')} (h : V.Compatible z w) :
    DGFunctor.IsNatural (F := M) (G := M') (n := i) fun X ↦ (match X with
      | ⟨_⟩ => w) := by
  refine DGFunctor.isNatural_def.2 ?_
  rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ p m f h₁ h₂
  by_cases hp : p = 0
  · subst hp
    obtain ⟨a, rfl⟩ := C.degreeZero.symm.surjective f
    obtain rfl : i = m := by omega
    rw [zero_mul, Int.negOnePow_zero, one_smul]
    exact h.dgComp_dgMap a
  · have hf : f = 0 := by
      have := ModuleCat.subsingleton_of_isZero (C.otherDegrees p hp)
      exact Subsingleton.elim (α := (N.functor.obj (ordinaryAlgebras.obj A)).X.X p) f 0
    rw [hf, map_zero, map_zero, zero_dgComp, dgComp_zero, smul_zero]

private theorem homogeneousMap_surjective (i : ℤ) :
    Function.Surjective (V.homogeneousMap M M' i) := by
  intro z
  obtain ⟨w, hw⟩ := exists_compatible z
  refine ⟨(DGFunctor.dgHomEquiv k M M' i).symm ⟨_, DGFunctor.mem_natTransSubmodule.2
    hw.isNatural⟩, ?_⟩
  refine Compatible.eq_left (compatible_homogeneousMap _) ?_
  rw [DGFunctor.dgApp_dgHomEquiv_symm_apply]
  exact hw

/-! ### Closed morphisms of degree zero -/

variable {V} in
private theorem compatible_ofHom_map (f : M ⟶ M') :
    V.Compatible (Cochain.ofHom (V.functor.map f)) (DGNatTrans.dgApp f (op PUnit.unit)) := by
  intro p q hpq x
  obtain rfl : p = q := by omega
  rw [Cochain.ofHom_v]
  exact V.toValue_map f p x

private theorem dgApp_closedModuleMap (a : DGHom k 0 M M') (ha : dgDifferential k 0 a = 0) :
    DGNatTrans.dgApp (closedModuleMap a ha) (op PUnit.unit) =
      DGFunctor.dgApp k (C := (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ) 0
        (op PUnit.unit) a := by
  have h : ((DGFunctor.homEquivDGCycles k M M' (closedModuleMap a ha) : dgCycles k M M') :
      DGHom k 0 M M') = a := by
    unfold closedModuleMap
    rw [Equiv.apply_symm_apply]
  have h₁ := DGFunctor.dgApp_homEquivDGCycles_apply k (closedModuleMap a ha) (op PUnit.unit)
  rw [h] at h₁
  exact (DGNatTrans.dgApp_eq_dgClosedHom _ _).trans h₁.symm

/-- The chain map given by a closed morphism is its homogeneous comparison map. -/
theorem ofHom_map_closedModuleMap (a : DGHom k 0 M M') (ha : dgDifferential k 0 a = 0) :
    Cochain.ofHom (V.functor.map (closedModuleMap a ha)) = V.homogeneousMap M M' 0 a := by
  have h := compatible_ofHom_map (V := V) (closedModuleMap a ha)
  rw [dgApp_closedModuleMap] at h
  exact h.eq_left (compatible_homogeneousMap a)

/-- Every chain map comes from a closed morphism of DG modules. -/
theorem exists_map_closedModuleMap_eq (φ : V.functor.obj M ⟶ V.functor.obj M') :
    ∃ (a : DGHom k 0 M M') (ha : dgDifferential k 0 a = 0),
      V.functor.map (closedModuleMap a ha) = φ := by
  obtain ⟨a, ha⟩ := V.homogeneousMap_surjective 0 (Cochain.ofHom φ)
  have ha' : dgDifferential k 0 a = 0 := by
    apply V.homogeneousMap_injective (0 + 1)
    rw [V.homogeneousMap_dgDifferential, ha, δ_ofHom]
    have h := V.homogeneousMap_add (M := M) (M' := M') (0 + 1) 0 0
    rw [add_zero, left_eq_add] at h
    exact h.symm
  exact ⟨a, ha', Cochain.ofHom_injective ((V.ofHom_map_closedModuleMap a ha').trans ha)⟩

/-- Passing from ordinary DG modules to complexes is faithful. -/
instance faithful_functor : V.functor.Faithful where
  map_injective {M M'} f g h := by
    have h₁ := compatible_ofHom_map (V := V) f
    rw [h] at h₁
    exact DGNatTrans.ext_dgApp fun ⟨_⟩ ↦ h₁.eq_right (compatible_ofHom_map g)

/-- Every chain map between the associated complexes comes from a module morphism. -/
instance full_functor : V.functor.Full where
  map_surjective φ := by
    obtain ⟨a, ha, h⟩ := V.exists_map_closedModuleMap_eq φ
    exact ⟨_, h⟩

private theorem homogeneousMap_sub (i : ℤ) (a b : DGHom k i M M') :
    V.homogeneousMap M M' i (a - b) = V.homogeneousMap M M' i a - V.homogeneousMap M M' i b := by
  rw [eq_sub_iff_add_eq, ← V.homogeneousMap_add, sub_add_cancel]

/-- Two closed morphisms of DG modules are homotopic if and only if the corresponding chain maps are
homotopic. -/
theorem homOf_eq_iff_nonempty_homotopy {a b : DGHom k 0 M M'} (ha : a ∈ dgCycles k M M')
    (hb : b ∈ dgCycles k M M') :
    DGHomotopyCategory.homOf k a ha = DGHomotopyCategory.homOf k b hb ↔
      Nonempty (Homotopy (V.functor.map (closedModuleMap a ((mem_dgCycles k).1 ha)))
        (V.functor.map (closedModuleMap b ((mem_dgCycles k).1 hb)))) := by
  rw [DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(Cochain.equivHomotopy _ _).symm ⟨V.homogeneousMap M M' (-1) c, ?_⟩⟩
    rw [V.ofHom_map_closedModuleMap, V.ofHom_map_closedModuleMap, ← sub_eq_iff_eq_add,
      ← V.homogeneousMap_sub, ← hc]
    exact V.homogeneousMap_dgDifferential (-1) c
  · rintro ⟨h⟩
    obtain ⟨z, hz⟩ := Cochain.equivHomotopy _ _ h
    obtain ⟨c, rfl⟩ := V.homogeneousMap_surjective (-1) z
    refine ⟨c, V.homogeneousMap_injective 0 ?_⟩
    rw [V.ofHom_map_closedModuleMap, V.ofHom_map_closedModuleMap, ← sub_eq_iff_eq_add,
      ← V.homogeneousMap_sub] at hz
    exact (V.homogeneousMap_dgDifferential (-1) c).trans hz.symm

/-- The DG Hom complex of two DG modules is exact in degree `p + 1` if every cocycle of degree
`p + 1` between the associated complexes is a coboundary. -/
theorem exactAt_dgHomComplex {p : ℤ}
    (h : ∀ z : Cocycle (V.functor.obj M) (V.functor.obj M') (p + 1),
      z ∈ coboundaries (V.functor.obj M) (V.functor.obj M') (p + 1)) :
    (dgHomComplex k M M').ExactAt (p + 1) := by
  rw [exactAt_iff_forall_exists_dgDifferential_eq]
  intro a ha
  have h₀ : V.homogeneousMap M M' (p + 1 + 1) 0 = 0 := by
    have h := V.homogeneousMap_add (M := M) (M' := M') (p + 1 + 1) 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  have hz : δ (p + 1) (p + 1 + 1) (V.homogeneousMap M M' (p + 1) a) = 0 := by
    rw [← V.homogeneousMap_dgDifferential, ha, h₀]
  obtain ⟨y, hy⟩ := (mem_coboundaries_iff _ p rfl).1 (h (Cocycle.mk _ (p + 1 + 1) rfl hz))
  obtain ⟨b, rfl⟩ := V.homogeneousMap_surjective p y
  exact ⟨b, V.homogeneousMap_injective (p + 1) ((V.homogeneousMap_dgDifferential p b).trans hy)⟩

end OrdinaryModuleSource

end MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
