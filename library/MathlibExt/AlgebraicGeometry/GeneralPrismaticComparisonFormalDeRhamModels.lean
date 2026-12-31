/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FormalDeRhamModels
import MathlibExt.CategoryTheory.Adjunction.MapHomotopyCategory
import MathlibExt.RingTheory.Kaehler.DeRham
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.Adjunction

/-!
# Injective hypermodels for formal de Rham cohomology

For a formal scheme over the residue ring of a bounded prism, `injectiveSystem` equips
levelwise de Rham complexes and generator-preserving restrictions with compatible injective
resolutions. The construction `formalDeRhamModels` uses the sectionwise Kähler differential
and the maps of forms induced by the transitions of the formal scheme.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.FormalDeRhamModels
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open MathlibExt.RingTheory.BoundedPrisms
open PadicFormalSchemes RelativeDeRhamModels

section
open HomologicalComplex ComplexShape DerivedCategory
variable {C : Type*} [Category* C] [Abelian C]

private lemma existsResolution [EnoughInjectives C] (K : CochainComplex C ℕ) :
    ∃ (L : CochainComplex C ℕ) (u : K ⟶ L), QuasiIso u ∧ ∀ i, Injective (L.X i) := by
  obtain ⟨J, v, hv, hJ, hJ'⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    (K.extend embeddingUpNat) 0
  have : J.IsStrictlySupported embeddingUpNat := ⟨fun i hi ↦ J.isZero_of_isStrictlyGE 0 i (by
    have h : (i.toNat : ℤ) ≠ i := hi i.toNat
    omega)⟩
  let w := v ≫ inv (J.ιStupidTrunc embeddingUpNat)
  have hw : QuasiIso w := by unfold w; infer_instance
  obtain ⟨u, hu⟩ := (embeddingUpNat.extendFunctor C).map_surjective (X := K)
    (Y := J.restriction embeddingUpNat) w
  refine ⟨_, u, (quasiIso_extendMap_iff u embeddingUpNat).mp ?_, fun i ↦ hJ _⟩
  change QuasiIso ((embeddingUpNat.extendFunctor C).map u)
  rw [hu]
  exact hw

attribute [local instance] HasDerivedCategory.standard

private lemma existsComparison {K L I : CochainComplex C ℕ} (u : K ⟶ L) [QuasiIso u]
    [∀ i, Injective (I.X i)] (f : K ⟶ I) :
    ∃ g : L ⟶ I, Nonempty (Homotopy (u ≫ g) f) := by
  let E := embeddingUpNat.extendFunctor C
  let q := HomotopyCategory.quotient C (.up ℤ)
  have : IsIso (Qh.map (q.map (E.map u))) := by
    rw [isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact (quasiIso_extendMap_iff _ embeddingUpNat).mpr inferInstance
  obtain ⟨h, hh⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (q.obj (E.obj L))
    (I.extend embeddingUpNat)).surjective
      (inv (Qh.map (q.map (E.map u))) ≫ Qh.map (q.map (E.map f)))
  obtain ⟨g, rfl⟩ := (E ⋙ q).map_surjective (X := L) (Y := I) h
  refine ⟨g, ⟨Homotopy.ofExtend (e := embeddingUpNat) (HomotopyCategory.homotopyOfEq _ _ ?_)⟩⟩
  change (E ⋙ q).map (u ≫ g) = (E ⋙ q).map f
  apply (CochainComplex.IsKInjective.Qh_map_bijective (q.obj (E.obj K))
    (I.extend embeddingUpNat)).injective
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hh]
  exact IsIso.hom_inv_id_assoc (Qh.map (q.map (E.map u))) (Qh.map (q.map (E.map f)))
end

open TopologicalSpace in
private lemma inverseImageExact (R : Type) [CommRing R] {Z W : TopCat.{0}} (f : Z ⟶ W) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{0} R) f) := by
  have : RepresentablyFlat (Opens.map f) := flat_of_preservesFiniteLimits _
  have : ReflectsLimits (forget (ModuleCat.{0} R)) := reflectsLimits_of_reflectsIsomorphisms
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map f) (ModuleCat.{0} R)
    (Opens.grothendieckTopology W) (Opens.grothendieckTopology Z)

variable (p : ℕ) [Fact p.Prime] (P : Prism.{0} p) (X : FormalScheme p P.ring P.ideal)

/-- Let $p$ be prime, $(A,I)$ a bounded prism and $X$ a $p$-adic formal scheme over $A/I$.
Given de Rham complexes over $A/I$ at all levels of $X$ and restriction maps acting on
$a\,db_1 ∧ ⋯ ∧ db_i$ by restriction of every coefficient and function, this is a system of
termwise injective hypermodels with comparison maps lifting the restrictions up to homotopy. -/
def injectiveSystem (D : ∀ n, Differential P.Residue (level p P X n))
    (r : ∀ n, (D (n + 1)).natComplex ⟶
      ((pushforward p P X n).mapHomologicalComplex (.up ℕ)).obj (D n).natComplex)
    (hr : ∀ (n i : ℕ) (U : (level p P X (n + 1)).left.Opensᵒᵖ)
      (a : (level p P X (n + 1)).left.presheaf.obj U)
      (b : Fin i → (level p P X (n + 1)).left.presheaf.obj U),
      ((r n).f i).hom.app U
        (Differential.sheafGenerator P.Residue _ (D (n + 1)) i U a b) =
      Differential.sheafGenerator P.Residue _ (D n) i
        (op ((transitionScheme p P X n) ⁻¹ᵁ U.unop))
        (((transitionScheme p P X n).app U.unop).hom a)
        (fun j ↦ ((transitionScheme p P X n).app U.unop).hom (b j))) : System p P X := by
  choose L u hu hL using fun n ↦ existsResolution (D n).natComplex
  have hI (n i : ℕ) : Injective (((pushforward p P X n).mapHomologicalComplex
      (.up ℕ) |>.obj (L n)).X i) := by
    let f := TopCat.ofHom (transitionScheme p P X n).base.hom
    have := inverseImageExact P.Residue f
    exact (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} P.Residue) f).map_injective
      _ (hL n i)
  choose g hg using fun n ↦ existsComparison (u (n + 1))
    (r n ≫ ((pushforward p P X n).mapHomologicalComplex (.up ℕ)).map (u n))
  exact {
    differential := D
    resolution := L
    unit := u
    injectiveResolution := L
    toInjective := fun n ↦ 𝟙 (L n)
    sections_quasiIso := fun _ ↦ inferInstance
    inverseImage_exact := fun n ↦ inverseImageExact P.Residue _
    restriction := r
    generator := hr
    comparison := g
    unit_square := fun n ↦ (hg n).some }

open AlgebraicDifferentialSheaves

variable (R : Type) [CommRing R]
variable (Y : Over (Spec (CommRingCat.of R)))

/-- For a scheme $Y$ over the spectrum of a commutative ring $R$, the $R$-algebra structure on the
sections over the open $U$ given by the structure morphism of $Y$. -/
private abbrev sectionAlgebra (U : Y.left.Opensᵒᵖ) : Algebra R (Y.left.presheaf.obj U) :=
  ((scalarMap R Y).app U).hom.toAlgebra

attribute [local instance] sectionAlgebra

private def sectionD (i : ℕ) (U : Y.left.Opensᵒᵖ) :
    (formPresheaf R Y i).obj U ⟶ (formPresheaf R Y (i + 1)).obj U :=
  ConcreteCategory.ofHom (C := ModuleCat R) {
    KaehlerDifferential.deRhamPow (R := R) (A := Y.left.presheaf.obj U) i with
    map_smul' := fun r x ↦ Subtype.ext
      (KaehlerDifferential.deRham_algebraMap_smul (A := Y.left.presheaf.obj U) r x.val) }

private lemma sectionD_generator (i : ℕ) (U : Y.left.Opensᵒᵖ)
    (a : Y.left.presheaf.obj U) (b : Fin i → Y.left.presheaf.obj U) :
    sectionD R Y i U (generator R Y i U a b) = generator R Y (i + 1) U 1 (Fin.cons a b) := by
  unfold generator
  rw [one_smul]
  exact Subtype.ext (KaehlerDifferential.deRham_smul_ιMulti (R := R) i a b)

variable {Y} {Z : Over (Spec (CommRingCat.of R))} {U : Z.left.Opensᵒᵖ} {V : Y.left.Opensᵒᵖ}
  (φ : Z.left.presheaf.obj U ⟶ Y.left.presheaf.obj V)
  (hφ : 𝟙 (CommRingCat.of R) ≫ (scalarMap R Y).app V = (scalarMap R Z).app U ≫ φ)

private def oneFormsMap : CommRingCat.KaehlerDifferential ((scalarMap R Z).app U) →ₛₗ[φ.hom]
    CommRingCat.KaehlerDifferential ((scalarMap R Y).app V) where
  toFun x := CommRingCat.KaehlerDifferential.map hφ x
  map_add' x y := (CommRingCat.KaehlerDifferential.map hφ).hom.map_add x y
  map_smul' a x := (CommRingCat.KaehlerDifferential.map hφ).hom.map_smul a x

private def formsMap (i : ℕ) : (formPresheaf R Z i).obj U ⟶ (formPresheaf R Y i).obj V :=
  let F := ExteriorAlgebra.powMapₛₗ i φ.hom (oneFormsMap R φ hφ)
  ConcreteCategory.ofHom (C := ModuleCat R) { F.toAddMonoidHom with
    map_smul' := fun a x ↦ (F.map_smulₛₗ (((scalarMap R Z).app U).hom a) x).trans <|
      congrArg (fun r : Y.left.presheaf.obj V ↦ r • F x) (CategoryTheory.congr_fun hφ.symm a) }

private lemma formsMap_generator (i : ℕ) (a : Z.left.presheaf.obj U)
    (b : Fin i → Z.left.presheaf.obj U) :
    formsMap R φ hφ i (generator R Z i U a b) = generator R Y i V (φ a) (fun j ↦ φ (b j)) := by
  let F := oneFormsMap R φ hφ
  refine ((ExteriorAlgebra.powMapₛₗ i φ.hom F).map_smulₛₗ a _).trans ?_
  apply congrArg (φ a • ·)
  refine (ExteriorAlgebra.powMapₛₗ_ιMulti i φ.hom F _).trans ?_
  exact congrArg (exteriorPower.ιMulti (Y.left.presheaf.obj V) i)
    (funext fun j ↦ CommRingCat.KaehlerDifferential.map_d hφ (b j))

private lemma formsMap_d (i : ℕ) :
    formsMap R φ hφ i ≫ sectionD R Y i V = sectionD R Z i U ≫ formsMap R φ hφ (i + 1) := by
  ext x
  exact Subtype.ext (KaehlerDifferential.mapₛₗ_deRham (R := R) (R' := R)
    φ.hom (oneFormsMap R φ hφ) (fun a ↦ CommRingCat.KaehlerDifferential.map_d hφ a) x.val).symm

variable (Y)

/-- The relative de Rham differential of a scheme $Y$ over the spectrum of a commutative
ring $R$. On each open, it sends $a\,db_1 ∧ ⋯ ∧ db_i$ to $da ∧ db_1 ∧ ⋯ ∧ db_i$. -/
def relativeDifferential : Differential R Y where
  d i := {
    app := sectionD R Y i
    naturality := fun {_ _} f ↦ formsMap_d R (Y := Y) (Z := Y) (Y.left.presheaf.map f)
      ((scalarMap R Y).naturality f) i }
  square i := by
    ext U x
    let A := Y.left.presheaf.obj U
    let : Algebra R A := ((scalarMap R Y).app U).hom.toAlgebra
    exact Subtype.ext (KaehlerDifferential.deRham_deRham (R := R) (A := A) x.val)
  generator := sectionD_generator R Y

variable {Y} (f : Y ⟶ Z)

private lemma scalarSquare (U : Z.left.Opensᵒᵖ) :
    𝟙 (CommRingCat.of R) ≫ (scalarMap R Y).app (op (f.left ⁻¹ᵁ U.unop)) =
      (scalarMap R Z).app U ≫ f.left.app U.unop := by
  dsimp only [scalarMap]
  rw [Category.id_comp, Category.assoc, Category.assoc, f.left.naturality]
  rw [← Over.w f, Scheme.Hom.comp_appTop, Category.assoc]
  rfl

private lemma forms_ext {i : ℕ} {M : ModuleCat.{0} R}
    {g h : (formPresheaf R Z i).obj U ⟶ M}
    (hg : ∀ (a : Z.left.presheaf.obj U) (b : Fin i → Z.left.presheaf.obj U),
      g (generator R Z i U a b) = h (generator R Z i U a b)) : g = h := by
  let A := Z.left.presheaf.obj U
  have e : (g.hom.toAddMonoidHom : ⋀[A]^i Ω[A⁄R] →+ M) = h.hom.toAddMonoidHom :=
    KaehlerDifferential.addMonoidHom_ext_ιMulti (R := R) (A := A) hg
  ext x
  exact DFunLike.congr_fun e x

private lemma map_generator {V : Z.left.Opensᵒᵖ} (j : U ⟶ V) (i : ℕ)
    (a : Z.left.presheaf.obj U) (b : Fin i → Z.left.presheaf.obj U) :
    (formPresheaf R Z i).map j (generator R Z i U a b) =
      generator R Z i V (Z.left.presheaf.map j a) (fun k ↦ Z.left.presheaf.map j (b k)) :=
  formsMap_generator R (Y := Z) (Z := Z) (Z.left.presheaf.map j)
    ((scalarMap R Z).naturality j) i a b

private def rawRestriction (i : ℕ) : formPresheaf R Z i ⟶
    (TopologicalSpace.Opens.map f.left.base).op ⋙ formPresheaf R Y i where
  app U := formsMap R (f.left.app U.unop) (scalarSquare R f U) i
  naturality {U V} j := by
    apply forms_ext R
    intro a b
    let k := ((TopologicalSpace.Opens.map f.left.base).map j.unop).op
    change formsMap R (f.left.app V.unop) (scalarSquare R f V) i
      ((formPresheaf R Z i).map j (generator R Z i U a b)) =
      (formPresheaf R Y i).map k
        (formsMap R (f.left.app U.unop) (scalarSquare R f U) i (generator R Z i U a b))
    rw [map_generator, formsMap_generator, formsMap_generator, map_generator]
    exact congrArg₂ (generator R Y i _) (CategoryTheory.congr_fun (f.left.naturality j) a)
      (funext fun l ↦ CategoryTheory.congr_fun (f.left.naturality j) (b l))

/-- For a morphism $f : Y \to Z$ of schemes over the spectrum of a commutative ring $R$, the map of
complexes of presheaves from the relative differential forms on $Z$ to the direct image under $f$
of the sheafified relative differential forms on $Y$, given by restriction of forms along $f$. -/
private def toPushedForms : CochainComplex.of (formPresheaf R Z) (relativeDifferential R Z).d
      (relativeDifferential R Z).square ⟶
    ((sheafToPresheaf (topology R Z) (ModuleCat.{0} R)).mapHomologicalComplex (.up ℕ)).obj
      (((TopCat.Sheaf.pushforward (ModuleCat.{0} R)
        (TopCat.ofHom f.left.base.hom)).mapHomologicalComplex (.up ℕ)).obj
          (relativeDifferential R Y).natComplex) where
  f i := rawRestriction R f i ≫ Functor.whiskerLeft (TopologicalSpace.Opens.map f.left.base).op
    (toSheafify (topology R Y) (formPresheaf R Y i))
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    let F := (TopologicalSpace.Opens.map f.left.base).op
    let K (W) := CochainComplex.of _ (relativeDifferential R W).d (relativeDifferential R W).square
    have hK (W) : (K W).d i (i + 1) = (relativeDifferential R W).d i := CochainComplex.of_d _ _ _
    have h : rawRestriction R f i ≫ F.whiskerLeft ((relativeDifferential R Y).d i) =
        (relativeDifferential R Z).d i ≫ rawRestriction R f (i + 1) := by
      ext U : 2
      exact formsMap_d R (f.left.app U.unop) (scalarSquare R f U) i
    change (rawRestriction R f i ≫ F.whiskerLeft (toSheafify _ _)) ≫
      F.whiskerLeft (sheafifyMap (topology R Y) ((K Y).d i (i + 1))) =
        (K Z).d i (i + 1) ≫ rawRestriction R f (i + 1) ≫ F.whiskerLeft (toSheafify _ _)
    rw [hK, hK, Category.assoc, ← Functor.whiskerLeft_comp, ← toSheafify_naturality,
      Functor.whiskerLeft_comp, reassoc_of% h]

private def restrictionMap : (relativeDifferential R Z).natComplex ⟶
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} R)
      (TopCat.ofHom f.left.base.hom)).mapHomologicalComplex (.up ℕ)).obj
        (relativeDifferential R Y).natComplex :=
  (((sheafificationAdjunction (topology R Z) (ModuleCat.{0} R)).mapHomologicalComplexAdjunction
    (.up ℕ)).homEquiv _ _).symm (toPushedForms R f)

private lemma restrictionMap_generator (i : ℕ) (U : Z.left.Opensᵒᵖ)
    (a : Z.left.presheaf.obj U) (b : Fin i → Z.left.presheaf.obj U) :
    ((restrictionMap R f).f i).hom.app U
      (Differential.sheafGenerator R Z (relativeDifferential R Z) i U a b) =
    Differential.sheafGenerator R Y (relativeDifferential R Y) i (op (f.left ⁻¹ᵁ U.unop))
      ((f.left.app U.unop).hom a) (fun j ↦ (f.left.app U.unop).hom (b j)) := by
  have h := (((sheafificationAdjunction (topology R Z)
    (ModuleCat.{0} R)).mapHomologicalComplexAdjunction (.up ℕ)).homEquiv _ _).apply_symm_apply
      (toPushedForms R f)
  refine (CategoryTheory.congr_fun (NatTrans.congr_app (HomologicalComplex.congr_hom h i) U)
    (generator R Z i U a b)).trans ?_
  exact congrArg ((toSheafify (topology R Y) (formPresheaf R Y i)).app
    (op (f.left ⁻¹ᵁ U.unop)))
      (formsMap_generator R (f.left.app U.unop) (scalarSquare R f U) i a b)

end MathlibExt.AlgebraicGeometry.FormalDeRhamModels

namespace WantedExt.AlgebraicGeometry.GeneralPrismaticComparison
open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.AlgebraicGeometry.PadicFormalSchemes
open MathlibExt.AlgebraicGeometry.FormalDeRhamModels

/-- Normalized de Rham hypermodels of a formal scheme: for a prime $p$, a bounded prism $(A, I)$ and
a $p$-adic formal scheme $X$ over $A/I$, given by its levels $X_n$ over $A/(I + (p)^{n+1})$, a
`System` for $X$: for each level, a de Rham complex of $X_n$ over $A/I$ with a quasi-isomorphism to
a hypermodel that computes derived global sections (it maps to a termwise injective resolution by a
quasi-isomorphism that stays one on global sections), with exact inverse images along the
transitions, and restriction maps between consecutive levels that are fixed on the local generators
$a\,db_1 ∧ ⋯ ∧ db_i$ and compatible, up to homotopy, with the comparison maps of the hypermodels. -/
public def formalDeRhamModels
    (p : ℕ) [Fact p.Prime] (P : Prism.{0} p)
    (X : FormalScheme p P.ring P.ideal) : System p P X :=
  injectiveSystem p P X (fun n ↦ relativeDifferential P.Residue (level p P X n))
    (fun n ↦ restrictionMap P.Residue ((FormalScheme.algebraicDiagram p P.ring P.ideal X).map
      (homOfLE (Nat.le_succ n))))
    (fun n ↦ restrictionMap_generator P.Residue
      ((FormalScheme.algebraicDiagram p P.ring P.ideal X).map (homOfLE (Nat.le_succ n))))

end WantedExt.AlgebraicGeometry.GeneralPrismaticComparison
