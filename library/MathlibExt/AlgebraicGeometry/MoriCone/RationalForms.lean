/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferential
public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialRestrict
public import MathlibExt.AlgebraicGeometry.MoriCone.LineBundleSections
public import MathlibExt.AlgebraicGeometry.OrderedAffineCover.Cech
public import MathlibExt.AlgebraicGeometry.SphericalTwists.PullbackStalk
public import MathlibExt.LinearAlgebra.Alternating.RestrictScalars

/-!
# D. Top differential forms

Let `f` be a smooth morphism of relative dimension `n` to an affine scheme. The `n`-th exterior
power of its differentials is a line bundle; this is a theorem of Atlas
(`Scheme.Hom.isLineBundle_topDifferentials` in `Modules/Determinant.lean`), and in the cone theorem
it is the line bundle that chapters 7, 8 and 11 work with.

The main thing in this chapter is `topEval`: on an integral scheme over a field `k` it turns top
forms into elements of the function field `L`. A function on a nonempty open set is an element of
`L` (`value`). A derivation of `L` over `k` applied to it is a linear function of its differential
(`differentialEval`), and `n` derivations together turn a top form into an element of `L`, by a
determinant: the form `da₁ ∧ … ∧ daₙ` goes to `det (δᵢ aⱼ)` (`topEval_apply`, with `jacobianDet` for
the determinant). These maps are defined on presheaves, but since they are compatible with
restriction and linear over the functions, they extend to the associated sheaves
(`GenericEval.extend`), and `topEval` thus to all sections of `Ωⁿ`. On an affine open set the
differentials of functions span the sections of the sheaf of differentials (`span_formD`).

Two chapters use this. In chapter 8 it compares the Jacobian minors in two charts, in chapter 11 it
gives the coefficient of a form with respect to logarithmic differentials.

The map of the whole proof stands in `MoriCone/ConeTheorem.lean`.
-/

open CategoryTheory Opposite AlgebraicGeometry

universe u

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.RationalForms

open LineBundleSections

/-! ### The determinant of the derivatives of functions -/

section

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {n : ℕ}

/- The value of a wedge of differentials on a tuple of derivations: `det (δᵢ wⱼ)`. -/
def jacobianDet (δ : Fin n → Derivation k L L) (w : Fin n → L) : L :=
  (Matrix.of fun i j ↦ δ i (w j)).det

end

/-! ### Functions as elements of the function field -/

section

open CoherentCurveLinearSeries

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))

/- The field of rational functions with the base field acting by constants. The homomorphism from
the base field is `AlgebraicCurve.baseToFunctionField` in `Curve/CurveModel.lean`. -/
@[instance_reducible] def fieldAlgebra : Algebra k X.functionField :=
  ((X.germToFunctionField ⊤).hom.comp (globalScalarMap f)).toAlgebra

/- On a nonempty open of an integral scheme over a field, the inclusion of regular functions
into the function field respects the action of the base field. -/
theorem isScalarTower_functionField (U : X.Opens) [Nonempty U] :
    let := fieldAlgebra f
    let := f.sectionsAlgebra U
    IsScalarTower k Γ(X, U) X.functionField := by
  intro _ _
  refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
  exact (X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) (genericPoint X)
    (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›))
    (globalScalarMap f a)).symm

end

section

open IsLocalRing CoherentCurveLinearSeries

variable {Y : Scheme.{u}} [IsIntegral Y] {k : Type u} [Field k] (f : Y ⟶ Spec (.of k))

/- The image of a section in the function field, with nonemptiness of the open supplied by a
point of it. -/
abbrev value {U : Y.Opens} {x : Y} (h : x ∈ U) (a : Γ(Y, U)) : Y.functionField :=
  have : Nonempty U := ⟨⟨x, h⟩⟩
  Y.germToFunctionField U a

/- Restricting a regular function to a nonempty open of an integral scheme leaves its image in
the function field unchanged. -/
theorem value_res {U V : Y.Opens} {x : Y} (hx : x ∈ V) (h : V ≤ U) (a : Γ(Y, U)) :
    value hx (resR h a) = value (h hx) a :=
  Y.presheaf.germ_res_apply (homOfLE h) (genericPoint Y)
    ((genericPoint_specializes x).mem_open V.isOpen hx) a

/- The morphism from the spectrum of the function field to `Y`, followed by `f`, is given by the
algebra map from `k` to the function field. -/
theorem fromSpecStalk_genericPoint_comp :
    let := fieldAlgebra f
    Y.fromSpecStalk (genericPoint Y) ≫ f = Spec.map (CommRingCat.ofHom
      (algebraMap k Y.functionField)) := by
  intro _
  let η := genericPoint Y
  let q : CommRingCat.of k ⟶ Y.presheaf.stalk η :=
    StructureSheaf.toStalk (CommRingCat.of k) (f η) ≫ f.stalkMap η
  have he : q = CommRingCat.ofHom (algebraMap k Y.functionField) := by
    ext a
    change f.stalkMap η ((Spec (.of k)).presheaf.germ ⊤ (f η) trivial
      ((Scheme.ΓSpecIso (.of k)).inv a)) = _
    exact Scheme.Hom.germ_stalkMap_apply f ⊤ η trivial ((Scheme.ΓSpecIso (.of k)).inv a)
  rw [← he]
  refine Eq.trans ?_ (Spec.map_comp (StructureSheaf.toStalk (CommRingCat.of k) (f η))
    (f.stalkMap η)).symm
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq']
  rfl

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.RationalForms
end

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.RationalForms

open LineBundleSections

/-! ### Rational functionals and sheafification -/

section

open PullbackStalk

variable {Y : Scheme.{u}} (M : Y.PresheafOfModules)

/- Sheafification of a presheaf of modules on a scheme. -/
abbrev associated : Y.Modules :=
  (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj M

/- The canonical morphism to the associated sheaf. -/
abbrev toAssociated :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app M

/- Every section of an associated sheaf of modules comes locally from a presheaf section. -/
theorem exists_lift_associated {U : Y.Opens} (s : Γ(associated M, U)) (x : Y) (hx : x ∈ U) :
    ∃ (V : Y.Opens) (h : V ≤ U), x ∈ V ∧ ∃ t : M.obj (op V),
      (toAssociated M).app (op V) t = (associated M).presheaf.map (homOfLE h).op s := by
  let J := Opens.grothendieckTopology Y
  let T := PresheafOfModules.toPresheaf Y.ringCatSheaf.obj
  have h : Presheaf.IsLocallySurjective J (T.map (toAssociated M)) := by
    change Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J (T.obj M))
    infer_instance
  obtain ⟨V, i, ⟨t, ht⟩, hv⟩ := h.imageSieve_mem (U := U) s x hx
  exact ⟨V, i.le, hv, t, ht⟩

variable [IsIntegral Y]

/- A compatible family of linear maps on nonempty opens with values in the function field. -/
structure GenericEval where
  /-- A linear functional with values in the function field on each nonempty open. -/
  ev : ∀ (U : Y.Opens) [Nonempty U], (M.obj (op U) : Type u) →ₗ[Γ(Y, U)] Y.functionField
  /-- The value is unchanged by restriction to a nonempty open. -/
  res : ∀ {U V : Y.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U) (m : M.obj (op U)),
    ev V (M.map (homOfLE h).op m) = ev U m

namespace GenericEval

variable {M} (E : GenericEval M)

/- The presheaf morphism associated to compatible rational functionals on an integral scheme,
with target the skyscraper of its function field at the generic point. -/
def toSky : M ⟶ (sky (genericPoint Y) Y.functionField).val :=
  PresheafOfModules.homMk (M₁ := M) (M₂ := skyPre (genericPoint Y) Y.functionField)
    { app := fun U ↦ AddCommGrpCat.ofHom (X := AddCommGrpCat.of (M.obj U))
        (Y := AddCommGrpCat.of (SkySec (genericPoint Y) Y.functionField U.unop))
        (AddMonoidHom.mk' (fun m h ↦
          have : Nonempty U.unop := ⟨⟨_, h.down⟩⟩
          E.ev U.unop m) (fun a b ↦ by
            funext h
            have : Nonempty U.unop := ⟨⟨_, h.down⟩⟩
            exact map_add (E.ev U.unop) a b))
      naturality := fun U V i ↦ by
        ext m
        funext h
        have : Nonempty V.unop := ⟨⟨_, h.down⟩⟩
        have : Nonempty U.unop := ⟨⟨_, i.unop.le h.down⟩⟩
        exact E.res i.unop.le m }
    (fun U (r : Γ(Y, U.unop)) m ↦ by
      funext h
      have : Nonempty U.unop := ⟨⟨_, h.down⟩⟩
      exact map_smul (E.ev U.unop) r m)

/- The morphism from the associated sheaf to the generic skyscraper of an integral scheme induced
by compatible rational functionals. -/
def toSkySheaf : associated M ⟶ sky (genericPoint Y) Y.functionField :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv M _).symm E.toSky

/- The functional on the associated sheaf. -/
def extend : GenericEval (associated M).val where
  ev U _ :=
    have h : genericPoint Y ∈ U := ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr
      (by simpa using ‹Nonempty U›)
    { toFun := fun m ↦ secEval (genericPoint Y) (E.toSkySheaf.app U m) h
      map_add' := fun a b ↦ congrArg (fun z ↦ secEval (genericPoint Y)
        (N := Y.functionField) (U := U) z h) (map_add (E.toSkySheaf.app U).hom a b)
      map_smul' := fun r m ↦ congrArg (fun z ↦ secEval (genericPoint Y)
        (N := Y.functionField) (U := U) z h) (Scheme.Modules.Hom.app_smul E.toSkySheaf r m) }
  res := by
    intro U V hU hV i m
    have hv : genericPoint Y ∈ V := ((genericPoint_spec Y).mem_open_set_iff V.isOpen).mpr
      (by simpa using hV)
    exact congrFun (show (E.toSkySheaf.app V ((associated M).presheaf.map (homOfLE i).op m) :
      SkySec (genericPoint Y) Y.functionField V) = _ from
      ConcreteCategory.congr_hom (E.toSkySheaf.mapPresheaf.naturality (homOfLE i).op) m) ⟨hv⟩

/- On a nonempty open of an integral scheme the extended functional takes the original value on
the image of a presheaf section under sheafification. -/
theorem extend_unit (U : Y.Opens) [Nonempty U] (m : M.obj (op U)) :
    E.extend.ev U ((toAssociated M).app (op U) m) = E.ev U m := by
  have hU : genericPoint Y ∈ U := ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr
    (by simpa using ‹Nonempty U›)
  have he : toAssociated M ≫ E.toSkySheaf.val = E.toSky :=
    Equiv.apply_symm_apply ((PresheafOfModules.sheafificationAdjunction
      (𝟙 Y.ringCatSheaf.obj)).homEquiv M _) _
  exact congrArg (fun ψ ↦ (show SkySec (genericPoint Y) Y.functionField U from
    (PresheafOfModules.Hom.app ψ (op U)) m) ⟨hU⟩) he

/- At each point, a value of the extended functional is the value of a presheaf section on
some smaller neighbourhood. -/
theorem exists_value {U : Y.Opens} [Nonempty U] (s : Γ(associated M, U)) (x : Y) (hx : x ∈ U) :
    ∃ (V : Y.Opens) (_ : V ≤ U) (hv : x ∈ V) (t : M.obj (op V)),
      have : Nonempty V := ⟨⟨x, hv⟩⟩
      E.ev V t = E.extend.ev U s := by
  obtain ⟨V, h, hv, t, ht⟩ := exists_lift_associated M s x hx
  have : Nonempty V := ⟨⟨_, hv⟩⟩
  exact ⟨V, h, hv, t, (E.extend_unit V t).symm.trans
    ((congrArg (E.extend.ev V) ht).trans (E.extend.res h s))⟩

end GenericEval

end

/-! ### Evaluating Kähler differentials on rational derivations -/

section

variable {Y : Scheme.{u}} [IsIntegral Y] {k : Type u} [Field k] (f : Y ⟶ Spec (.of k))

/- Rational derivations with scalars given by the structure morphism. -/
abbrev RationalDerivation := let := fieldAlgebra f; Derivation k Y.functionField Y.functionField

/- The universal differential in the presheaf of Kähler differentials. -/
abbrev presheafD {U : Y.Opens} (a : Γ(Y, U)) : f.kaehlerPresheaf.obj (op U) :=
  CommRingCat.KaehlerDifferential.d (f := f.constToPresheaf.app (op U)) a

omit [IsIntegral Y] in
/-- On any open of a scheme over a field, differentials of regular functions span the
corresponding module of presheaf differentials over the ring of sections. -/
private theorem presheafD_span (U : Y.Opens) :
    Submodule.span Γ(Y, U) (Set.range (presheafD f (U := U))) = ⊤ := by
  let := f.sectionsAlgebra U
  exact KaehlerDifferential.span_range_derivation k Γ(Y, U)

omit [IsIntegral Y] in
/- For a scheme over a field, the universal differential on sections commutes with restriction to
smaller opens. -/
theorem presheafD_res {U V : Y.Opens} (h : V ≤ U) (a : Γ(Y, U)) :
    f.kaehlerPresheaf.map (homOfLE h).op (presheafD f a) = presheafD f (resR h a) :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
    f.constToPresheaf (homOfLE h).op a

variable (δ : RationalDerivation f)

/- The linear functional induced on the differentials of the ring of a nonempty open by
a derivation of the function field. -/
def kdEval (U : Y.Opens) [Nonempty U] :
    (f.kaehlerPresheaf.obj (op U) : Type u) →ₗ[Γ(Y, U)] Y.functionField := by
  let := fieldAlgebra f
  let := f.sectionsAlgebra U
  have : IsScalarTower k Γ(Y, U) Y.functionField := isScalarTower_functionField f U
  exact (Derivation.compAlgebraMap (A := Γ(Y, U)) δ).liftKaehlerDifferential

/-- On a nonempty open of an integral scheme over a field, evaluating the differential of a
regular function on a rational derivation gives the derivative of its function field value. -/
private theorem kdEval_apply (U : Y.Opens) [Nonempty U] (a : Γ(Y, U)) :
    kdEval f δ U (presheafD f a) = δ (Y.germToFunctionField U a) := by
  let := fieldAlgebra f
  let := f.sectionsAlgebra U
  have : IsScalarTower k Γ(Y, U) Y.functionField := isScalarTower_functionField f U
  exact (Derivation.compAlgebraMap (A := Γ(Y, U)) δ).liftKaehlerDifferential_comp_D a

private theorem kdEval_res {U V : Y.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U)
    (m : f.kaehlerPresheaf.obj (op U)) :
    kdEval f δ V (f.kaehlerPresheaf.map (homOfLE h).op m) = kdEval f δ U m := by
  have hm : m ∈ Submodule.span Γ(Y, U) (Set.range (presheafD f (U := U))) := by
    rw [presheafD_span]; trivial
  induction hm using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨a, rfl⟩ := ha
    rw [presheafD_res, kdEval_apply, kdEval_apply]
    obtain ⟨x, hx⟩ := Classical.arbitrary V
    exact congrArg δ (value_res hx h a)
  | zero => rw [map_zero, map_zero]; exact map_zero (kdEval f δ V)
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add, map_add, ← h₁, ← h₂]
    exact map_add (kdEval f δ V) _ _
  | smul r m _ ih =>
    have he : f.kaehlerPresheaf.map (homOfLE h).op (r • m) =
        resR h r • (show f.kaehlerPresheaf.obj (op V) from
          f.kaehlerPresheaf.map (homOfLE h).op m) :=
      map_smul (f.kaehlerPresheaf.map (homOfLE h).op).hom r m
    rw [he, map_smul, map_smul, ih, Algebra.smul_def, Algebra.smul_def]
    obtain ⟨x, hx⟩ := Classical.arbitrary V
    exact congrArg (· * _) (value_res hx h r)

/- A derivation of the function field gives compatible functionals on the presheaf of
Kähler differentials. -/
def differentialEval : GenericEval f.kaehlerPresheaf where
  ev := kdEval f δ
  res := by exact kdEval_res f δ

end

/-! ### Exterior products of rational functionals -/

namespace GenericEval

open exteriorPower

variable {Y : Scheme.{u}} [IsIntegral Y] {n : ℕ} {M : Y.PresheafOfModules}
  (E : Fin n → GenericEval M)

/- The sectionwise exterior power of a presheaf of modules. -/
abbrev wedgePre {Y : Scheme.{u}} (n : ℕ) (M : Y.PresheafOfModules) : Y.PresheafOfModules :=
  (Scheme.Modules.presheafExteriorPower Y n).obj M

/- The determinant functional on wedges over one nonempty open. -/
def detAt (U : Y.Opens) [Nonempty U] :
    (⋀[Γ(Y, U)]^n (M.obj (op U)) : Type u) →ₗ[Γ(Y, U)] Y.functionField :=
  alternatingMapLinearEquiv
    ((AlternatingMap.restrictScalars (R := Γ(Y, U)) Matrix.detRowAlternating).compLinearMap
      (LinearMap.pi fun i ↦ (E i).ev U))

/-- On a nonempty open of an integral scheme the determinant functional on a pure wedge is the
determinant of the matrix of the rational functionals evaluated on its factors. -/
private theorem detAt_apply (U : Y.Opens) [Nonempty U] (v : Fin n → M.obj (op U)) :
    detAt E U (ιMulti Γ(Y, U) n v) = (Matrix.of fun i j ↦ (E i).ev U (v j)).det := by
  rw [detAt, alternatingMapLinearEquiv_apply_ιMulti, ← Matrix.det_transpose]
  rfl

private theorem detAt_res {U V : Y.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U)
    (m : ⋀[Γ(Y, U)]^n (M.obj (op U))) :
    detAt E V ((wedgePre n M).map (homOfLE h).op m) = detAt E U m := by
  have hm := (show m ∈ Submodule.span Γ(Y, U) (Set.range (ιMulti Γ(Y, U) n)) from by
    rw [ιMulti_span]; trivial)
  induction hm using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨v, rfl⟩ := ha
    have he : (wedgePre n M).map (homOfLE h).op (ιMulti Γ(Y, U) n v) =
        (show (wedgePre n M).obj (op V) from ιMulti Γ(Y, V) n
          (fun i ↦ M.map (homOfLE h).op (v i))) :=
      PresheafOfModules.extPow_map_ιMulti n M (homOfLE h).op v
    refine (congrArg (detAt E V) he).trans ?_
    refine (detAt_apply E V (fun i ↦ M.map (homOfLE h).op (v i))).trans ?_
    rw [detAt_apply]
    congr 1
    ext i j
    exact (E i).res h (v j)
  | zero =>
    have he := map_zero ((wedgePre n M).map (homOfLE h).op).hom
    exact (congrArg (detAt E V) he).trans ((map_zero _).trans (map_zero _).symm)
  | add a b _ _ ha hb =>
    have he := map_add ((wedgePre n M).map (homOfLE h).op).hom a b
    refine (congrArg (detAt E V) he).trans ?_
    exact (map_add (detAt E V) _ _).trans ((congrArg₂ (· + ·) ha hb).trans
      (map_add (detAt E U) _ _).symm)
  | smul r a _ ha =>
    have he := map_smul ((wedgePre n M).map (homOfLE h).op).hom r a
    refine (congrArg (detAt E V) he).trans ?_
    change detAt E V (resR h r • (show ⋀[Γ(Y, V)]^n (M.obj (op V)) from
      (wedgePre n M).map (homOfLE h).op a)) = _
    rw [map_smul, map_smul, ha, Algebra.smul_def, Algebra.smul_def]
    obtain ⟨x, hx⟩ := Classical.arbitrary V
    exact congrArg (· * _) (value_res hx h r)

/- A finite tuple of compatible rational functionals induces a rational functional on the
sectionwise exterior power. -/
def detEval : GenericEval (wedgePre n M) where
  ev := detAt E
  res := by exact detAt_res E

end GenericEval

/-! ### Evaluating top forms in the function field -/

section

open exteriorPower GenericEval

variable {Y : Scheme.{u}} {k : Type u} [Field k] (f : Y ⟶ Spec (.of k)) {n : ℕ}

/- The differential of a regular function as a section of the sheaf of differentials. -/
abbrev formD {U : Y.Opens} (a : Γ(Y, U)) : Γ(f.kaehler, U) := f.kaehlerToSections U (presheafD f a)

/- On an affine open the differentials of regular functions span the sections of the
Kähler sheaf. -/
theorem span_formD {U : Y.Opens} (hU : IsAffineOpen U) :
    Submodule.span Γ(Y, U) (Set.range (formD f (U := U))) = ⊤ := by
  let e := f.kaehlerAffineOpenEquiv hU
  have h (a : Γ(Y, U)) : e.symm (presheafD f a) = formD f a := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, formD, presheafD, ← f.kaehlerDerivation_d]
    exact (f.kaehlerAffineOpenEquiv_d hU a).symm
  let ψ : (f.kaehlerPresheaf.obj (op U) : Type u) →ₗ[Γ(Y, U)] Γ(f.kaehler, U) := e.symm.toLinearMap
  have he := congrArg (Submodule.map ψ) (presheafD_span f U)
  have hr : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr e.symm.surjective
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, hr,
    show ψ ∘ presheafD f = formD f from funext h] at he
  exact he

variable [IsIntegral Y] (δ : Fin n → RationalDerivation f)

/- The determinant functional before sheafifying the exterior power. -/
abbrev topEval := detEval (fun i ↦ (differentialEval f (δ i)).extend)

/- A pure wedge of differentials evaluates to the Jacobian determinant in the chosen
rational derivations. -/
theorem topEval_apply {U : Y.Opens} [Nonempty U] (a : Fin n → Γ(Y, U)) :
    let := fieldAlgebra f
    (topEval f δ).ev U (ιMulti Γ(Y, U) n (fun j ↦ formD f (a j))) =
      jacobianDet δ (fun j ↦ Y.germToFunctionField U (a j)) := by
  intro _
  refine (detAt_apply (fun i ↦ (differentialEval f (δ i)).extend) U
    (fun j ↦ formD f (a j))).trans ?_
  apply congrArg Matrix.det
  ext i j
  exact ((differentialEval f (δ i)).extend_unit U (presheafD f (a j))).trans
    (kdEval_apply f (δ i) U (a j))

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.RationalForms
