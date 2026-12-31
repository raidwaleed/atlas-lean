/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Coherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite.Devissage
import MathlibExt.AlgebraicGeometry.FinitePresentationCharts

/-!
# Coherent sheaves are the finitely presented ones

On a locally Noetherian scheme, a sheaf of modules is coherent in the sense of `IsCoh`, by its
sections over the affine open subsets, if and only if it is finitely presented in the sense of
`SheafOfModules.IsFinitePresentation`, by local presentations (`isCoh_iff_isFinitePresentation`).

Both conditions say that the sheaf is associated to a finite module over the affine open subsets, or
over small enough ones.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X : Scheme.{u}}

-- A coherent sheaf on a locally Noetherian scheme is finitely presented.
private theorem isFinitePresentation_of_isCoh [IsLocallyNoetherian X] {F : X.Modules}
    (hF : IsCoh F) :
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) F := by
  refine Scheme.Modules.isFinitePresentation_of_charts F fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU : IsAffineOpen U := hU
  let f := hU.fromSpec
  obtain ⟨M, ⟨e⟩⟩ := (CoherentClosure.isQuasicoherent_iff F).1 hF.isQC.isQuasicoherent U hU
  refine ⟨Γ(X, U), f, inferInstance, by rwa [hU.opensRange_fromSpec], M, ?_, ⟨e.symm⟩⟩
  -- the sections of `F` over `U` are a finite module over the functions
  have hfin : Module.Finite Γ(X, f ''ᵁ ⊤) Γ(F, f ''ᵁ ⊤) :=
    hF.finite _ ((isAffineOpen_top _).image_of_isOpenImmersion f)
  let N := (moduleSpecΓFunctor (R := Γ(X, U))).obj ((Scheme.Modules.restrictFunctor f).obj F)
  let τ : Γ(X, f ''ᵁ ⊤) ≅ Γ(X, U) := f.appIso ⊤ ≪≫ Scheme.ΓSpecIso Γ(X, U)
  let σ : Γ(X, f ''ᵁ ⊤) →+* Γ(X, U) := τ.hom.hom
  have hσ (r : Γ(X, U)) : σ (τ.inv r) = r := ConcreteCategory.congr_hom τ.inv_hom_id r
  have : RingHomSurjective σ := ⟨fun r ↦ ⟨τ.inv r, hσ r⟩⟩
  let g : Γ(F, f ''ᵁ ⊤) →ₛₗ[σ] N :=
    { toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        have h : τ.inv (σ c) = c := ConcreteCategory.congr_hom τ.hom_inv_id c
        exact (congrArg (fun d : Γ(X, f ''ᵁ ⊤) ↦ d • x) h).symm }
  have : Module.Finite Γ(X, U) N := .of_surjective g fun x ↦ ⟨x, rfl⟩
  exact Module.Finite.equiv (tilde.isoTop M ≪≫ moduleSpecΓFunctor.mapIso e).symm.toLinearEquiv

-- A finitely presented sheaf is coherent.
private theorem isCoh_of_isFinitePresentation {F : X.Modules}
    (hF : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) F) : IsCoh F := by
  have aux (M : SheafOfModules.{u} X.ringCatSheaf) [M.IsFinitePresentation] :
      M.IsFiniteType ∧ M.IsQuasicoherent := ⟨inferInstance, inferInstance⟩
  have h := CoherentCohomologyFinite.coh_of_isFiniteType F
    (hf := (@aux F hF).1) (hq := (@aux F hF).2)
  refine ⟨?_, h.2⟩
  have loc {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) :=
    (CoherentCohomologyFinite.isLocalizedModule_basicOpen_iff F f).1
      ((CoherentCohomologyFinite.essImage_tilde_iff_isLocalizedModule F hU).1 (h.1 U hU) f)
  exact ⟨fun _ hU f ↦ (loc hU f).1, fun _ hU f ↦ (loc hU f).2⟩

/-- On a locally Noetherian scheme `X`, a sheaf of modules `F` is coherent, that is, quasi-coherent
with finite modules of sections over the affine open subsets, if and only if it is finitely
presented, that is, a cokernel of a morphism between finite free sheaves near every point. -/
theorem isCoh_iff_isFinitePresentation [IsLocallyNoetherian X] {F : X.Modules} :
    IsCoh F ↔ SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) F :=
  ⟨isFinitePresentation_of_isCoh, isCoh_of_isFinitePresentation⟩

end MathlibExt.AlgebraicGeometry.ModulesCohomology
