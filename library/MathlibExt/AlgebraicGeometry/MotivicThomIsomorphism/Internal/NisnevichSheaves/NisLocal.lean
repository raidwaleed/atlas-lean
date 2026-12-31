/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.RepresentedCylinder
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Local surjectivity for Nisnevich sheaves of modules

Sheafification of presheaves of `ℤ`-modules on smooth schemes is computed on the underlying
presheaves of sets. So an epimorphism of Nisnevich sheaves is locally surjective.
-/

set_option autoImplicit false
@[expose] public section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels

variable {k : Type} [Field k]

/- The underlying set of a filtered colimit of `ℤ`-modules is the colimit of the sets. -/
private lemma cover_preserves (X : SmoothScheme k) :
    PreservesColimitsOfShape ((nisnevichTopology (k := k)).Cover X)ᵒᵖ
      (forget (ModuleCat.{1} ℤ)) := by
  have h : PreservesColimitsOfShape ((nisnevichTopology (k := k)).Cover X)ᵒᵖ
    (forget AddCommGrpCat.{1}) := inferInstance
  have h' : PreservesColimitsOfShape ((nisnevichTopology (k := k)).Cover X)ᵒᵖ
    (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1} ⋙ forget AddCommGrpCat.{1}) := inferInstance
  exact h'

/- Sheafification of presheaves of `ℤ`-modules is sheafification of presheaves of sets. -/
lemma nis_preservesSheafification :
    (nisnevichTopology (k := k)).PreservesSheafification (forget (ModuleCat.{1} ℤ)) := by
  have := cover_preserves (k := k)
  have : HasLimits (ModuleCat.{1} ℤ) := ModuleCat.hasLimits
  have : PreservesLimits (forget (ModuleCat.{1} ℤ)) := inferInstance
  have (X : SmoothScheme k) : HasColimitsOfShape ((nisnevichTopology (k := k)).Cover X)ᵒᵖ
    (ModuleCat.{1} ℤ) := inferInstance
  exact inferInstance

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]

/- Local isomorphisms of presheaves of `ℤ`-modules are the locally bijective maps. -/
instance nis_locallyBijective :
    (nisnevichTopology (k := k)).WEqualsLocallyBijective (ModuleCat.{1} ℤ) := by
  have := nis_preservesSheafification (k := k)
  exact inferInstance

/- Small coproducts of sheaves of modules. -/
instance nisCoproducts (J : Type) : HasColimitsOfShape (Discrete J) (NisModules (k := k)) :=
  (inferInstance : HasColimitsOfSize.{0, 0} (NisModules (k := k))).has_colimits_of_shape _

/- **An epimorphism of Nisnevich sheaves is locally surjective.** -/
lemma nis_locallySurjective {E Z : NisModules (k := k)} (p : E ⟶ Z) [Epi p] :
    Presheaf.IsLocallySurjective (nisnevichTopology (k := k)) p.hom := by
  have := nis_locallyBijective (k := k)
  exact (Sheaf.isLocallySurjective_iff_epi' _ p).2 inferInstance

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
