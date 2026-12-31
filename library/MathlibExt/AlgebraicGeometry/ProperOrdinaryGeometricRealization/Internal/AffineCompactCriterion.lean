/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryChartSupports
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.RegularKernels
public import Mathlib.CategoryTheory.ObjectProperty.Kernels

/-!
# A criterion for the structure sheaf to be compact on its localizing subcategory

It suffices to check finite support of sections and acyclicity on every affine test for a
class of sheaves closed under sums and kernels. The comparison for unbounded complexes uses
the basis of affine étale cells, not a boundedness assumption on the objects of the sum.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.StrictModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringVanishing

universe u
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high]
  MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.sums

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} {X : Scheme.{u}}
    (P : ObjectProperty (EtaleModules O X))

/- Every sheaf in the class `P` satisfies `Refines (OnAffine O X)`. -/
def Resolves : Prop := ∀ M, P M → Refines (OnAffine O X) M

variable [P.IsClosedUnderKernels]

/- If `P` satisfies `Resolves`, free affine cells satisfy `AcyclicKernels P`. -/
theorem kernel_criterion (h : Resolves P) (M : EtaleModules O X) (hm : OnAffine O X M) :
    AcyclicKernels P M := by
  constructor
  · exact fun N hn n h₀ => vanishing (h N hn) n h₀ hm
  · intro V W hv hw f n h₀
    exact vanishing (h _ (P.prop_kernel f hv hw)) n h₀ hm

/- On an affine scheme the structure sheaf is the free cell on an affine étale scheme. -/
theorem unit_on_affine [IsAffine X] : OnAffine O X (line O X) :=
  ⟨Scheme.Etale.mk (𝟙 X), inferInstanceAs (IsAffine X), ⟨unitCell (etaleStructureRing O X)⟩⟩

/- The cells `testCell O X j` are free cells on affine étale schemes. -/
theorem small_on_affine (j : SmallModel.{u} X.AffineEtale) : OnAffine O X (testCell O X j) := by
  refine ⟨smallTest X j, ?_, ⟨Iso.refl _⟩⟩
  let V := (equivSmallModel.{u} X.AffineEtale).inverse.obj j
  change IsAffine (Spec V.left.unop)
  infer_instance

variable [P.ContainsZero] [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryCoproducts]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]

/- A free affine cell with finite support on sums from `P` is compact relative to the unit. -/
theorem relative_criterion [IsAffine X] (h : Resolves P) (hp : P (line O X))
    {M : EtaleModules O X} (hm : OnAffine O X M) (small : SectionFinite.{_, _, u} P M) :
    FiniteSupport.CompactRelative.{_, _, u} (localUnit O X)
      (DerivedCategory.Q.obj (one M 0)) := by
  intro J
  refine compact_of_kernels (etale_sums O X) small hp (kernel_criterion P h _ hm)
    (kernel_criterion P h _ unit_on_affine) ?_
  intro N Y hy hr n
  let R := etaleStructureRing O X
  have hsum : ∀ I : Type u, HasColimitsOfShape (Discrete I) (SheafOfModules.{u} R) :=
    fun I => sums I
  exact on_cells R (smallTest X) (smallTest_detects R) (etale_sums O X) n
    (fun i => regular P (kernel_criterion P h _ (small_on_affine i)) hy) hr.homology

/- If maps from the structure sheaf to sums in `P` have finite support, `UnitCompact` holds. -/
theorem compact_criterion [IsAffine X] (h : Resolves P) (hp : P (line O X))
    (small : SectionFinite.{_, _, u} P (line O X)) : UnitCompact O X := by
  intro J
  exact relative_criterion P h hp unit_on_affine small (J := J)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction
