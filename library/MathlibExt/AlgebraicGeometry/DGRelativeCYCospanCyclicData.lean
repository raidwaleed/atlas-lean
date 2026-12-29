/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
public import MathlibExt.Algebra.Homology.RelativeCyclicGluingMap
public import MathlibExt.CategoryTheory.DGNegativeCoproduct

/-!
# Cyclic data for relative Calabi–Yau cospans

Use `dg_negative_coproduct` for the three coproducts in the given module data.
The cospan square supplies the equality required by the signed gluing construction,
including both exterior blocks and the compatibility correction in the interior block.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGRelativeCYDiagramLedger
open MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
open MathlibExt.CategoryTheory.DGMoritaCospanModels
open MathlibExt.CategoryTheory.DGCoherentIndexModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
  (dg_negative_coproduct relative_negative_cyclic_gluing)

universe u

/-- The normalized cyclic coproduct maps and signed full relative cone gluing are actual constructions. -/
@[nolint defsWithUnderscore]
def relative_cy_cospan_cyclic_data (k : Type u) [Field k] (P : Cospan (k := k))
    (S : NegativeTraceSystem k) (n : ℤ) (D : ModuleData P S n) : CyclicData D :=
  ⟨dg_negative_coproduct k _ _ S D.AB,
   dg_negative_coproduct k _ _ S D.BC,
   dg_negative_coproduct k _ _ S D.AC,
   relative_negative_cyclic_gluing k _ _ _ _ _ _
     (S.map P.e).map (S.map P.f).map (S.map P.g).map (S.map P.h).map
     (S.map P.i).map (S.map P.j).map (coefficientSquare P S)⟩

end WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted
