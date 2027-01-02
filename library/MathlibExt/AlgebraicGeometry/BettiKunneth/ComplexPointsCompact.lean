/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ComplexAnalytification
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.RingTheory.Valuation.ValuationSubring

import MathlibExt.AlgebraicGeometry.ComplexAnalytificationProper

/-!
# Complex points of proper and separated schemes

The complex points of a proper complex scheme are compact (`compactSpace_of_isProper`) and those of
a separated complex scheme are Hausdorff (`t2Space_of_isSeparated`), for the topology of
`MathlibExt.AlgebraicGeometry.ComplexAnalytification`.

Both follow from the valuative criterion. Consider an ultrafilter on the complex points such that
some affine open contains almost all points. The values of the regular functions on this open define
a point of the scheme with values in the field of germs of complex functions along the ultrafilter.
The germs that have a limit form a valuation ring of this field, and taking the limit is a ring
homomorphism from it to `ℂ`.

* On a proper scheme, every ultrafilter has such an affine open, by quasi-compactness, and the point
  extends to the valuation ring. Composing the extension with the limit gives a complex point to
  which the ultrafilter converges.
* On a separated scheme, suppose that the ultrafilter converges to a complex point. Then every
  affine open around this limit contains almost all points, and the limit comes from an extension of
  the point to the valuation ring. This extension is unique, and so is the limit; this case is
  `ComplexAnalytification.ComplexPoints.t2Space`, which `t2Space_of_isSeparated` restates.
-/

@[expose] public noncomputable section

open CategoryTheory
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open ComplexAnalytification

section Compactness

variable {Y : Scheme.{0}}

/-- **The complex points of a proper complex scheme are compact.** -/
theorem compactSpace_of_isProper (y : Y ⟶ Spec (.of ℂ)) [IsProper y] :
    CompactSpace (ComplexPoints y) := by
  have : Subsingleton (ComplexPoints (𝟙 (Spec (.of ℂ)))) := by
    refine ⟨fun p q => ComplexPoints.ext ?_⟩
    simpa only [Category.comp_id] using p.hom_comp.trans q.hom_comp.symm
  have h := ComplexPoints.isProperMap_map (y' := 𝟙 _) y (Category.comp_id y)
  exact ⟨h.isCompact_preimage isCompact_univ⟩

end Compactness

section Separation

variable {Y : Scheme.{0}}

/-- **The complex points of a separated complex scheme are Hausdorff.** -/
theorem t2Space_of_isSeparated (y : Y ⟶ Spec (.of ℂ)) [IsSeparated y] :
    T2Space (ComplexPoints y) := by
  exact ComplexPoints.t2Space y

end Separation

end MathlibExt.AlgebraicGeometry.BettiKunneth
