/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.VectorBundleExact

/-!
# Tests for vector bundles in short exact sequences

The kernel of an epimorphism of vector bundles is a vector bundle, and so is the sum of two vector
bundles. The rank of a vector bundle on a nonempty scheme is unique.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles

variable {X : Scheme.{u}} {a b : ℕ}

example {E Q : X.Modules} (p : E ⟶ Q) [Epi p] (hE : IsVectorBundle E a) (hQ : IsVectorBundle Q b) :
    IsVectorBundle (kernel p) (a - b) :=
  .of_X₂_X₃ (S := .mk (kernel.ι p) p (kernel.condition p))
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)
      mono_f := inferInstance
      epi_g := ‹Epi p› } hE hQ

example {E F : X.Modules} (hE : IsVectorBundle E a) (hF : IsVectorBundle F b) :
    IsVectorBundle (E ⊞ F) (a + b) :=
  .of_X₁_X₃ (ShortComplex.Splitting.ofHasBinaryBiproduct E F).shortExact hE hF

example [Nonempty X] {E : X.Modules} (ha : IsVectorBundle E a) (hb : IsVectorBundle E b) : a = b :=
  le_antisymm (hb.rank_le_of_epi (𝟙 E) ha) (ha.rank_le_of_epi (𝟙 E) hb)

end MathlibExt.AlgebraicGeometry.CurveVectorBundles
