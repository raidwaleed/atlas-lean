/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



-- Author: @toskua
module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Module.ULift

/-!
# The regular module over an enveloping algebra

The regular action of the enveloping algebra on the original algebra gives a
module in a common universe for the algebra and its base ring.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.AdjacentBar

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]

/-- For a commutative ring k and an associative unital k-algebra A,
put E = A ⊗[k] Aᵐᵒᵖ.
The enveloping algebra is the tensor product with the opposite right
factor. Its multiplication on elementary tensors is
(a ⊗ bᵐᵒᵖ)(c ⊗ dᵐᵒᵖ) = ac ⊗ (db)ᵐᵒᵖ. -/
abbrev EnvelopingAlgebra := A ⊗[k] Aᵐᵒᵖ

/-- For a commutative ring k and an associative unital k-algebra A,
put E = A ⊗[k] Aᵐᵒᵖ.
This is the regular left E-module A, on which `AlgHom.mulLeftRight` acts,
lifted to universe max{u,v}, with (a ⊗ bᵐᵒᵖ) • ULift(x) = ULift(axb). -/
def regularEnvelopingTarget : ModuleCat.{max u v} (EnvelopingAlgebra k A) := by
  let := instModuleTensorProductMop k A
  exact ModuleCat.of (EnvelopingAlgebra k A) (ULift.{max u v} A)

end ModuleCat.Algebra.Hochschild.AdjacentBar
