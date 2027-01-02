/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Flat.ProductFields

open ProductFields

-- The empty product is the zero ring.
example : IsAbsolutelyFlat (Empty → ℚ) := every_module_flat (fun _ => ℚ)

-- No finite generation or universe restriction on a module over an infinite product.
example (M : Type 1) [AddCommGroup M] [Module (ℕ → ℚ) M] : Module.Flat (ℕ → ℚ) M := by
  have : IsAbsolutelyFlat (ℕ → ℚ) := every_module_flat (fun _ => ℚ)
  exact IsAbsolutelyFlat.flat M

-- The fields need not be the same, or live in the universe of the index type.
example (K : ℕ → Type 1) [∀ i, Field (K i)] : IsAbsolutelyFlat (∀ i, K i) :=
  every_module_flat K
