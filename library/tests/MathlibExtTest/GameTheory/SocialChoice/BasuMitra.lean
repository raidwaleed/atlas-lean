/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.BasuMitra

/-!
# Test for welfare functions on infinite streams

* On streams of zeros and ones no real-valued function is Paretian and finitely anonymous.
-/

open MathlibExt.GameTheory.SocialChoice

example : ¬ ∃ W : (ℕ → Fin 2) → ℝ, (∀ x y : ℕ → Fin 2, y < x → W y < W x) ∧
    ∀ (x : ℕ → Fin 2) (π : Equiv.Perm ℕ), {t | π t ≠ t}.Finite → W (x ∘ π) = W x :=
  not_exists_representation_of_lt (u := 0) (v := 1) (by decide)
