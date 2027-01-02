/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.LocalGeneration

/-! # Transport and nonwrapping shifts -/

namespace MathlibExt.GroupTheory.PrefixPerm

example (a u : Equiv.Perm ℕ) (f : ℕ ↪ ℕ) :
    a * Equiv.Perm.viaEmbeddingHom f u * a⁻¹ =
      Equiv.Perm.viaEmbeddingHom (f.trans a.toEmbedding) u :=
  transport (fun _ ↦ rfl) u

example (s : ℕ → ℕ ↪ ℕ) (p : Equiv.Perm ℕ)
    (step : ∀ i < 1506, ∀ x, p (s i x) = s (i + 1) x) (x : ℕ) :
    (p ^ 1505) (s 1 x) = s 1506 x :=
  shift_pow step 1 1505 le_rfl x

end MathlibExt.GroupTheory.PrefixPerm
