/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CoprimePitchExponents

/-!
# Test for the indexing of exponents by coprime residues

* For `m = 12` and `n = 7` there is an equivalence from `ZMod 12 × ZMod 7` to `ZMod (7 * 12)` whose
  inverse at the class of `1` has the first coordinate `7`. The proof takes the one of the theorem,
  with `7` as the inverse of `7` modulo `12`.
-/

open MathlibExt.InformationTheory.CoprimeResidues

example : ∃ e : ZMod 12 × ZMod 7 ≃ ZMod (7 * 12), (e.symm ((1 : ℤ) : ZMod (7 * 12))).1 = 7 := by
  obtain ⟨e, -, h⟩ :=
    exists_equiv_sub_mul (m := 12) (n := 7) (by decide) (by decide) (by decide)
  exact ⟨e, (h 7 (by decide) 1).trans (by decide)⟩
