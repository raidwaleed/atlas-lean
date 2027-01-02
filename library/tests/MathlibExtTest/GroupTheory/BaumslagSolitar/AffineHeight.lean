/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BaumslagSolitar.AffineHeight
import Mathlib.Tactic.NormNum

/-! # Checks for the affine right action and height -/

open MetaMathlibExt MetaMathlibExt.BaumslagSolitar
open MetaMathlibExt.BaumslagSolitar.AffineHeight

-- The images of zero distinguish right composition from left composition, and 3/2 from 2/3.
example : ∃ (h : BaumslagSolitar 2 3 → ℤ) (T : BaumslagSolitar 2 3 → Equiv.Perm ℝ),
    IsAffinePair h T ∧ T (of 2 3 0 * (of 2 3 1)⁻¹) 0 = 3 / 2 ∧
      T ((of 2 3 1)⁻¹ * of 2 3 0) 0 = 1 ∧ T (of 2 3 1) 3 = 2 := by
  obtain ⟨⟨h, T⟩, hp, _⟩ := existsUnique_pair 2 3
  change IsAffinePair h T at hp
  refine ⟨h, T, hp, ?_⟩
  have ht := hp.stable_letter.2
  obtain ⟨_, _, _, _, _, hm, ha, hb⟩ := hp
  rw [hm, hm, hb, ha, ha, hb, ht]
  norm_num

-- The word b a⁻¹ b⁻¹ b has height one even though its middle letters need not commute.
example {m n : ℕ+} {h : BaumslagSolitar m n → ℤ} {T : BaumslagSolitar m n → Equiv.Perm ℝ}
    (hp : IsAffinePair h T) :
    let g := (generators m n).wordProd [(true, true), (false, false), (true, false), (true, true)]
    h g = 1 ∧ ∀ x, T g x = ((n : ℕ) : ℝ) / (m : ℕ) * x + T g 0 := by
  intro g
  have hg : h g = 1 := by
    rw [hp.height_word g [(true, true), (false, false), (true, false), (true, true)] rfl]
    decide
  exact ⟨hg, fun x => by rw [hp.affine, hg, zpow_one]⟩

-- For equal parameters b acts trivially but has nonzero height.
example {m : ℕ+} {h : BaumslagSolitar m m → ℤ} {T : BaumslagSolitar m m → Equiv.Perm ℝ}
    (hp : IsAffinePair h T) : h (of m m 1)⁻¹ = 1 ∧ T (of m m 1)⁻¹ = 1 := by
  refine ⟨hp.equal_parameters.1, Equiv.Perm.ext fun x => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hb⟩ := hp
  rw [hb, div_self (Nat.cast_ne_zero.mpr m.ne_zero), one_mul, Equiv.Perm.one_apply]
