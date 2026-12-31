/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Generators

/-! # Generation of a swap with a one-bit endpoint and a long endpoint -/

namespace MathlibExt.GroupTheory.PrefixPerm

attribute [local instance] commutatorElement

example : ∃ s ∈ groupV, ∃ t ∈ groupV,
    Trades (put [false]) (put [true, false, true, false]) ⁅s, t⁆ := by
  have d := other_bit Bool.false_ne_true [] [false, true, false]
  obtain ⟨a, h⟩ := trade_exists (put_inj _) (put_inj _) d
  obtain ⟨s, hs, t, ht, rfl⟩ := swap_commutator (a := a) ⟨_, _, d, h⟩
  exact ⟨s, hs, t, ht, h⟩

example (a : Equiv.Perm ℕ) (ha : a ∈ groupV) :
    ∃ g : ℕ → Equiv.Perm ℕ, (∀ i, Function.Involutive (g i)) ∧
      a ∈ Subgroup.closure (g '' Set.Iio 225) := by
  obtain ⟨g, _, hi, hg⟩ := generators
  exact ⟨g, hi, hg.symm ▸ ha⟩

end MathlibExt.GroupTheory.PrefixPerm
