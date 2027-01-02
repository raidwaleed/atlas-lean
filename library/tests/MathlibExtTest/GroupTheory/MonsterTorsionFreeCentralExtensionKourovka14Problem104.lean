/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104

/-! # Regression for `IsMonsterFirstKind` without a periodicity hypothesis -/

namespace MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104Wanted

example : ¬ monsterHasTorsionFreeCyclicCentralExtension :=
  monsterHasTorsionFreeCyclicCentralExtension_refuted

example : ¬ ∀ (M : Type) [Group M], IsMonsterFirstKind M →
    ∃ (E : Type) (_ : Group E) (C : Subgroup E), (∀ x : E, x ≠ 1 → ¬ IsOfFinOrder x) ∧
      C ≤ Subgroup.center E ∧ IsCyclic C ∧ ∃ _ : C.Normal, Nonempty (E ⧸ C ≃* M) :=
  monsterHasTorsionFreeCyclicCentralExtension_refuted

end MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104Wanted
