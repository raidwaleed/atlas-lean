/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.JordanHolder
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases

/-!
Tests of the Jordan–Hölder theorem for groups.

* A simple group has the composition series `⊥ ≤ ⊤`, so each of its composition series has length
  `1`.
* For every group the second example checks normality of each term in the next for the weak chains
  `⊥ ≤ ⊤` and `⊥ ≤ ⊤ ≤ ⊤`, which have the lengths `1` and `2`. So normality alone does not determine
  the length; the last quotient of the second chain is trivial and not simple.
-/

open MathlibExt.GroupTheory.AlternatingSpectrumCompositionFactorsKourovka16Problem27Wanted
  (IsCompositionSeries)
open WantedExt.GroupTheory.JordanHolderWanted

-- The composition series of a simple group.
example {G : Type} [Group G] [IsSimpleGroup G] {m : ℕ} {s : Fin (m + 1) → Subgroup G}
    (hs : IsCompositionSeries s) : m = 1 := by
  have h : IsCompositionSeries (![⊥, ⊤] : Fin 2 → Subgroup G) := by
    refine ⟨rfl, rfl, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hn : ((⊥ : Subgroup G).subgroupOf ⊤).Normal := inferInstance
    refine ⟨bot_le, hn, ?_⟩
    have e : (⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf ⊤ ≃* G :=
      (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf ⊤)).trans
        (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
    exact (MulEquiv.isSimpleGroup_congr e).mpr inferInstance
  exact (jordan_holder hs h).1

-- Two weak chains of different lengths, each term normal in the next.
example {G : Type} [Group G] :
    (∀ i : Fin 1, (((![⊥, ⊤] : Fin 2 → Subgroup G) i.castSucc).subgroupOf
      ((![⊥, ⊤] : Fin 2 → Subgroup G) i.succ)).Normal) ∧
    ∀ i : Fin 2, (((![⊥, ⊤, ⊤] : Fin 3 → Subgroup G) i.castSucc).subgroupOf
      ((![⊥, ⊤, ⊤] : Fin 3 → Subgroup G) i.succ)).Normal := by
  constructor
  · intro i
    fin_cases i
    exact (inferInstance : ((⊥ : Subgroup G).subgroupOf ⊤).Normal)
  · intro i
    fin_cases i
    · exact (inferInstance : ((⊥ : Subgroup G).subgroupOf ⊤).Normal)
    · exact (inferInstance : ((⊤ : Subgroup G).subgroupOf ⊤).Normal)
