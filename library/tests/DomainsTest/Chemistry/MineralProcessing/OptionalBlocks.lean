/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.MineralProcessing.OptionalBlocks
import Mathlib.Tactic.NormNum

/-! # Optional extraction with omissions and with a required second start -/

open Domains.Chemistry.MineralProcessing.OptionalBlocks

-- Zero capacities allow the empty plan when the supplied predicate allows it.
example (P : Plan → Prop) (hp : P (fun _ => none)) :
    (fun _ _ => 0) ∈ rows (fun _ => 1) (fun _ => 0) P := by
  have h := encode_bijOn (fun _ => 1) (fun _ => 0) P (by simp) (by simp)
  have ha : (fun _ => none) ∈ plans (fun _ => 1) (fun _ => 0) P := by
    simp [plans, hp]
  exact h.1.mapsTo ha

-- A predicate requiring B makes A mandatory, with its start a unit earlier.
example {b : Rows} (hb : b ∈ rows (fun _ => 1) (fun _ => 2) (fun a => a 1 = some 1)) :
    selected b 0 ∧ b 0 1 = 0 := by
  obtain ⟨_, _, _, order, starts⟩ := encode_bijOn (fun _ => 1) (fun _ => 2)
    (fun a => a 1 = some 1) (by simp) (by norm_num)
  have hB : b 1 1 = 1 := (starts b hb.1 1).2 1 hb.2.2.2
  have hs : selected b 1 := by rw [selected, hb.2.1.1, hB, zero_add]
  obtain ⟨ha, ht⟩ := (order b hb.1).mp hb.2.1 hs
  exact ⟨ha, by omega⟩
