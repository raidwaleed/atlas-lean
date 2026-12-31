/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Grid.PathRule
meta import MathlibExt.Combinatorics.Grid.PathRule

open MathlibExt Set Relation

-- A constant direction never produces two predecessors. Two opposite directions can.
#guard @decide _ (decidableGridPathRule (A := Unit) 1 (fun _ ↦ (1, 0)) (by intro; decide))
#guard !(@decide _ (decidableGridPathRule (A := Bool) 0
    (fun u ↦ if u ⟨(0, 0), by decide⟩ then (1, 0) else (-1, 0))
    (by intro u; split <;> decide)))
#guard @decide _ (decidableGridPathRule (A := Empty) 0 (fun _ ↦ 0) (by intro; decide))

-- A stopped cell forms a segment of length zero, not an empty component.
example (p : ℤ × ℤ) : ∃ x : ℕ → ℤ × ℤ, {p} = x '' Iic 0 := by
  have h := (grid_path_rule_compactness (A := Unit) 0 (fun _ ↦ 0) (by intro; decide)).2
  simp only [ne_eq, not_true_eq_false, false_and] at h
  have ha : ∀ _ : ℤ × ℤ → Unit, ∀ q, ¬ TransGen (fun _ _ : ℤ × ℤ ↦ False) q q := by
    intro _ q hq
    cases hq <;> contradiction
  have hc : {q | EqvGen (fun _ _ : ℤ × ℤ ↦ False) p q} = {p} := by
    ext q
    exact ⟨fun hq ↦ (EqvGen.eqvGen_le (r' := Eq) (fun _ _ h ↦ h.elim) p q hq).symm,
      fun hq ↦ (mem_singleton_iff.mp hq).symm ▸ EqvGen.refl p⟩
  have hs := (h (by simp) ha).1 (fun _ ↦ ()) p
  rw [hc] at hs
  obtain ⟨n, x, he, _, hx, _⟩ := hs (finite_singleton p)
  have hn : n = 0 := Nat.eq_zero_of_not_pos (fun hn ↦ hx 0 hn)
  exact ⟨x, hn ▸ he⟩
