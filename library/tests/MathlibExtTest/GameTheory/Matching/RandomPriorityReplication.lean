/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.RandomPriorityReplication
import Mathlib.Tactic.NormNum

/-!
# Tests for random priority and the probabilistic serial mechanism in large replications

Two agent types rank two object types in opposite ways. In the `q`-fold replication there are `2 q`
agents of each type and `q` copies of each object type. In each priority order exactly `2 q` of the
`4 q` agents get no object. Under probabilistic serial each agent eats its favourite real type for
half a unit of time and then `none` for the remaining half.

* For all large `q`, the shares of every agent in each of the two real object types differ by less
  than `1 / 10` between the two mechanisms.
-/

namespace MathlibExtTest.GameTheory.Matching.RandomPriorityReplication

open MathlibExt.GameTheory.Matching.RandomPriorityReplication Filter
open MathlibExt.GameTheory.Matching.ProbabilisticSerial MathlibExt.Order

-- The type `true` prefers `true` to `false`, and the type `false` prefers `false` to `true`.
def pref (θ : Bool) : StrictTotalOrder Bool where
  lt a b := a = θ ∧ b ≠ θ
  irrefl a h := h.2 h.1
  trans h1 h2 := ⟨h1.1, h2.2⟩
  total := by cases θ <;> decide

example : ∀ᶠ q : ℕ+ in atTop, ∀ (i : Agents (fun _ : Bool => 2) q) (a : Bool),
    |randomPriority (economy (fun _ => 2) (fun _ : Bool => 1) q)
        (fun i => withNone (pref i.1)) i (some a) -
      probabilisticSerial (economy (fun _ => 2) (fun _ : Bool => 1) q)
        (fun i => withNone (pref i.1)) i (some a)| < 1 / 10 := by
  have h := (tendsto_iSup_abs_sub pref (fun _ => 2) fun _ => 1).2
  filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 / 10 by norm_num)] with q hq i a
  exact (le_ciSup ((Set.finite_range fun x : Agents (fun _ : Bool => 2) q × Bool =>
    |randomPriority (economy (fun _ => 2) (fun _ : Bool => 1) q)
        (fun i => withNone (pref i.1)) x.1 (some x.2) -
      probabilisticSerial (economy (fun _ => 2) (fun _ : Bool => 1) q)
        (fun i => withNone (pref i.1)) x.1 (some x.2)|).bddAbove) (i, a)).trans_lt hq

end MathlibExtTest.GameTheory.Matching.RandomPriorityReplication
