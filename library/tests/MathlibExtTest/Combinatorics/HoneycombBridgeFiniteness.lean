/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HoneycombBridgeFiniteness

open Combinatorics.HoneycombBridge

-- At height one the corridor has width zero. No mass hypothesis is needed.
example : Summable (fun p : ConfinedBridgePath 1 ↦ lengthWeight p.val / corridorMass 1) :=
  (finite_bridge_sums 1 le_rfl).2.2.2.2.2

example (h : ℕ) : Summable (fun p : BridgePath (h + 1) ↦
    (p.vertices.length : ℝ) * criticalActivity ^ p.vertices.length) :=
  (finite_bridge_sums (h + 1) (Nat.succ_pos _)).2.1
