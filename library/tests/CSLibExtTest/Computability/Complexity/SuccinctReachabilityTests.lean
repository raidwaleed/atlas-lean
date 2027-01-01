/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.SuccinctReachability

/-! Tests for one reachability query about a succinctly presented graph: the graph without edges
and the complete graph on the bitstrings as long as the input. -/

open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.SuccinctReachability

private theorem polyZeros : PolyRaw fun x : List Bool => x.map fun _ => false :=
  PolyRaw.listMap (f := fun _ _ => false) .id (.const _)

-- Without edges, the ones are reachable from the zeros only if there is a single vertex.
example : (fun x : List Bool => x.isEmpty) ∈ PSPACE := by
  refine mem_PSPACE_of_reach (c := fun x => x) (E := fun _ => false) (post := fun p => p.2) .id
    (.const _) polyZeros .snd (fun a => by simp [List.map_const']) fun x b hb => ?_
  rw [Bool.eq_iff_iff, hb]
  constructor
  · intro h
    obtain rfl := List.isEmpty_iff.mp h
    exact .refl
  · intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨_, ⟨-, -, h⟩, -⟩
    · cases x with
      | nil => rfl
      | cons a x => simp [List.replicate_succ] at h
    · cases h

-- In the complete graph the ones are always reachable.
example : (fun _ : List Bool => true) ∈ PSPACE :=
  mem_PSPACE_of_reach (c := fun x => x) (E := fun _ => true) (post := fun p => p.2) .id
    (.const _) polyZeros .snd (fun a => by simp [List.map_const'])
    fun x b hb => (hb.mpr (.single ⟨by simp, by simp, rfl⟩)).symm
