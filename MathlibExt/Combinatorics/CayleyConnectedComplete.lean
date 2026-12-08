/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Cayley graph connected iff generators generate the group

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.Combinatorics.CayleyConnected` — `mulCayley_connected_iff_closure_eq_top`
(manifest `manifests/problems/mulCayley_connected_iff_closure_eq_top.toml`, rev 1,
submitter Kim Morrison, status archived) — distributed under the Apache License,
Version 2.0. lean-eval ships no `NOTICE` file. Changes made: proved the theorem and
placed the declarations in the `MathlibExt.Combinatorics.CayleyConnectedWanted`
namespace. Mathematical statements are unchanged. Source: A. Cayley, On the theory
of groups, as depending on the symbolic equation θ^n = 1, 1878.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Group.Subgroup.Lattice

namespace MathlibExt.Combinatorics.CayleyConnectedWanted
namespace Combinatorics

/-!
A Cayley graph is connected if and only if its generators generate the group.

The Cayley graph of a group `G` with generators `S` has vertex set `G` and an edge between
`x` and `y` whenever `x * g = y` for some `g ∈ S`. This theorem characterises connectivity:
the Cayley graph is connected if and only if `S` generates `G` as a group. The forward
direction constructs a path from `1` to any `g ∈ G` via the generators; the reverse shows
that any path in the graph corresponds to a product of generators.

This is a foundational result in geometric group theory, connecting algebraic generation
to graph-theoretic connectivity.
-/

private lemma inv_mul_mem_closure_of_walk {G : Type*} [Group G] {S : Set G} :
    ∀ {u v : G}, (SimpleGraph.mulCayley S).Walk u v → u⁻¹ * v ∈ Subgroup.closure S
  | u, _, .nil => by
    rw [inv_mul_cancel]
    exact (Subgroup.closure S).one_mem
  | u, v, .cons (v := w) hadj p => by
    have hstep : u⁻¹ * w ∈ Subgroup.closure S := by
      rw [SimpleGraph.mulCayley_adj'] at hadj
      obtain ⟨_, g, hg, hEq | hEq⟩ := hadj
      · have hgw : u⁻¹ * w = g := by rw [← hEq, inv_mul_cancel_left]
        rw [hgw]
        exact Subgroup.subset_closure hg
      · have hgw : u⁻¹ * w = g⁻¹ := by rw [hEq, mul_inv_rev, inv_mul_cancel_right]
        rw [hgw]
        exact (Subgroup.closure S).inv_mem (Subgroup.subset_closure hg)
    have hrest := inv_mul_mem_closure_of_walk p
    have hmul : u⁻¹ * v = (u⁻¹ * w) * (w⁻¹ * v) := by
      rw [mul_assoc, ← mul_assoc w, mul_inv_cancel, one_mul]
    rw [hmul]
    exact (Subgroup.closure S).mul_mem hstep hrest

private lemma reachable_mul_of_mem_closure {G : Type*} [Group G] {S : Set G}
    {x : G} (hx : x ∈ Subgroup.closure S) :
    ∀ u : G, (SimpleGraph.mulCayley S).Reachable u (u * x) := by
  induction hx using Subgroup.closure_induction with
  | mem g hg =>
    intro u
    by_cases h1 : g = 1
    · subst h1
      simp
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.mulCayley_adj']
      refine ⟨fun h => h1 (mul_left_cancel (a := u) (by simpa using h.symm)), g, hg, Or.inl rfl⟩
  | one =>
    intro u
    simp
  | mul x y _ _ ihx ihy =>
    intro u
    rw [← mul_assoc]
    exact (ihx u).trans (ihy (u * x))
  | inv x _ ihx =>
    intro u
    have h := ihx (u * x⁻¹)
    rw [inv_mul_cancel_right] at h
    exact h.symm

@[expose] public section

set_option linter.dupNamespace false in
public theorem mulCayley_connected_iff_closure_eq_top
    {G : Type*} [Group G]
    (S : Set G) :
    (SimpleGraph.mulCayley S).Connected ↔ Subgroup.closure S = ⊤ := by
  constructor
  · intro hconn
    rw [eq_top_iff]
    intro x _
    obtain ⟨p⟩ := hconn.preconnected 1 x
    have h := inv_mul_mem_closure_of_walk p
    simpa using h
  · intro hgen
    refine ⟨fun u v => ?_⟩
    have hmem : u⁻¹ * v ∈ Subgroup.closure S := by
      rw [hgen]
      trivial
    have h := reachable_mul_of_mem_closure hmem u
    simpa using h

end

end Combinatorics

end MathlibExt.Combinatorics.CayleyConnectedWanted
