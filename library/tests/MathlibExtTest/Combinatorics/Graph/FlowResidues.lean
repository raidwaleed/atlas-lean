/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.FlowResidues
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open SimpleGraph EdgeIndexedMultigraph

-- Three parallel edges have signed labels 4, -2, -2 in one fixed direction.
private def parallel : EdgeIndexedMultigraph Bool (Fin 3) where
  ends _ := s(true, false)
  loopless _ v := by cases v <;> decide

private def orientation : parallel.EdgeOrientation where
  tail _ := true
  head _ := false
  ends_eq _ := rfl

private def label (e : Fin 3) : ℤ := if e = 0 then 4 else -2

example : orientation.IsNowhereZeroFlow (fun e => (label e : ZMod 5)) := by
  have hf : orientation.IsGroupFlow label := by
    intro v
    cases v <;> norm_num [orientation, Finset.sum_filter, Fin.sum_univ_three, label]
  exact hf.isNowhereZeroFlow_zmod (by decide) (by decide)

-- Allowing equality at the upper bound can lose a label.
example : ¬orientation.IsNowhereZeroFlow (fun e => (label e : ZMod 4)) := by
  intro h
  exact h.2 0 (by decide)

-- At modulus one the bounds hold on an edgeless graph.
example {G : EdgeIndexedMultigraph Bool Empty} (o : G.EdgeOrientation) (f : Empty → ℤ) :
    o.IsNowhereZeroFlow (fun e => (f e : ZMod 1)) := by
  have hf : o.IsGroupFlow f := by intro v; simp
  exact hf.isNowhereZeroFlow_zmod (by decide) (fun e => nomatch e)
