/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.CubicPorts
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the triangle and port expansion

Label the edges of the complete graph on four vertices, with the last edge reversed.
-/

open SimpleGraph Sum

private def ends (i : Fin 6 × Bool) : Fin 4 :=
  if i.2 then ![1, 2, 3, 2, 3, 2] i.1 else ![0, 0, 0, 1, 1, 3] i.1

-- The port for 01 meets a corner over 0 and one over 1, but neither its own corner
-- nor the far corner of 02. The two corners over 0 are adjacent.
example : (portExpansion ends).Adj (inl 0) (inr (1, false)) ∧
    (portExpansion ends).Adj (inl 0) (inr (3, false)) ∧
    ¬(portExpansion ends).Adj (inl 0) (inr (0, true)) ∧
    ¬(portExpansion ends).Adj (inl 0) (inr (1, true)) ∧
    (portExpansion ends).Adj (inr (0, false)) (inr (1, false)) := by
  simp [portExpansion, fromRel_adj, ends]

example : (portExpansion ends).IsHamiltonian := by
  have hd : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
    intro v
    simp
  apply (PortExpansion.hamiltonian_iff (G := ⊤) (p := ends) hd
    (by decide) (by decide) (by decide)).mpr
  exact isHamiltonian_top (by decide)
