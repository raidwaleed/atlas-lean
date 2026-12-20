/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianPathCubicBipartitePlanarMemNP
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularMemNP

/-!
# Tests for the cubic bipartite planar Hamiltonian path verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicBipartitePlanar

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open HamiltonianPathCubicBipartitePlanar
open HamiltonianPathUndirected (Graph)
open HamiltonianCircuitRegular (linked linked_iff)

example : hamiltonianPathCubicBipartitePlanarDec ∈ Cslib.Complexity.NP :=
  hamiltonianPathCubicBipartitePlanar_mem_NP

private abbrev cube : HamiltonianPathUndirected.HamiltonianPathUndirectedInstance :=
  (8, [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7),
    (4, 5), (4, 6), (5, 7), (6, 7)])

open Classical in
private theorem cube_regular : (Graph cube).IsRegularOfDegree 3 := by
  have card : ∀ v : Fin 8,
      (Finset.univ.filter fun w : Fin 8 => linked cube.2 v w = true).card = 3 := by decide +kernel
  intro v
  have hv : (Graph cube).neighborFinset v =
      Finset.univ.filter (fun w : Fin 8 => linked cube.2 v w = true) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    exact (linked_iff (i := cube) v w).symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hv]
  exact card v

private abbrev labels : List Row :=
  [(0, 0, 0, 0, 7), (1, 1, 1, 7, 0), (2, 1, 2, 4, 5), (3, 0, 3, 6, 2),
   (4, 1, 4, 1, 6), (5, 0, 7, 2, 1), (6, 0, 5, 3, 4), (7, 1, 6, 5, 3)]

private theorem accepts (p : List ℕ) (r : List Row) :
    verify (bitEncode cube, bitEncode (p, r)) = true ↔ Pass cube p r := by
  obtain ⟨hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.FrameLoop.decode_pair_fields
    (bitDecode_bitEncode (p, r))
  simp [verify, check_iff (bitDecode_bitEncode cube) hp hr]

-- The endpoints 0 and 7 are not adjacent.
example : verify (bitEncode cube,
    bitEncode (([0, 1, 3, 2, 6, 4, 5, 7] : List ℕ), labels)) = true := by
  rw [accepts]
  unfold Pass HamiltonianPathUndirected.WellFormed
  rw [and_iff_right cube_regular]
  decide +kernel

-- The step from 1 to 2 is not an edge.
example : verify (bitEncode cube,
    bitEncode (([0, 1, 2, 3, 6, 4, 5, 7] : List ℕ), labels)) ≠ true := by
  rw [Ne, accepts]
  unfold Pass HamiltonianPathUndirected.WellFormed
  rw [and_iff_right cube_regular]
  decide +kernel

-- Giving vertex 0 the same ranks as vertex 1 invalidates the certificate.
example : compatible cube.2 labels (0, 0, 1, 7, 0) (1, 1, 1, 7, 0) = false := by decide

-- Correct ranks but a monochromatic edge also fail the pair check.
example : compatible cube.2 labels (0, 0, 0, 0, 7) (1, 0, 1, 7, 0) = false := by decide

-- A table missing the last vertex cannot certify the path.
example : verify (bitEncode cube,
    bitEncode (([0, 1, 3, 2, 6, 4, 5, 7] : List ℕ), labels.dropLast)) ≠ true := by
  rw [Ne, accepts]
  unfold Pass HamiltonianPathUndirected.WellFormed
  rw [and_iff_right cube_regular]
  decide +kernel

-- Malformed graph and certificate frames cannot pass.
example : verify ([], []) = false := by decide
example : verify (bitEncode cube, []) = false := by
  simp only [verify, bitDecode_bitEncode]
  rfl

end CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicBipartitePlanar
