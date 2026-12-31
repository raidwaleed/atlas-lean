/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetTwoDirMemNP
import CSLibExt.Complexity.NPComplete.TwoDirRecognitionMemNP

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoDir

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and
feasible. -/
private theorem dec_bitEncode (i : TriangleFreeIndependentSetInstance) :
    independentSetTwoDirDec (bitEncode i) = true ↔
      WellFormed i ∧ TriangleFreeIndependentSetFeasible i := by
  simp [independentSetTwoDirDec, bitDecode_bitEncode]

/-- With no edges, every bound `0 < K ≤ n` gives a yes-instance, however large the binary
vertex count `n` is: horizontal unit segments at the distinct heights `0, 1, …, n - 1` form a
2-DIR representation, and all vertices form an independent set. -/
example (n K : ℕ) (hk : 0 < K) (hn : K ≤ n) :
    independentSetTwoDirDec (bitEncode ((n, [], K) : TriangleFreeIndependentSetInstance)) =
      true := by
  have none (u v : Fin n) :
      ¬(Graph ((n, [], K) : TriangleFreeIndependentSetInstance)).Adj u v := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine (dec_bitEncode _).mpr ⟨⟨⟨List.nodup_nil, by simp⟩,
    TwoDirRecognition.isTwoDir_of_gridSegments (fun v => ((0, v.val), (1, v.val)))
      (fun v => ⟨by simp [Prod.lt_iff], Or.inr rfl⟩) fun u v huv => ?_,
    hk, hn⟩, Finset.univ, by simpa using hn, fun u _ v _ _ h => none u v h⟩
  refine iff_of_false (none u v) ?_
  rintro ⟨z, ⟨h₁, h₂⟩, h₃, h₄⟩
  have := (Prod.le_def.mp h₁).2
  have := (Prod.le_def.mp h₂).2
  have := (Prod.le_def.mp h₃).2
  have := (Prod.le_def.mp h₄).2
  exact huv (Fin.ext (by dsimp only at *; omega))

/-- The membership theorem, under its full name. -/
example : independentSetTwoDirDec ∈ Cslib.Complexity.NP :=
  independentSetTwoDir_mem_NP

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoDir
