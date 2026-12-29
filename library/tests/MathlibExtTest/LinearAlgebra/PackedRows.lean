/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.PackedRows

namespace MathlibExt.LinearAlgebra.PackedElimination

-- The first row has a nonzero constrained entry. The other two carry different output bits.
example : eliminate 1 2 1 (1 <<< 20) [⟨3, 0, 0, 0⟩, ⟨5, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩] =
    some [⟨3, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩] := by decide +kernel

example : (Planes.tile 3 2 ⟨1, 2, 0, 0⟩).get 5 = Scalar.decode 2 := by decide +kernel

-- Constraining the sole measurement and recording no output gives an empty family.
example {V : Type} [AddCommGroup V] [Module Scalar V] (b : Block V)
    (v : V) (hw : b.width = 1) (h : (b.join .empty).Spans [⟨1, 0, 0, 0⟩] v)
    (hb : b.Vanishes v) : v = 0 := by
  apply Block.Spans.nil (b := Block.empty)
  refine eliminate_spans (code := 1 <<< 20) (k := 1) h hb ?_
  rw [hw]
  change eliminate 1 0 1 (1 <<< 20) _ = _
  decide +kernel

end MathlibExt.LinearAlgebra.PackedElimination
