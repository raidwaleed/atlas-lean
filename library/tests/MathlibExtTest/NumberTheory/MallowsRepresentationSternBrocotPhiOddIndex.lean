/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsRepresentationSternBrocotPhiOddIndex

/-!
# Labels after the first Mallows move
-/

open MetaMathlibExt

variable (α : ℝ) (hα : α ∈ Set.Ioo 0 1) (hirr : Irrational α)

include hα hirr in
example (h : mallowsChoose α ((0, 1), (1, 1)) = .L) :
    sternBrocotPhi (sternBrocotInterval α (mallowsOddIndex (mallowsQ (sternBrocotRep α)) 1)) =
      [(1, 3), (2, 5)] := by
  rw [sternBrocotPhi_oddIndex α hα hirr, mallowsInterval, mallowsInterval, h]
  rfl

include hα hirr in
example (h : mallowsChoose α ((0, 1), (1, 1)) = .M) :
    sternBrocotPhi (sternBrocotInterval α (mallowsOddIndex (mallowsQ (sternBrocotRep α)) 1)) =
      [(4, 7), (3, 5)] := by
  rw [sternBrocotPhi_oddIndex α hα hirr, mallowsInterval, mallowsInterval, h]
  rfl

include hα hirr in
example (h : mallowsChoose α ((0, 1), (1, 1)) = .R) :
    sternBrocotPhi (sternBrocotInterval α (mallowsOddIndex (mallowsQ (sternBrocotRep α)) 1)) =
      [(3, 4), (4, 5)] := by
  rw [sternBrocotPhi_oddIndex α hα hirr, mallowsInterval, mallowsInterval, h]
  rfl
