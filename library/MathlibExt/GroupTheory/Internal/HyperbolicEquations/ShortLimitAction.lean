/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LineLimitAction
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.Shortening

/-!
# Finiteness of the family of pieces of a frame and finite generation of its members
-/

@[expose] public section

open Set Filter Metric Topology

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal BestvinaPaulin.Internal

variable {G : Type*} [Group G] {K : Subgroup G}

namespace Frame

-- A frame has finitely many pieces, each finitely generated.
def FinitePieces (B : Frame K) : Prop := B.pieces.Finite ∧ ∀ A ∈ B.pieces, A.FG

end Frame

end MathlibExt.GroupTheory.Shortening.Internal
