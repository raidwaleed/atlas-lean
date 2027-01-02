/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.Matching.ObviouslyStrategyProofMatching

/-!
# Tests of obvious strategy-proofness

A mechanism that never queries a man is obviously strategy-proof for him; a mechanism is
obviously strategy-proof exactly when it is so for every man; and the rule an obviously
strategy-proof mechanism implements is OSP-implementable.
-/

open WantedExt.GameTheory.ObviouslyStrategyProofMatchingWanted

variable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]

-- A man who is queried at no node has no obvious manipulation.
example (I : Mechanism M W) (m : M) (hm : ∀ n h, I.Q ⟨n, h⟩ ≠ m) :
    (obviouslyStrategyProofPredicates M W).IsOSPFor I m :=
  ((obviouslyStrategyProofPredicates M W).ospFor_iff I m).2
    fun n h hq => absurd hq (hm n h)

-- A mechanism is obviously strategy-proof exactly when it is so for every man.
example (I : Mechanism M W) :
    (obviouslyStrategyProofPredicates M W).IsOSP I ↔
      ∀ m, (obviouslyStrategyProofPredicates M W).IsOSPFor I m :=
  (obviouslyStrategyProofPredicates M W).osp_iff I

-- The rule an obviously strategy-proof mechanism implements is OSP-implementable.
example (I : Mechanism M W) (hI : (obviouslyStrategyProofPredicates M W).IsOSP I) :
    (obviouslyStrategyProofPredicates M W).IsOSPImplementable (ImplementedRule I) :=
  ((obviouslyStrategyProofPredicates M W).impl_iff _).2 ⟨I, hI, rfl⟩
