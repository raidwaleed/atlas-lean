/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PlanarFanBoundary

/-!
# Boundary order tests
-/

open SimpleGraph PlanarFan MetaMathlibExt.FiveColor Finset

-- With just two marks, either endpoint is free, even if they are adjacent.
example {V : Type*} [DecidableEq V] (G : SimpleGraph V) (q : V → ℕ) (a b : V) :
    Free G {a, b} q a := by
  intro c d hc hd e cd ad
  simp only [mem_insert, mem_singleton] at hc hd
  exact (cd ((hc.resolve_left e.ne.symm).trans (hd.resolve_left ad.symm).symm)).elim

-- A nonempty boundary makes progress without a degree hypothesis.
example {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : Drawing G} {S F : Finset V}
    {L : V → V → Bool} {q : V → ℕ} (h : Boundary D S F L q) (hf : F.Nonempty) :
    ∃ T F' L' q', T ⊂ S ∧ Boundary D T F' L' q' := by
  obtain ⟨v, hv, e⟩ := h.exists_free hf
  obtain ⟨F', L', q', h', -⟩ := h.erase_free hv e
  exact ⟨_, _, _, _, erase_ssubset (h.sub hv), h'⟩
