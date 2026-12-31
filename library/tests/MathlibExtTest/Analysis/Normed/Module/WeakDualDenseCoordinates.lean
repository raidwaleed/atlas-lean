/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.Module.WeakDualDenseCoordinates

/-! # Tests for ambient weak-star subsequence extraction -/

open Filter Set
open scoped Topology

-- The extracted limit lies in the original subset and is a limit in the ambient weak dual.
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set (WeakDual ℝ E)) (hb : Bornology.IsBounded K) (hc : IsClosed K)
    (x : ℕ → E) (hx : DenseRange x) (f : ℕ → K) :
    ∃ g ∈ K, ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ n, Tendsto (fun k ↦ (f (s k)).1 (x n)) atTop (𝓝 (g (x n)))) ∧
      Tendsto (fun k ↦ (f (s k)).1) atTop (𝓝 g) := by
  obtain ⟨g, s, hs, hcoords, hg⟩ :=
    WeakDual.exists_subseq_tendsto_eval_denseSeq_of_isBounded_of_isClosed hb hc hx f
  exact ⟨g.1, g.2, s, hs, hcoords, continuous_subtype_val.continuousAt.tendsto.comp hg⟩

-- A bound only on a tail of the filter still gives the actual limit in the closure.
example {I X E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter X} [l.NeBot] (K : Set (WeakDual ℝ E)) (hb : Bornology.IsBounded K)
    (x : I → E) (hx : DenseRange x) (f : X → WeakDual ℝ E) (hf : ∀ᶠ a in l, f a ∈ K)
    (z : I → ℝ) (hz : ∀ i, Tendsto (fun a ↦ f a (x i)) l (𝓝 (z i))) :
    ∃ u ∈ closure K, Tendsto f l (𝓝 u) ∧ ∀ i, u (x i) = z i := by
  obtain ⟨u, hu, _⟩ :=
    WeakDual.existsUnique_weakStarLimit_of_tendsto_denseRange_of_isBounded hb hx hf hz
  exact ⟨u.1, u.2, hu.1, hu.2⟩

-- Dense coordinates determine convergence at arbitrary primal vectors, not just the dense set.
example {I X E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter X} {K : Set (WeakDual ℝ E)} (hK : IsCompact K)
    (x : I → E) (hx : DenseRange x) (f : X → K) (g : K)
    (h : ∀ i, Tendsto (fun a ↦ (f a).1 (x i)) l (𝓝 (g.1 (x i)))) (y : E) :
    Tendsto (fun a ↦ (f a).1 y) l (𝓝 (g.1 y)) := by
  have ht := (WeakDual.tendsto_iff_tendsto_eval_denseRange_of_isCompact hK hx f g).mpr h
  exact ((WeakDual.eval_continuous y).comp continuous_subtype_val).continuousAt.tendsto.comp ht
