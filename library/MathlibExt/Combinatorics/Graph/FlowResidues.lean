/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.GroupFlowReorientation
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic

/-!
# Modular reduction of an integer flow
-/

namespace SimpleGraph.EdgeIndexedMultigraph.EdgeOrientation

variable {V E : Type*} [Fintype E] [DecidableEq V] {G : EdgeIndexedMultigraph V E}
    {o : EdgeOrientation G} {f : E → ℤ} {m : ℕ}

private lemma reduce_of_bounds (hf : o.IsGroupFlow f)
    (hb : ∀ e, 0 < (f e).natAbs ∧ (f e).natAbs < m) :
    o.IsNowhereZeroFlow (fun e => (f e : ZMod m)) := by
  constructor
  · intro v
    rw [← Int.cast_sum, ← Int.cast_sum, hf v]
  · intro e he
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (f e) m).mp he
    exact (hb e).2.not_ge (by
      simpa using Int.natAbs_le_of_dvd_ne_zero hd (Int.natAbs_pos.mp (hb e).1))

/-- **Modular reduction of a bounded integer flow.** On a finite loopless multigraph, let
$f$ be an integer flow for a fixed orientation and $m$ a positive integer. If every labelled
edge satisfies $0 < |f(e)| < m$, then reducing the labels modulo $m$ gives a nowhere-zero
flow on that same orientation. Parallel edges retain separate labels.

Only the edge set needs to be finite for the sums. Positivity of the modulus is also
unnecessary for the implication, since at zero the bounds force the edge set to be empty.

Source: R. Diestel, *Graph Theory*, 6th ed. (2025), §6.3, the text before Theorem 6.3.3
(not read; unverified), for the statement.

Source: [The Mathlib Community, *Mathlib* (Mathlib/Data/ZMod/Basic.lean,
ZMod.intCast_zmod_eq_zero_iff_dvd)][mathlib-v4-36-0], for the kernel of reduction. -/
public theorem IsGroupFlow.isNowhereZeroFlow_zmod [_hV : Finite V] (hf : o.IsGroupFlow f)
    (_hm : 0 < m) (hb : ∀ e, 0 < (f e).natAbs ∧ (f e).natAbs < m) :
    o.IsNowhereZeroFlow (fun e => (f e : ZMod m)) :=
  reduce_of_bounds hf hb

end SimpleGraph.EdgeIndexedMultigraph.EdgeOrientation
