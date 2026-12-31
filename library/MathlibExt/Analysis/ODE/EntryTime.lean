/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Analysis.ODE.BandBarrier
import MathlibExt.Analysis.ODE.BarrierDissipation

/-!
# Entry into an open sublevel set under uniform decrease
-/

open Set
open MathlibExt.Analysis.ODE

namespace MathlibExt

/-- Let `f` be differentiable on the nonnegative half-line, with a right derivative at zero.
Suppose its derivative is at most `-δ` wherever `f ≥ c`, with `δ > 0`. Once `f` is strictly
below `c` it stays there, and it is strictly below `c` at every time greater than
`max 0 ((f 0 - c) / δ)`. -/
public theorem barrier_trapping_and_entry (f : ℝ → ℝ) (c δ : ℝ) (hδ : 0 < δ)
    (hf : DifferentiableOn ℝ f (Ici 0))
    (hdec : ∀ t ∈ Ici (0 : ℝ), c ≤ f t → derivWithin f (Ici 0) t ≤ -δ) :
    (∀ s ∈ Ici (0 : ℝ), f s < c → ∀ t ≥ s, f t < c) ∧
      (∀ t > max 0 ((f 0 - c) / δ), f t < c) := by
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt f (derivWithin f (Ici 0) u) (Ici 0) u :=
    (hf u hu).hasDerivWithinAt
  have trap (s : ℝ) (hs : 0 ≤ s) (hfs : f s < c) (t : ℝ) (hst : s ≤ t) : f t < c := by
    -- Extend only to the left of zero so the strict barrier applies even when `s = 0`.
    let g (u : ℝ) := if 0 ≤ u then f u else f 0 + u • derivWithin f (Ici 0) 0
    have hg (u : ℝ) (hu : 0 ≤ u) : g u = f u := ite_eq_left hu
    rw [← hg t (hs.trans hst)]
    refine BandBarrier.forall_lt_of_deriv_neg_at_max (F := fun _ : Unit => g)
      (F' := fun _ => derivWithin f (Ici 0)) (T₀ := s) (v := c)
      (fun _ _ hu => BarrierDissipation.hasDerivAt_extend hd (hs.trans hu))
      (fun _ => (hg s hs).trans_lt hfs) ?_ t hst ()
    intro _ u hu heq _
    have h0 := hs.trans hu
    exact (hdec u h0 (heq.symm.trans (hg u h0)).le).trans_lt (neg_lt_zero.mpr hδ)
  refine ⟨trap, fun t ht => lt_of_not_ge fun hct => ?_⟩
  obtain ⟨ht₀, htδ⟩ := max_lt_iff.mp ht
  have hdrop := BarrierDissipation.le_sub_of_deriv_le (c := δ) le_rfl ht₀.le hd fun u hu =>
    hdec u hu.1 (le_of_not_gt fun h => hct.not_gt (trap u hu.1 h t hu.2))
  rw [sub_zero, mul_comm] at hdrop
  exact (sub_lt_comm.mp ((div_lt_iff₀ hδ).mp htδ)).not_ge (hct.trans hdrop)

end MathlibExt
