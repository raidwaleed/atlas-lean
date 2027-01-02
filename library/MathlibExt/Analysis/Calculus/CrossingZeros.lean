/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import Mathlib.Topology.Order.Compact

/-!
# Uniqueness of a zero from the direction of crossing

`MathlibExt.subsingleton_zeros_of_uniform_derivative_sign` only requires derivatives at zeros.
-/

open Set Filter

namespace MathlibExt

open Analysis.Calculus

/-- **Uniqueness of a zero for crossings in one direction.** Let $f : \mathbb{R} \to \mathbb{R}$
be continuous on a real interval $I$. If $f$ has a strictly negative derivative at every zero in
$I$, or a strictly positive derivative at every zero in $I$, then it has at most one zero in $I$.
The derivative at a zero is two-sided, even at an endpoint. No differentiability is required
away from the zeros. -/
public theorem subsingleton_zeros_of_uniform_derivative_sign (I : Set ℝ) (f : ℝ → ℝ)
    (hI : I.OrdConnected) (hf : ContinuousOn f I)
    (hs : (∀ x ∈ I, f x = 0 → ∃ d : ℝ, HasDerivAt f d x ∧ d < 0) ∨
      (∀ x ∈ I, f x = 0 → ∃ d : ℝ, HasDerivAt f d x ∧ 0 < d)) :
    (I ∩ {x | f x = 0}).Subsingleton := by
  have down (g : ℝ → ℝ) (hg : ContinuousOn g I)
      (hneg : ∀ x ∈ I, g x = 0 → ∃ d : ℝ, HasDerivAt g d x ∧ d < 0) :
      (I ∩ {x | g x = 0}).Subsingleton := by
    by_contra h
    obtain ⟨a, ⟨ha, ha0⟩, b, ⟨hb, hb0⟩, hab⟩ := (not_subsingleton_iff.mp h).exists_lt
    obtain ⟨u, hu, hu0⟩ := hneg a ha ha0
    have hright := (eventually_lt_of_hasDerivAt_neg hu hu0).1
    obtain ⟨c, hca, hac, hcb⟩ := (hright.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hab))).exists
    have hc0 : g c < 0 := hca.trans_eq ha0
    -- Take the first zero on the closed interval from c to b.
    have hsub : Icc c b ⊆ I := (Icc_subset_Icc_left hac.le).trans (hI.out ha hb)
    have hcont := hg.mono hsub
    have hcompact : IsCompact (Icc c b ∩ g ⁻¹' {0}) :=
      isCompact_Icc.of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨r, ⟨hr, hr0⟩, hmin⟩ := hcompact.exists_isLeast ⟨b, right_mem_Icc.mpr hcb.le, hb0⟩
    have hcr : c < r := hr.1.lt_of_ne fun e => hc0.ne ((congrArg g e).trans hr0)
    -- Just to the left of r the value is positive, forcing an earlier zero.
    obtain ⟨v, hv, hv0⟩ := hneg r (hsub hr) hr0
    have hleft := (eventually_lt_of_hasDerivAt_neg hv hv0).2
    obtain ⟨d, hrd, hcd, hdr⟩ := (hleft.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT hcr))).exists
    have hd0 : 0 < g d := lt_of_eq_of_lt (Eq.symm hr0) hrd
    have hsub' : Icc c d ⊆ Icc c b := Icc_subset_Icc_right (hdr.le.trans hr.2)
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hcd.le (hcont.mono hsub')
      (show 0 ∈ Icc (g c) (g d) from ⟨hc0.le, hd0.le⟩)
    exact (hx.2.trans_lt hdr).not_ge (hmin ⟨hsub' hx, hx0⟩)
  rcases hs with hn | hp
  · exact down f hf hn
  · have hn : ∀ x ∈ I, (-f) x = 0 → ∃ d : ℝ, HasDerivAt (-f) d x ∧ d < 0 := by
      intro x hx hx0
      obtain ⟨d, hd, hd0⟩ := hp x hx (neg_eq_zero.mp hx0)
      exact ⟨-d, hd.neg, neg_lt_zero.mpr hd0⟩
    simpa only [Pi.neg_apply, neg_eq_zero] using down (-f) hf.neg hn

end MathlibExt
