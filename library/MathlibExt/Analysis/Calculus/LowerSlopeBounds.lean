/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Mean value inequality with one-sided lower derivatives -/

namespace MathlibExt

open Filter Set Topology

-- Passing to frequent bounds avoids any finiteness assumption on the lower limit.
private theorem frequent_right_slope {f : ℝ → ℝ} {t K : ℝ}
    (h : liminf (fun u ↦ ((f (t + u) - f t) / u : ℝ) : ℝ → EReal) (𝓝[>] 0) ≤ K) :
    ∀ r > K, ∃ᶠ z in 𝓝[>] t, slope f t z < r := by
  intro r hr
  have hshift : Tendsto (fun u : ℝ ↦ t + u) (𝓝[>] 0) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : ContinuousWithinAt (fun u : ℝ ↦ t + u) (Ioi 0) 0 :=
        (continuous_const.add continuous_id).continuousWithinAt
      simpa only [add_zero] using ht.tendsto
    · exact eventually_mem_nhdsWithin.mono fun _ hu ↦ lt_add_of_pos_right t hu
  apply hshift.frequently
  simpa only [slope_def_field, add_sub_cancel_left, EReal.coe_lt_coe_iff] using
    frequently_lt_of_liminf_lt (h := h.trans_lt (EReal.coe_lt_coe hr))

-- Mathlib's non-strict comparison applies the affine barrier with slope K + ε and takes ε ↓ 0.
private theorem endpoint_of_frequent_right {a b K : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Ico a b, ∀ r > K, ∃ᶠ z in 𝓝[>] t, slope f t z < r) :
    f b - f a ≤ K * (b - a) := by
  let B (t : ℝ) := f a + K * (t - a)
  have hB (t : ℝ) : HasDerivAt B K t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const a).const_mul K).const_add (f a)
  exact sub_le_iff_le_add'.mpr <| image_le_of_liminf_slope_right_le_deriv_boundary
    (B := B) (B' := fun _ ↦ K) hf (by simp [B]) (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) h (right_mem_Icc.mpr hab.le)

/-- Let `a < b` and `K` be real and `f` continuous on `[a,b]`. Then `f b - f a ≤ K * (b - a)`
if the lower limit as `h ↓ 0` of `(f (t + h) - f t) / h` is at most `K` throughout `[a,b)`,
or if that of `(f t - f (t - h)) / h` is at most `K` throughout `(a,b]`. These limits may be
`-∞`. Either bound on the corresponding upper limit or on an existing one-sided derivative
also suffices, with the same half-open interval. No differentiability is needed for the limit
bounds. -/
public theorem endpoint_le_of_one_sided_liminf (a b K : ℝ) (f : ℝ → ℝ)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    let R := fun t h ↦ (f (t + h) - f t) / h
    let L := fun t h ↦ (f t - f (t - h)) / h
    ((∀ t ∈ Ico a b, liminf (fun h ↦ (R t h : EReal)) (𝓝[>] 0) ≤ K) ∨
     (∀ t ∈ Ioc a b, liminf (fun h ↦ (L t h : EReal)) (𝓝[>] 0) ≤ K) ∨
     (∀ t ∈ Ico a b, limsup (fun h ↦ (R t h : EReal)) (𝓝[>] 0) ≤ K) ∨
     (∀ t ∈ Ioc a b, limsup (fun h ↦ (L t h : EReal)) (𝓝[>] 0) ≤ K) ∨
     (∀ t ∈ Ico a b, ∃ d ≤ K, HasDerivWithinAt f d (Ici t) t) ∨
     (∀ t ∈ Ioc a b, ∃ d ≤ K, HasDerivWithinAt f d (Iic t) t)) →
      f b - f a ≤ K * (b - a) := by
  intro R L h
  -- Reflection exchanges the two half-open intervals and preserves the signed slopes.
  let g (u : ℝ) := -f (-u)
  have hmap : MapsTo (fun u : ℝ ↦ -u) (Icc (-b) (-a)) (Icc a b) :=
    fun _ hu ↦ ⟨le_neg.mp hu.2, neg_le.mp hu.1⟩
  have hg : ContinuousOn g (Icc (-b) (-a)) := (hf.comp continuous_neg.continuousOn hmap).neg
  have hneg {u : ℝ} (hu : u ∈ Ico (-b) (-a)) : -u ∈ Ioc a b :=
    ⟨lt_neg.mp hu.2, neg_le.mp hu.1⟩
  have left (hs : ∀ u ∈ Ico (-b) (-a), ∀ r > K, ∃ᶠ z in 𝓝[>] u, slope g u z < r) :
      f b - f a ≤ K * (b - a) := by
    simpa only [g, neg_neg, neg_sub_neg] using endpoint_of_frequent_right (neg_lt_neg hab) hg hs
  have right_lower (hr : ∀ t ∈ Ico a b, liminf (fun h ↦ (R t h : EReal)) (𝓝[>] 0) ≤ K) :
      f b - f a ≤ K * (b - a) :=
    endpoint_of_frequent_right hab hf fun t ht ↦ frequent_right_slope (hr t ht)
  have left_lower (hl : ∀ t ∈ Ioc a b, liminf (fun h ↦ (L t h : EReal)) (𝓝[>] 0) ≤ K) :
      f b - f a ≤ K * (b - a) := by
    refine left fun u hu ↦ frequent_right_slope ?_
    simpa only [g, neg_sub_neg, neg_add, ← sub_eq_add_neg, L] using hl (-u) (hneg hu)
  rcases h with h | h | h | h | h | h
  · exact right_lower h
  · exact left_lower h
  · exact right_lower fun t ht ↦ le_trans liminf_le_limsup (h t ht)
  · exact left_lower fun t ht ↦ le_trans liminf_le_limsup (h t ht)
  · refine endpoint_of_frequent_right hab hf fun t ht r hr ↦ ?_
    obtain ⟨d, hd, hd'⟩ := h t ht
    exact hd'.liminf_right_slope_le (hd.trans_lt hr)
  · refine left fun u hu r hr ↦ ?_
    obtain ⟨d, hd, hd'⟩ := h (-u) (hneg hu)
    have hmaps : MapsTo (fun x : ℝ ↦ -x) (Ici u) (Iic (-u)) := fun _ hx ↦ neg_le_neg hx
    have dg : HasDerivWithinAt g d (Ici u) u := by
      simpa only [g, Function.comp_def, id, mul_neg_one, neg_neg] using
        (hd'.comp u (hasDerivWithinAt_id u (Ici u)).fun_neg hmaps).fun_neg
    exact dg.liminf_right_slope_le (hd.trans_lt hr)

end MathlibExt
