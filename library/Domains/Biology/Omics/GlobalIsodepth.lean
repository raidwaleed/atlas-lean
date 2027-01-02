/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# A C¹ scalar field cannot recover x and y on opposite sides of a shared edge

On an open convex planar region where one can recover the first coordinate from a continuous
scalar field, the field is constant on vertical slices. Otherwise two nearby slices attain a
common value by the intermediate value theorem. The corresponding statement for the second
coordinate gives constancy on horizontal slices. For a continuously differentiable field,
the vertical derivative vanishes on the closure of the first region and the horizontal
derivative on the closure of the second. On a shared segment both vanish, so the field is
constant there.

Source: U. Chitra, S. Dan, F. Krienen and B. J. Raphael, *GASTON-Mix*, Bioinformatics (2025),
§2.2, Theorem 1, doi:10.1093/bioinformatics/btaf254 (not read; unverified).
-/

open Set Filter Topology

namespace Domains.Biology.Omics

private abbrev Plane := ℝ × ℝ

variable {U : Set Plane} {d : Plane → ℝ} {p : Plane →L[ℝ] ℝ} {h : ℝ → ℝ}

private theorem same_slice (ho : IsOpen U) (hc : Convex ℝ U) (hd : Continuous d)
    (hp : ∃ v, p v = 1) (hr : ∀ z ∈ U, h (d z) = p z)
    {x y : Plane} (hx : x ∈ U) (hy : y ∈ U) (he : p x = p y) : d x = d y := by
  have no_lt (x y : Plane) (hx : x ∈ U) (hy : y ∈ U) (he : p x = p y) : ¬ d x < d y := by
    intro hxy
    obtain ⟨v, hv⟩ := hp
    obtain ⟨m, hm, hm'⟩ := exists_between hxy
    have hit (a b : Plane) (ha : a ∈ U) (hb : b ∈ U) (hab : p a = p b)
        (lo : d a < m) (hi : m < d b) : h m = p a := by
      have hconv := hc.inter ((convex_singleton (p a)).linear_preimage p.toLinearMap)
      obtain ⟨z, hz, hz'⟩ := hconv.isPreconnected.intermediate_value
        (a := a) (b := b) ⟨ha, rfl⟩ ⟨hb, hab.symm⟩ hd.continuousOn (show m ∈ Icc (d a) (d b)
          from ⟨lo.le, hi.le⟩)
      rw [← hz', hr z hz.1]
      exact hz.2
    have shift (z : Plane) : Tendsto (fun t : ℝ => z + t • v) (𝓝[>] 0) (𝓝 z) := by
      have hz : Continuous (fun t : ℝ => z + t • v) := by fun_prop
      have ht := hz.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
      simpa only [zero_smul, add_zero] using ht
    have small : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ x + t • v ∈ U ∧ y + t • v ∈ U ∧
        d (x + t • v) < m ∧ m < d (y + t • v) := by
      exact (eventually_mem_set.mpr self_mem_nhdsWithin).and (((shift x).eventually
        (ho.eventually_mem hx)).and (((shift y).eventually (ho.eventually_mem hy)).and
          (((hd.tendsto x).comp (shift x)).eventually (gt_mem_nhds hm) |>.and
            (((hd.tendsto y).comp (shift y)).eventually (lt_mem_nhds hm')))))
    obtain ⟨t, ht, hxt, hyt, hlo, hhi⟩ := small.exists
    have hh := (hit x y hx hy he hm hm').symm.trans
      (hit _ _ hxt hyt (by simp [he]) hlo hhi)
    simp [hv, ht.ne'] at hh
  exact le_antisymm (le_of_not_gt (no_lt y x hy hx he.symm)) (le_of_not_gt (no_lt x y hx hy he))

private theorem zero_direction (ho : IsOpen U) (hc : Convex ℝ U) (hd : ContDiff ℝ 1 d)
    (hp : ∃ v, p v = 1) (hr : ∀ z ∈ U, h (d z) = p z) (w : Plane) (hw : p w = 0) :
    EqOn (fun z => fderiv ℝ d z w) (fun _ => 0) (closure U) := by
  apply EqOn.closure _ ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    continuous_const
  intro x hx
  have ht : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x)
  have he : d ∘ (fun t : ℝ => x + t • w) =ᶠ[𝓝 0] fun _ => d x := by
    have hn := ht.continuousAt.eventually (ho.eventually_mem (show x + (0 : ℝ) • w ∈ U by
      simpa using hx))
    filter_upwards [hn] with t htx
    exact same_slice ho hc hd.continuous hp hr htx hx (by simp [hw])
  have hder := ((hd.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht
    (by simp))
  exact hder.unique ((hasDerivAt_const (0 : ℝ) (d x)).congr_of_eventuallyEq he)

private theorem recover_boundary (ho : IsOpen U) (hc : Convex ℝ U) (hd : Continuous d)
    (hp : ∃ v, p v = 1) (hr : ∀ z ∈ U, h (d z) = p z)
    {x y : Plane} (hx : x ∈ U) (hy : y ∈ closure U) (he : p x = p y) : h (d y) = p y := by
  have hseg : EqOn d (fun _ => d x) (openSegment ℝ x y) := by
    intro z hz
    have hu := hc.openSegment_interior_closure_subset_interior (ho.interior_eq.symm ▸ hx) hy hz
    apply same_slice ho hc hd hp hr (interior_subset hu) hx
    obtain ⟨a, b, _, _, hab, rfl⟩ := hz
    rw [map_add, map_smul, map_smul, ← he, ← add_smul, hab, one_smul]
  have heq : d y = d x := hseg.closure hd continuous_const
    (segment_subset_closure_openSegment (right_mem_segment ℝ x y))
  rw [heq, hr _ hx, he]

private theorem constant_projection (ho : IsOpen U) (hc : Convex ℝ U) (hd : Continuous d)
    (hp : ∃ v, p v = 1) (hr : ∀ z ∈ U, h (d z) = p z)
    {B : Set Plane} (hb : B ⊆ closure U) (hconn : IsPreconnected B)
    (hconst : ∀ x ∈ B, ∀ y ∈ B, d x = d y) {x y : Plane} (hx : x ∈ B) (hy : y ∈ B) :
    p x = p y := by
  have no_lt (x y : Plane) (hx : x ∈ B) (hy : y ∈ B) : ¬ p x < p y := by
    intro hxy
    have hit (r : ℝ) (lo : p x < r) (hi : r < p y) : h (d x) = r := by
      obtain ⟨z, hz, he⟩ := hconn.intermediate_value hx hy p.continuous.continuousOn
        (show r ∈ Icc (p x) (p y) from ⟨lo.le, hi.le⟩)
      obtain ⟨u, hu, hlu⟩ := ((mem_closure_iff_frequently.mp (hb hx)).and_eventually
        ((p.continuous.tendsto x).eventually (gt_mem_nhds lo))).exists
      obtain ⟨v, hv, hhv⟩ := ((mem_closure_iff_frequently.mp (hb hy)).and_eventually
        ((p.continuous.tendsto y).eventually (lt_mem_nhds hi))).exists
      obtain ⟨w, hw, hw'⟩ := hc.isPreconnected.intermediate_value hu hv p.continuous.continuousOn
        (show r ∈ Icc (p u) (p v) from ⟨le_of_lt hlu, le_of_lt hhv⟩)
      rw [hconst x hx z hz, recover_boundary ho hc hd hp hr hw (hb hz) (hw'.trans he.symm), he]
    obtain ⟨r, hr₁, hr₂⟩ := exists_between hxy
    obtain ⟨s, hs₁, hs₂⟩ := exists_between hr₂
    exact hs₁.ne ((hit r hr₁ hr₂).symm.trans (hit s (hr₁.trans hs₁) hs₂))
  exact le_antisymm (le_of_not_gt (no_lt y x hy hx)) (le_of_not_gt (no_lt x y hx hy))

/-- **Global isodepth and transverse coordinate recovery.** Let $U$ and $V$
be open convex subsets of the real plane whose closures have two distinct points in common.
There is no continuously differentiable scalar field $d$ on the plane and function
$h:\mathbb R\to\mathbb R$ with $h(d(x,y))=x$ on $U$ and $h(d(x,y))=y$ on $V$.
No regularity of $h$ or prescription of values on the boundary is required.

Source for adjacent square interiors: Chitra et al. (2025), §2.2, Theorem 1
(not read; unverified). -/
public theorem no_global_isodepth {U V : Set (ℝ × ℝ)} (ho : IsOpen U) (hc : Convex ℝ U)
    (ho' : IsOpen V) (hc' : Convex ℝ V) {x y : ℝ × ℝ}
    (hx : x ∈ closure U ∩ closure V) (hy : y ∈ closure U ∩ closure V) (hne : x ≠ y) :
    ¬ ∃ d : ℝ × ℝ → ℝ, ContDiff ℝ 1 d ∧ ∃ h : ℝ → ℝ,
      (∀ z ∈ U, h (d z) = z.1) ∧ (∀ z ∈ V, h (d z) = z.2) := by
  rintro ⟨d, hd, h, h₁, h₂⟩
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hp : ∃ v, fst v = 1 := ⟨(1, 0), rfl⟩
  have hp' : ∃ v, snd v = 1 := ⟨(0, 1), rfl⟩
  have hU := zero_direction ho hc hd hp (h := h) h₁ (0, 1) rfl
  have hV := zero_direction ho' hc' hd hp' (h := h) h₂ (1, 0) rfl
  let B := closure U ∩ closure V
  have hb : Convex ℝ B := hc.closure.inter hc'.closure
  have hzero (z : Plane) (hz : z ∈ B) : fderiv ℝ d z = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, show fderiv ℝ d z (1, 0) = 0 from hV hz.2,
      show fderiv ℝ d z (0, 1) = 0 from hU hz.1, smul_zero, smul_zero, add_zero]
    rfl
  have const : ∀ u ∈ B, ∀ v ∈ B, d u = d v := by
    intro u hu v hv
    have hle := hb.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := d) (C := 0)
      (fun z _ => hd.differentiable one_ne_zero z) (fun z hz => by simp [hzero z hz]) hv hu
    simpa [sub_eq_zero] using hle
  exact hne (Prod.ext (constant_projection ho hc hd.continuous hp (h := h) h₁ inter_subset_left
    hb.isPreconnected const hx hy) (constant_projection ho' hc' hd.continuous hp' (h := h) h₂
      inter_subset_right hb.isPreconnected const hx hy))

end Domains.Biology.Omics
