/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleProjection
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleMinMaxPush
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

/-!
# Decreasing the positive coordinates in a transverse slice

Add a positive square of the slice equation. Near the critical point the augmented function has a
strict maximum on the negative subspace, and its restriction to each translate of the positive
complement is convex.
-/

@[expose] public section

open Set Metric Filter Module
open scoped Topology ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {x : E}

private theorem negative_near (hsm : ContDiffAt ℝ 2 f x) (M : Submodule ℝ E)
    (h : ∀ v ∈ M, v ≠ 0 → fderiv ℝ (fderiv ℝ f) x v v < 0) :
    ∃ m > (0 : ℝ), ∃ r > (0 : ℝ), ∀ y ∈ ball x r, ContDiffAt ℝ 2 f y ∧
      ∀ v ∈ M, fderiv ℝ (fderiv ℝ f) y v v ≤ -m * ‖v‖ ^ 2 := by
  have := FiniteDimensional.proper ℝ M
  let B := M.subtypeL
  let T := fderiv ℝ (fderiv ℝ f) x
  have ht : Continuous (fun v : M => -T (B v) (B v)) := by fun_prop
  obtain ⟨m, hm, h1⟩ := (isCompact_sphere (0 : M) 1).exists_forall_le' ht.continuousOn (a := 0)
    (fun v hv => neg_pos.mpr (h _ v.prop (by
      intro he
      have h' := mem_sphere_zero_iff_norm.mp hv
      rw [show v = 0 from Subtype.ext he, norm_zero] at h'
      exact zero_ne_one h')))
  have hb (v : M) : T (B v) (B v) ≤ -m * ‖v‖ ^ 2 := by
    by_cases hn : v = 0
    · simp [hn]
    have hh := h1 (‖v‖⁻¹ • v) (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hn))
    simp only [map_smul, smul_apply, smul_eq_mul] at hh
    have he := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖v‖)
    have hv := norm_ne_zero_iff.mpr hn
    have hi : -(‖v‖⁻¹ * (‖v‖⁻¹ * T (B v) (B v))) * ‖v‖ ^ 2 = -T (B v) (B v) := by field_simp
    rw [hi] at he
    linarith
  obtain ⟨r, hr, hball⟩ := exists_ball_second_derivative_le hsm B (fun _ => le_rfl) hm hb
  exact ⟨m / 2, half_pos hm, r, hr, fun y hy =>
    ⟨(hball _ hy).1, fun v hv => (hball _ hy).2 ⟨v, hv⟩⟩⟩

omit [FiniteDimensional ℝ E] in
private theorem segment_le (hf : Differentiable ℝ f) {r m : ℝ} {M : Submodule ℝ E}
    (h : ∀ y ∈ ball x r, ContDiffAt ℝ 2 f y ∧
      ∀ v ∈ M, fderiv ℝ (fderiv ℝ f) y v v ≤ -m * ‖v‖ ^ 2)
    {y z : E} (hy : y ∈ ball x r) (hz : z ∈ ball x r) (hv : y - z ∈ M) :
    f z ≤ f y - fderiv ℝ f y (y - z) - m * ‖y - z‖ ^ 2 / 2 := by
  have hh (s : ℝ) (hs : s ∈ Icc 0 1) : y - s • (y - z) ∈ ball x r := by
    rw [show y - s • (y - z) = (1 - s) • y + s • z by module]
    exact convex_ball x r hy hz (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have h' := le_of_second_derivative_le hf (y := y) (v := y - z) zero_le_one
    (fun s hs => (h _ (hh s hs)).1) (lam := m * ‖y - z‖ ^ 2)
    (fun s hs => by rw [← neg_mul]; exact (h _ (hh s hs)).2 _ hv)
    (η := -fderiv ℝ f y (y - z)) (by simp)
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h'

/- Let `x`, with `L x = 0`, be a critical point of a differentiable function that is smooth at `x`,
and let the kernel of the second derivative meet the kernel of `L` only in zero. There are a
negative subspace `N` of the second derivative and a linear map `p` to it with the following
property. From nearby points `y` on `L = 0`, moving linearly towards `x + p (y - x)` does not raise
the function above the larger of the original and critical values. At or below the critical level,
every positive interpolation time gives a strict decrease below that level unless the initial point
is the centre. -/
theorem exists_slice_projection (hf : Differentiable ℝ f) (hsm : ContDiffAt ℝ ∞ f x)
    (hx : fderiv ℝ f x = 0) (L : E →L[ℝ] ℝ) (hl : L x = 0)
    (hk : ∀ v, fderiv ℝ (fderiv ℝ f) x v = 0 → L v = 0 → v = 0) :
    ∃ (N : Submodule ℝ E) (p : E →L[ℝ] N),
      (∀ v ∈ N, v ≠ 0 → fderiv ℝ (fderiv ℝ f) x v v < 0) ∧
      ∀ᶠ y in 𝓝 x, L y = 0 → ∀ t ∈ Icc (0 : ℝ) 1,
        let w := (1 - t) • y + t • (x + (p (y - x) : E))
        f w ≤ max (f y) (f x) ∧ (y ≠ x → 0 < t → f y ≤ f x → f w < f x) := by
  obtain ⟨a, N, p, ha, hp, hn, hm⟩ := transverse_projection (fderiv ℝ (fderiv ℝ f) x)
    (hsm.isSymmSndFDerivAt (by simp)) L hk
  let F := fun y => f y + a / 2 * L y ^ 2
  have hF : Differentiable ℝ F := by unfold F; fun_prop
  have he (y) (hy : L y = 0) : F y = f y := by simp [F, hy]
  have hle (y) : f y ≤ F y := le_add_of_nonneg_right (by positivity)
  have hFsm : ContDiffAt ℝ 2 F x := by
    unfold F
    exact (hsm.of_le (by simp)).add (by fun_prop)
  have hD : fderiv ℝ F = fun y => fderiv ℝ f y + (a * L y) • L := by
    funext y
    have hd := (hf y).hasFDerivAt.fun_add ((L.hasFDerivAt.pow 2).const_mul (a / 2))
    change fderiv ℝ (fun y => f y + a / 2 * L y ^ 2) y = _
    rw [hd.fderiv]
    ext v
    simp
    ring
  have hD0 : fderiv ℝ F x = 0 := by simp [hD, hl, hx]
  have hDD (v : E) : fderiv ℝ (fderiv ℝ F) x v v = fderiv ℝ (fderiv ℝ f) x v v + a * L v ^ 2 := by
    rw [hD]
    have h' := ((hsm.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    have h'' := h'.fun_add ((L.hasFDerivAt.const_mul a).smul_const L)
    rw [h''.fderiv]
    simp
    ring
  obtain ⟨m, hm0, r, hr, hneg⟩ := negative_near hFsm N (by
    intro v hv hv0
    rw [hDD]; exact hn v hv hv0)
  have hnegF : Differentiable ℝ (-F) := hF.neg
  have hnegD : fderiv ℝ (-F) = -fderiv ℝ F := by ext y; simp [fderiv_neg]
  obtain ⟨b, hb, s, hs, hpos⟩ := negative_near (f := -F) hFsm.neg p.ker (by
    intro v hv hv0
    rw [hnegD, fderiv_neg]
    simp only [neg_apply, hDD, neg_neg_iff_pos]
    exact hm v hv hv0)
  refine ⟨N, p, (fun v hv hv0 => (le_add_of_nonneg_right
    (mul_nonneg ha.le (sq_nonneg _))).trans_lt (hn _ hv hv0)), ?_⟩
  have hcont : Continuous (fun y => x + (p (y - x) : E)) := by fun_prop
  have ht : Tendsto (fun y => x + (p (y - x) : E)) (𝓝 x) (𝓝 x) := by
    simpa using hcont.tendsto x
  filter_upwards [ball_mem_nhds x hs, ht (ball_mem_nhds x hr), ht (ball_mem_nhds x hs)]
    with y hy hz hz' hLy t ht
  let z := x + (p (y - x) : E)
  let w := (1 - t) • y + t • z
  have hw : w ∈ ball x s := convex_ball x s hy hz' (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hpz : p z = p y := by simp [z, map_add, hp, map_sub]
  have hpw : p w = p y := by
    unfold w
    rw [map_add, map_smul, map_smul, hpz]
    module
  have haux (u) (hu : u ∈ ball x s) (hpu : p u = p y) :
      F w + fderiv ℝ F w (u - w) + b * ‖w - u‖ ^ 2 / 2 ≤ F u := by
    have h := segment_le hnegF hpos hw hu (by
      change p (w - u) = 0
      rw [map_sub, hpw, hpu, sub_self])
    rw [hnegD] at h
    simp only [Pi.neg_apply, neg_apply, map_sub] at h ⊢
    linarith
  have hu := haux y hy rfl
  have hv := haux z hz' hpz
  have hconv : F w ≤ (1 - t) * F y + t * F z := by
    have hw' : fderiv ℝ F w w = (1 - t) * fderiv ℝ F w y + t * fderiv ℝ F w z := by
      conv_lhs => arg 1; unfold w
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [map_sub, hw'] at hu hv
    nlinarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hv ht.1, mul_nonneg (sub_nonneg.mpr ht.2)
        (mul_nonneg hb.le (sq_nonneg ‖w - y‖)), mul_nonneg ht.1
        (mul_nonneg hb.le (sq_nonneg ‖w - z‖))]
  have hmax : F z ≤ F x - m * ‖x - z‖ ^ 2 / 2 := by
    have h := segment_le hF hneg (mem_ball_self hr) hz (by
      change x - (x + (p (y - x) : E)) ∈ N
      rw [sub_add_cancel_left]
      exact N.neg_mem (p _).prop)
    simpa only [hD0, zero_apply, sub_zero] using h
  rw [he x hl] at hmax
  rw [he y hLy] at hconv
  refine ⟨(hle w).trans (hconv.trans ?_), ?_⟩
  · have hzle := hmax.trans (sub_le_self _ (by positivity))
    exact (show (1 - t) * f y + t * F z ≤ (1 - t) * max (f y) (f x) + t * max (f y) (f x) from
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (hzle.trans (le_max_right _ _)) ht.1)).trans_eq (by ring)
  · intro hyx ht0 hfy
    have hzx : x ≠ z := by
      intro h
      have hpx : p x = p y := h ▸ hpz
      have hh := segment_le hnegF hpos (mem_ball_self hs) hy (by
        change p (x - y) = 0
        rw [map_sub, hpx, sub_self])
      rw [hnegD] at hh
      simp only [Pi.neg_apply, hD0, neg_zero, zero_apply, sub_zero, he x hl, he y hLy] at hh
      linarith [mul_pos hb (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)))]
    have hzlt := hmax.trans_lt (sub_lt_self _ (half_pos (mul_pos hm0
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzx))))))
    exact (hle w).trans_lt (hconv.trans_lt (by
      nlinarith only [mul_lt_mul_of_pos_left hzlt ht0, mul_le_mul_of_nonneg_left hfy
        (sub_nonneg.mpr ht.2)]))

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
