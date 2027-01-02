/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleOrbitSlice
import Mathlib.Tactic

/-!
# Uniform estimates on the collar

The closed transition region lies a positive distance from the centre. At the critical level
the interpolated points cannot meet the central orbit: any positive interpolation time gives
a strictly lower value. Compactness keeps this separation uniform for a small excess of height.
-/

@[expose] public noncomputable section

open Set Metric Module Filter
open scoped Topology ComplexConjugate ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal.OrbitSlice

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {x : U × W} {f : U × W → ℝ} {N : Submodule ℝ (U × W)}

/- The point at time `t` on the segment from `y` to `x + p (y - x)`, for a linear map `p` to the
subspace `N`. -/
def slide (x : U × W) (p : U × W →L[ℝ] N) (y : U × W) (t : ℝ) : U × W :=
  (1 - t) • y + t • (x + (p (y - x) : U × W))

private theorem uniform_separation (hf : Continuous f)
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w))
    (p : U × W →L[ℝ] N) {r : ℝ} (hr : 0 < r)
    (hstrict : ∀ y, square x y ≤ 2 * r → equation x y = 0 →
      ∀ t ∈ Icc (0 : ℝ) 1, y ≠ x → 0 < t → f y ≤ f x → f (slide x p y t) < f x) :
    ∃ ρ > (0 : ℝ), ∀ y, square x y ≤ 2 * r → r ≤ radius x y → equation x y = 0 →
      f y < f x + ρ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
        ρ ≤ dist (phaseMul z (slide x p y t)) x := by
  let A := {y | square x y ≤ 2 * r ∧ r ≤ radius x y ∧ equation x y = 0}
  have hA : IsCompact A := by
    apply (isCompact_closedBall x (Real.sqrt (2 * r))).of_isClosed_subset
    · exact (isClosed_le (continuous_square x) continuous_const).inter
        ((isClosed_le continuous_const (continuous_radius x)).inter
          (isClosed_eq (equation x).continuous continuous_const))
    · exact fun y hy => mem_closedBall.mpr (Real.le_sqrt_of_sq_le ((square_le x y).trans hy.1))
  let D := A ×ˢ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1
  have hD : IsCompact D := hA.prod (isCompact_Icc.prod (isCompact_sphere _ _))
  let F := fun q : (U × W) × ℝ × ℂ =>
    max (f q.1 - f x) (dist (phaseMul q.2.2 (slide x p q.1 q.2.1)) x)
  have hF : Continuous F := by unfold F phaseMul slide; fun_prop
  have hpos : ∀ q ∈ D, 0 < F q := by
    rintro ⟨y, t, z⟩ ⟨⟨hy, hyr, hye⟩, ht, hz⟩
    change 0 < max (f y - f x) (dist (phaseMul z (slide x p y t)) x)
    have hu : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    by_cases hfy : f x < f y
    · exact lt_max_of_lt_left (sub_pos.mpr hfy)
    refine lt_max_of_lt_right (dist_pos.mpr ?_)
    intro he
    have hyx : y ≠ x := fun h => (hr.trans_le hyr).ne ((congrArg (radius x) h).trans
      (radius_self x)).symm
    rcases (show 0 ≤ t from ht.1).eq_or_lt with h | h
    · subst t
      simp only [slide, sub_zero, one_smul, zero_smul, add_zero] at he
      have hn := radius_phase x y z hu
      rw [he, radius_self] at hn
      exact (hr.trans_le hyr).ne hn
    · have hlt := hstrict y hy hye t ht hyx h (le_of_not_gt hfy)
      have hv : f (phaseMul z (slide x p y t)) = f (slide x p y t) := hinv _ _ z hu
      rw [he] at hv
      exact hlt.ne hv.symm
  obtain ⟨ρ, hρ, hmin⟩ := hD.exists_forall_le' hF.continuousOn hpos
  refine ⟨ρ, hρ, fun y hy hyr hye hfy t ht z hz => ?_⟩
  have hh : ρ ≤ max (f y - f x) (dist (phaseMul z (slide x p y t)) x) :=
    hmin (y,t,z) ⟨⟨hy,hyr,hye⟩, ht, mem_sphere_zero_iff_norm.mpr hz⟩
  exact (le_max_iff.mp hh).resolve_left (by linarith)

/- **Choice of a collar.** Let `x`, with `x.2 ≠ 0`, be a critical point of an invariant
differentiable function that is smooth at `x`, and let the kernel of its second derivative lie in
the direction of the circle orbit. For every allowed displacement `σ > 0` there are a negative
subspace `N` of the second derivative, a linear map `p` to it, a collar scale `r` and a separation
`ρ > 0` with the following properties. Points `y` with `2 r ≤ radius x y` have distance at least `ρ`
from `x`. For `r ≤ radius x y ≤ 2 r` and `f y < f x + ρ`, moving the slice representative of `y`
along `slide` and rotating it back never raises `f` above the larger of `f y` and `f x`, moves the
point by at most `σ`, and keeps it at distance at least `ρ` from `x`. -/
theorem exists_shell (hf : Differentiable ℝ f)
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w))
    (hx : fderiv ℝ f x = 0) (hsm : ContDiffAt ℝ ∞ f x) (hne : x.2 ≠ 0)
    (hker : ∀ v, fderiv ℝ (fderiv ℝ f) x v = 0 → ∃ a : ℝ, v = a • ((0 : U), Complex.I • x.2))
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ (N : Submodule ℝ (U × W)) (p : U × W →L[ℝ] N) (r ρ : ℝ),
      (∀ v ∈ N, v ≠ 0 → fderiv ℝ (fderiv ℝ f) x v v < 0) ∧
      0 < r ∧ 2 * r < ‖x.2‖ ^ 2 ∧ 0 < ρ ∧
      (∀ y, 2 * r ≤ radius x y → ρ ≤ dist y x) ∧
      ∀ y, radius x y ∈ Icc r (2 * r) → f y < f x + ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        let w := phaseMul (angle x y) (slide x p (rep x y) t)
        f w ≤ max (f y) (f x) ∧ dist w y ≤ σ ∧ ρ ≤ dist w x := by
  obtain ⟨N, p, hn, hproj⟩ := exists_slice_projection hf hsm hx (equation x) (equation_self x)
    (fun v hv => kill_tangent _ hne (hker _ hv))
  have hclose : ∀ᶠ y in 𝓝 x, dist (x + (p (y - x) : U × W)) y < σ := by
    have hcont : Continuous (fun y => dist (x + (p (y - x) : U × W)) y) := by fun_prop
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hσ)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hproj.and hclose)
  let r := min (R ^ 2) (‖x.2‖ ^ 2) / 4
  have hmin := lt_min (sq_pos_of_pos hR) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  have hr : 0 < r := by unfold r; positivity
  have hrR : 2 * r < R ^ 2 := by unfold r; linarith [min_le_left (R ^ 2) (‖x.2‖ ^ 2)]
  have hrx : 2 * r < ‖x.2‖ ^ 2 := by unfold r; linarith [min_le_right (R ^ 2) (‖x.2‖ ^ 2)]
  have hsmall (y) (hy : square x y ≤ 2 * r) : y ∈ ball x R := by
    rw [mem_ball]
    exact lt_of_pow_lt_pow_left₀ 2 hR.le ((square_le x y).trans_lt (hy.trans_lt hrR))
  obtain ⟨b, hb, hsep⟩ := uniform_separation hf.continuous hinv p hr
    (fun y hy he t ht => ((hball _ (hsmall _ hy)).1 he t ht).2)
  obtain ⟨a, ha, hfar⟩ := Metric.eventually_nhds_iff_ball.mp
    ((continuous_radius x).continuousAt.eventually_lt (continuousAt_const (y := 2 * r))
      (show radius x x < 2 * r by rw [radius_self]; positivity))
  refine ⟨N, p, r, min a b, hn, hr, hrx, lt_min ha hb, ?_, ?_⟩
  · intro y hy
    refine (min_le_left _ _).trans (le_of_not_gt fun h => ?_)
    exact (hfar y (mem_ball.mpr h)).not_ge hy
  intro y hy hfy t ht
  have hny := coord_ne x (hy.2.trans_lt hrx)
  have hu := angle_unit x hny
  have hrep : square x (rep x y) ≤ 2 * r := (square_rep x hny).trans_le hy.2
  have hrep' : r ≤ radius x (rep x y) := by
    rw [rep, radius_phase _ _ _ (by rw [RCLike.norm_conj, hu])]; exact hy.1
  have hfrep : f (rep x y) = f y := hinv _ _ _ (by rw [RCLike.norm_conj, hu])
  have hproj' := hball _ (hsmall _ hrep)
  dsimp only
  refine ⟨?_, ?_, (min_le_right _ _).trans (hsep _ hrep hrep' (equation_rep _ hny)
    (by rw [hfrep]; linarith [min_le_right a b]) t ht _ hu)⟩
  · have heq : f (phaseMul (angle x y) (slide x p (rep x y) t)) = f (slide x p (rep x y) t) :=
      hinv _ _ _ hu
    rw [heq, ← hfrep]
    exact (hproj'.1 (equation_rep _ hny) t ht).1
  · let v := rep x y
    have he : dist (phaseMul (angle x y) (slide x p v t)) y = dist (slide x p v t) v := by
      conv_lhs => arg 2; rw [← unrotate _ hny]
      rw [dist_eq_norm, phaseMul_sub, norm_phaseMul hu, dist_eq_norm]
    rw [he]
    have hs : slide x p v t - v = t • ((x + (p (v - x) : U × W)) - v) := by unfold slide; module
    rw [dist_eq_norm, hs, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (by
      rw [← dist_eq_norm]; exact hproj'.2.le)

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal.OrbitSlice
