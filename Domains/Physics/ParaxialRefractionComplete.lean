/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.SeismicRays
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology Real

namespace WantedExt.Physics

/-- The branch of the sphere with centre `(R, 0)` passing through the vertex `(0, 0)`. -/
public noncomputable def sphericalSurfaceAbscissa (R h : ℝ) : ℝ :=
  R * (1 - sqrt (1 - (h / R) ^ 2))

/-- Angle of the surface normal pointing toward positive axial coordinates near the vertex. -/
public noncomputable def sphericalSurfaceNormalAngle (R h : ℝ) : ℝ :=
  -arcsin (h / R)

/-- Outgoing Snell branch for an object at `(-s, y)` and surface height `h`.
It describes transmitted rays when the incidence and transmission angles are in
`(-π / 2, π / 2)` and the argument of `arcsin` has absolute value less than one. -/
public noncomputable def sphericalRefractionAngle (n₁ n₂ R s y h : ℝ) : ℝ :=
  let ν := sphericalSurfaceNormalAngle R h
  let α := arctan ((h - y) / (s + sphericalSurfaceAbscissa R h))
  ν + arcsin (n₁ / n₂ * sin (α - ν))

/-- For depths `a, b > 0`, refractive indices `n₁, n₂ > 0` and an interior crossing
`0 < x < D`, if the two-leg travel time
`√(a² + t²) / (1 / n₁) + √(b² + (D - t)²) / (1 / n₂)`, with speeds `1 / nᵢ`, is stationary
at `t = x`, then the angles to the normal satisfy `n₁ sin θ₁ = n₂ sin θ₂`, where
`sin θ₁ = x / √(a² + x²)` and `sin θ₂ = (D - x) / √(b² + (D - x)²)`. -/
public theorem refractive_snell_from_stationary {a b D n₁ n₂ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hx : 0 < x) (hxD : x < D)
    (hstat : HasDerivAt (fun t => sqrt (a ^ 2 + t ^ 2) / (1 / n₁) +
      sqrt (b ^ 2 + (D - t) ^ 2) / (1 / n₂)) 0 x) :
    n₁ * (x / sqrt (a ^ 2 + x ^ 2)) =
      n₂ * ((D - x) / sqrt (b ^ 2 + (D - x) ^ 2)) := by
  have h := EarthScience.snell_from_stationary ha hb (one_div_pos.mpr hn₁)
    (one_div_pos.mpr hn₂) hx hxD hstat
  have index_quotient (z n q : ℝ) : z / ((1 / n) * q) = n * (z / q) := by
    rw [one_div_mul_eq_div, div_div_eq_mul_div, mul_comm z n, mul_div_assoc]
  rw [index_quotient, index_quotient] at h
  exact h

section Helpers

private lemma sphericalSurfaceAbscissa_zero (R : ℝ) : sphericalSurfaceAbscissa R 0 = 0 := by
  simp [sphericalSurfaceAbscissa]

private lemma sphericalSurfaceNormalAngle_zero (R : ℝ) :
    sphericalSurfaceNormalAngle R 0 = 0 := by
  simp [sphericalSurfaceNormalAngle]

private lemma hasDerivAt_sphericalSurfaceAbscissa_zero (R : ℝ) :
    HasDerivAt (sphericalSurfaceAbscissa R) 0 0 := by
  have h1 : HasDerivAt (fun h : ℝ => 1 - (h / R) ^ 2) 0 0 := by
    have hdiv : HasDerivAt (fun h : ℝ => h / R) (1 / R) 0 := (hasDerivAt_id 0).div_const R
    have hsq : HasDerivAt (fun h : ℝ => (h / R) ^ 2) (2 * (0 / R) ^ 1 * (1 / R)) 0 :=
      hdiv.pow 2
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hsq).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun h : ℝ => sqrt (1 - (h / R) ^ 2)) 0 0 := by
    have h0 : 1 - ((0 : ℝ) / R) ^ 2 ≠ 0 := by norm_num
    have h : HasDerivAt (fun h : ℝ => sqrt (1 - (h / R) ^ 2))
        (1 / (2 * sqrt (1 - ((0 : ℝ) / R) ^ 2)) * 0) 0 :=
      (hasDerivAt_sqrt h0).comp (0 : ℝ) h1
    exact h.congr_deriv (by ring)
  have hsub : HasDerivAt (fun h : ℝ => 1 - sqrt (1 - (h / R) ^ 2)) 0 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hsqrt).congr_deriv (by ring)
  exact (hsub.const_mul R).congr_deriv (by ring)

private lemma hasDerivAt_sphericalSurfaceNormalAngle_zero (R : ℝ) :
    HasDerivAt (sphericalSurfaceNormalAngle R) (-(1 / R)) 0 := by
  have hdiv : HasDerivAt (fun h : ℝ => h / R) (1 / R) 0 := (hasDerivAt_id 0).div_const R
  have harcsin : HasDerivAt (fun h : ℝ => arcsin (h / R)) (1 / R) 0 := by
    have h : HasDerivAt (fun h : ℝ => arcsin (h / R))
        (1 / sqrt (1 - ((0 : ℝ) / R) ^ 2) * (1 / R)) 0 :=
      (hasDerivAt_arcsin (by norm_num) (by norm_num)).comp (0 : ℝ) hdiv
    exact h.congr_deriv (by norm_num)
  exact harcsin.neg

private lemma hasDerivAt_sphericalRefractionAngle_line {n₁ n₂ R s : ℝ}
    (hs : s ≠ 0) (a b : ℝ) :
    HasDerivAt (fun t : ℝ => sphericalRefractionAngle n₁ n₂ R s (a * t) (b * t))
      (-(b / R) + n₁ / n₂ * ((b - a) / s + b / R)) 0 := by
  have hbt : HasDerivAt (fun t : ℝ => b * t) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
  have hat : HasDerivAt (fun t : ℝ => a * t) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
  have hX : HasDerivAt (fun t : ℝ => sphericalSurfaceAbscissa R (b * t)) 0 0 := by
    have h0 : HasDerivAt (sphericalSurfaceAbscissa R) 0 (b * 0) := by
      simpa using hasDerivAt_sphericalSurfaceAbscissa_zero R
    have h : HasDerivAt (fun t : ℝ => sphericalSurfaceAbscissa R (b * t)) (0 * b) 0 :=
      h0.comp (0 : ℝ) hbt
    exact h.congr_deriv (by ring)
  have hν : HasDerivAt (fun t : ℝ => sphericalSurfaceNormalAngle R (b * t)) (-(b / R)) 0 := by
    have h0 : HasDerivAt (sphericalSurfaceNormalAngle R) (-(1 / R)) (b * 0) := by
      simpa using hasDerivAt_sphericalSurfaceNormalAngle_zero R
    have h : HasDerivAt (fun t : ℝ => sphericalSurfaceNormalAngle R (b * t)) (-(1 / R) * b) 0 :=
      h0.comp (0 : ℝ) hbt
    exact h.congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ => s + sphericalSurfaceAbscissa R (b * t)) 0 0 :=
    ((hasDerivAt_const (0 : ℝ) s).add hX).congr_deriv (by ring)
  have hden0 : s + sphericalSurfaceAbscissa R (b * 0) ≠ 0 := by
    simpa [sphericalSurfaceAbscissa_zero] using hs
  have hquot : HasDerivAt (fun t : ℝ => (b * t - a * t) / (s + sphericalSurfaceAbscissa R (b * t)))
      ((b - a) / s) 0 := by
    have h := (hbt.sub hat).div hden hden0
    refine h.congr_deriv ?_
    simp [sphericalSurfaceAbscissa_zero]
    field_simp [hs]
  have hα : HasDerivAt
      (fun t : ℝ => arctan ((b * t - a * t) / (s + sphericalSurfaceAbscissa R (b * t))))
      ((b - a) / s) 0 := by
    have h0 : ((b * 0 - a * 0) / (s + sphericalSurfaceAbscissa R (b * 0))) = 0 := by simp
    have h : HasDerivAt
        (fun t : ℝ => arctan ((b * t - a * t) / (s + sphericalSurfaceAbscissa R (b * t))))
        (1 / (1 + ((b * 0 - a * 0) / (s + sphericalSurfaceAbscissa R (b * 0))) ^ 2) *
          ((b - a) / s)) 0 :=
      (hasDerivAt_arctan _).comp (0 : ℝ) hquot
    exact h.congr_deriv (by rw [h0]; norm_num)
  have hdiff : HasDerivAt
      (fun t : ℝ => arctan ((b * t - a * t) / (s + sphericalSurfaceAbscissa R (b * t))) -
        sphericalSurfaceNormalAngle R (b * t))
      ((b - a) / s + b / R) 0 :=
    (hα.sub hν).congr_deriv (by ring)
  have hsin : HasDerivAt
      (fun t : ℝ => n₁ / n₂ * sin (arctan ((b * t - a * t) /
        (s + sphericalSurfaceAbscissa R (b * t))) - sphericalSurfaceNormalAngle R (b * t)))
      (n₁ / n₂ * ((b - a) / s + b / R)) 0 := by
    have hval0 : arctan ((b * 0 - a * 0) / (s + sphericalSurfaceAbscissa R (b * 0))) -
        sphericalSurfaceNormalAngle R (b * 0) = 0 := by
      simp [sphericalSurfaceNormalAngle_zero]
    have h : HasDerivAt
        (fun t : ℝ => n₁ / n₂ * sin (arctan ((b * t - a * t) /
          (s + sphericalSurfaceAbscissa R (b * t))) - sphericalSurfaceNormalAngle R (b * t)))
        (n₁ / n₂ * (cos (arctan ((b * 0 - a * 0) / (s + sphericalSurfaceAbscissa R (b * 0))) -
          sphericalSurfaceNormalAngle R (b * 0)) * ((b - a) / s + b / R))) 0 :=
      ((hasDerivAt_sin _).comp (0 : ℝ) hdiff).const_mul (n₁ / n₂)
    exact h.congr_deriv (by rw [hval0, Real.cos_zero]; ring)
  have harcsin : HasDerivAt
      (fun t : ℝ => arcsin (n₁ / n₂ * sin (arctan ((b * t - a * t) /
        (s + sphericalSurfaceAbscissa R (b * t))) - sphericalSurfaceNormalAngle R (b * t))))
      (n₁ / n₂ * ((b - a) / s + b / R)) 0 := by
    have hval0 : n₁ / n₂ * sin (arctan ((b * 0 - a * 0) /
        (s + sphericalSurfaceAbscissa R (b * 0))) - sphericalSurfaceNormalAngle R (b * 0)) = 0 := by
      simp [sphericalSurfaceNormalAngle_zero]
    have h : HasDerivAt
        (fun t : ℝ => arcsin (n₁ / n₂ * sin (arctan ((b * t - a * t) /
          (s + sphericalSurfaceAbscissa R (b * t))) - sphericalSurfaceNormalAngle R (b * t))))
        (1 / sqrt (1 - (n₁ / n₂ * sin (arctan ((b * 0 - a * 0) /
          (s + sphericalSurfaceAbscissa R (b * 0))) - sphericalSurfaceNormalAngle R (b * 0))) ^ 2) *
          (n₁ / n₂ * ((b - a) / s + b / R))) 0 :=
      (hasDerivAt_arcsin (by rw [hval0]; norm_num) (by rw [hval0]; norm_num)).comp (0 : ℝ) hsin
    exact h.congr_deriv (by rw [hval0]; norm_num)
  exact hν.add harcsin

private lemma tendsto_div_of_hasDerivAt_zero {f : ℝ → ℝ} {L : ℝ}
    (hf0 : f 0 = 0) (hf : HasDerivAt f L 0) :
    Tendsto (fun h : ℝ => f h / h) (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp hf
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [hf0, smul_eq_mul, div_eq_inv_mul]

end Helpers

/-- Paraxial refraction at a spherical surface. Light travels toward `+x`, the vertex is
`(0, 0)`, and the centre is `(R, 0)`, with `R ≠ 0`; thus `R > 0` places the centre on
the outgoing side. The indices are positive and unequal, and the axial object is at `(-s, 0)`
with `s > 0`. The surface branch and principal inverse trigonometric branches select the
physical transmitted ray locally: incidence and transmission angles are measured from the
normal, lie strictly between `-π / 2` and `π / 2`, and exclude total internal reflection.
These local admissibility conditions are conclusions, not additional restrictions on `R` or `s`.
The index form of the stationary-time Snell prerequisite is
`refractive_snell_from_stationary`, which reuses `EarthScience.snell_from_stationary`.

Put `P = (n₂ - n₁) / R - n₁ / s`. If `P ≠ 0`, the signed axis intercept
`s'(h) = X h - h / tan (β 0 h)` tends to `s'₀ = n₂ / P` as `h → 0`, and
`n₁ / s + n₂ / s'₀ = (n₂ - n₁) / R`. The intercept is defined geometrically on a
punctured neighbourhood where its denominator is nonzero. A negative `s'₀` is a virtual
image on the incoming side, obtained by extending outgoing rays backward. If `P = 0`,
`β 0 h / h → 0`: the outgoing ray is parallel to the axis to first paraxial order.

For an object at `(-s, y)`, its ray has height
`Y y h = h + (s'₀ - X h) * tan (β y h)` in the paraxial image plane.
For every transverse perturbation `y = a t` and aperture perturbation `h = b t`, its
derivative at `t = 0` is `m a`, independent of `b`, with
`m = -n₁ s'₀ / (n₂ s)`. This specifies transverse magnification rather than an axial ratio.

Parallel incident rays focus at the signed outgoing focal distance
`f' = n₂ R / (n₂ - n₁)`. The signed incoming focal distance is
`f = n₁ R / (n₂ - n₁)`; an object at `(-f, 0)` gives outgoing rays parallel to first
order. When `f < 0`, this is a virtual object represented by incident rays converging
toward `(-f, 0)`, still traveling toward `+x`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition, Basic Books, 2010, §§26-2, 26-3 and 27-2,
https://www.feynmanlectures.caltech.edu/I_26.html and
https://www.feynmanlectures.caltech.edu/I_27.html;
University of Alberta, PHYS 130 (Fall 2010), Lecture 29, “Images by refraction on
spherical surfaces”,
https://sites.ualberta.ca/~pogosyan/teaching/PHYS_130/FALL_2010/lectures/lect29/lecture29.html. -/
public theorem paraxial_refraction_at_spherical_surface {n₁ n₂ R s : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ ≠ n₂) (hR : R ≠ 0) (hs : 0 < s) :
    let X := sphericalSurfaceAbscissa R
    let ν := sphericalSurfaceNormalAngle R
    let α : ℝ → ℝ := fun h => arctan (h / (s + X h))
    let β := sphericalRefractionAngle n₁ n₂ R s
    let P := (n₂ - n₁) / R - n₁ / s
    let s'₀ := n₂ / P
    let m := -(n₁ * s'₀) / (n₂ * s)
    let Y : ℝ → ℝ → ℝ := fun y h => h + (s'₀ - X h) * tan (β y h)
    let f' := n₂ * R / (n₂ - n₁)
    let f := n₁ * R / (n₂ - n₁)
    let βParallel : ℝ → ℝ := fun h => ν h + arcsin (n₁ / n₂ * sin (-ν h))
    X 0 = 0 ∧
    (∀ᶠ h in 𝓝 (0 : ℝ),
      |h| < |R| ∧ (X h - R) ^ 2 + h ^ 2 = R ^ 2 ∧ 0 < s + X h ∧
      |α h - ν h| < π / 2 ∧ |n₁ / n₂ * sin (α h - ν h)| < 1 ∧
      |β 0 h - ν h| < π / 2 ∧ |β 0 h| < π / 2 ∧
      n₁ * sin (α h - ν h) = n₂ * sin (β 0 h - ν h)) ∧
    Tendsto (fun h => β 0 h / h) (𝓝[≠] (0 : ℝ)) (𝓝 (-P / n₂)) ∧
    (P ≠ 0 → (
      (∀ᶠ h in 𝓝[≠] (0 : ℝ), tan (β 0 h) ≠ 0 ∧
        h + (X h - h / tan (β 0 h) - X h) * tan (β 0 h) = 0) ∧
      Tendsto (fun h => X h - h / tan (β 0 h)) (𝓝[≠] (0 : ℝ)) (𝓝 s'₀) ∧
      s'₀ ≠ 0 ∧ n₁ / s + n₂ / s'₀ = (n₂ - n₁) / R ∧
      (s'₀ < 0 ↔ P < 0) ∧
      (∀ a b : ℝ, HasDerivAt (fun t => Y (a * t) (b * t)) (m * a) 0))) ∧
    (P = 0 → Tendsto (fun h => β 0 h / h) (𝓝[≠] (0 : ℝ)) (𝓝 0)) ∧
    (f' ≠ 0 ∧
      (∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < |R| ∧
        |n₁ / n₂ * sin (-ν h)| < 1 ∧ |βParallel h| < π / 2 ∧ tan (βParallel h) ≠ 0 ∧
        n₁ * sin (-ν h) = n₂ * sin (βParallel h - ν h)) ∧
      Tendsto (fun h => X h - h / tan (βParallel h)) (𝓝[≠] (0 : ℝ)) (𝓝 f')) ∧
    (f ≠ 0 ∧ Tendsto (fun h => sphericalRefractionAngle n₁ n₂ R f 0 h / h)
      (𝓝[≠] (0 : ℝ)) (𝓝 0)) := by
  intro X ν α β P s'₀ m Y f' f βParallel
  have hn21 : n₂ - n₁ ≠ 0 := sub_ne_zero.mpr hn.symm
  have hX0 : X 0 = 0 := sphericalSurfaceAbscissa_zero R
  have hν0 : ν 0 = 0 := sphericalSurfaceNormalAngle_zero R
  have hX_deriv : HasDerivAt X 0 0 := hasDerivAt_sphericalSurfaceAbscissa_zero R
  have hν_deriv : HasDerivAt ν (-(1 / R)) 0 := hasDerivAt_sphericalSurfaceNormalAngle_zero R
  have hX_cont : ContinuousAt X 0 := hX_deriv.continuousAt
  have hν_cont : ContinuousAt ν 0 := hν_deriv.continuousAt
  have hβ0_deriv : HasDerivAt (β 0) (-P / n₂) 0 := by
    have h := hasDerivAt_sphericalRefractionAngle_line (n₁ := n₁) (n₂ := n₂) (R := R) hs.ne' 0 1
    convert h using 1
    · funext t; simp [β]
    · simp only [P]; field_simp [hn₂.ne', hR, hs.ne']; ring
  have hβ0_0 : β 0 0 = 0 := by
    simp [β, sphericalRefractionAngle, sphericalSurfaceNormalAngle_zero,
      sphericalSurfaceAbscissa_zero]
  have hβ0_cont : ContinuousAt (β 0) 0 := hβ0_deriv.continuousAt
  have hα_cont : ContinuousAt α 0 := by
    have hden0 : s + X 0 ≠ 0 := by rw [hX0, add_zero]; exact hs.ne'
    have hq : ContinuousAt (fun h : ℝ => h / (s + X h)) 0 :=
      continuousAt_id.div (continuousAt_const.add hX_cont) hden0
    exact Real.continuous_arctan.continuousAt.comp hq
  have hα0 : α 0 = 0 := by simp [α]
  -- 2. Local admissibility near `h = 0`
  have hadm : ∀ᶠ h in 𝓝 (0 : ℝ),
      |h| < |R| ∧ (X h - R) ^ 2 + h ^ 2 = R ^ 2 ∧ 0 < s + X h ∧
      |α h - ν h| < π / 2 ∧ |n₁ / n₂ * sin (α h - ν h)| < 1 ∧
      |β 0 h - ν h| < π / 2 ∧ |β 0 h| < π / 2 ∧
      n₁ * sin (α h - ν h) = n₂ * sin (β 0 h - ν h) := by
    have h1 : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < |R| :=
      continuous_abs.continuousAt.eventually (Iio_mem_nhds (by simpa using abs_pos.mpr hR))
    have h2 : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < s + X h :=
      (continuousAt_const.add hX_cont).eventually (Ioi_mem_nhds (by simpa [hX0] using hs))
    have h3 : ∀ᶠ h in 𝓝 (0 : ℝ), |α h - ν h| < π / 2 :=
      (hα_cont.sub hν_cont).abs.eventually
        (Iio_mem_nhds (by simpa [hα0, hν0] using half_pos pi_pos))
    have h4 : ∀ᶠ h in 𝓝 (0 : ℝ), |n₁ / n₂ * sin (α h - ν h)| < 1 :=
      (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp
        (hα_cont.sub hν_cont))).abs.eventually
        (Iio_mem_nhds (by simp [hα0, hν0]))
    have h5 : ∀ᶠ h in 𝓝 (0 : ℝ), |β 0 h - ν h| < π / 2 :=
      (hβ0_cont.sub hν_cont).abs.eventually
        (Iio_mem_nhds (by simpa [hβ0_0, hν0] using half_pos pi_pos))
    have h6 : ∀ᶠ h in 𝓝 (0 : ℝ), |β 0 h| < π / 2 :=
      hβ0_cont.abs.eventually
        (Iio_mem_nhds (by simpa [hβ0_0] using half_pos pi_pos))
    filter_upwards [h1, h2, h3, h4, h5, h6] with h hh1 hh2 hh3 hh4 hh5 hh6
    have hsq_le : (h / R) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos (abs_pos.mpr hR) |> fun hp => by simpa using hp)]
      have := sq_lt_sq.mpr hh1
      linarith
    have hcirc : (X h - R) ^ 2 + h ^ 2 = R ^ 2 := by
      have hXsub : X h - R = -(R * sqrt (1 - (h / R) ^ 2)) := by
        simp only [X, sphericalSurfaceAbscissa]; ring
      rw [hXsub, neg_sq, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hsq_le)]
      field_simp [hR]
      ring
    have hsnell : n₁ * sin (α h - ν h) = n₂ * sin (β 0 h - ν h) := by
      have hsub : β 0 h - ν h = arcsin (n₁ / n₂ * sin (α h - ν h)) := by
        simp only [β, sphericalRefractionAngle, sub_zero, α, ν, X]
        ring
      rw [hsub, Real.sin_arcsin (neg_le_of_abs_le hh4.le) (le_of_abs_le hh4.le)]
      field_simp [hn₂.ne']
    exact ⟨hh1, hcirc, hh2, hh3, hh4, hh5, hh6, hsnell⟩
  -- 3. First-order slope `β 0 h / h → -P / n₂`
  have htend_β : Tendsto (fun h => β 0 h / h) (𝓝[≠] (0 : ℝ)) (𝓝 (-P / n₂)) :=
    tendsto_div_of_hasDerivAt_zero hβ0_0 hβ0_deriv
  -- 4. Nonzero power `P ≠ 0`
  have hPne : P ≠ 0 →
      (∀ᶠ h in 𝓝[≠] (0 : ℝ), tan (β 0 h) ≠ 0 ∧
        h + (X h - h / tan (β 0 h) - X h) * tan (β 0 h) = 0) ∧
      Tendsto (fun h => X h - h / tan (β 0 h)) (𝓝[≠] (0 : ℝ)) (𝓝 s'₀) ∧
      s'₀ ≠ 0 ∧ n₁ / s + n₂ / s'₀ = (n₂ - n₁) / R ∧
      (s'₀ < 0 ↔ P < 0) ∧
      (∀ a b : ℝ, HasDerivAt (fun t => Y (a * t) (b * t)) (m * a) 0) := by
    intro hP
    have htan_deriv : HasDerivAt (fun h => tan (β 0 h)) (-P / n₂) 0 := by
      have h : HasDerivAt (fun h => tan (β 0 h)) (1 / cos (β 0 0) ^ 2 * (-P / n₂)) 0 :=
        (Real.hasDerivAt_tan (by rw [hβ0_0, Real.cos_zero]; norm_num)).comp (0 : ℝ) hβ0_deriv
      exact h.congr_deriv (by rw [hβ0_0, Real.cos_zero]; ring)
    have htan0 : tan (β 0 0) = 0 := by rw [hβ0_0, Real.tan_zero]
    have htend_tan : Tendsto (fun h => tan (β 0 h) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (-P / n₂)) :=
      tendsto_div_of_hasDerivAt_zero htan0 htan_deriv
    have hlim_ne : -P / n₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hP) hn₂.ne'
    have htan_ne : ∀ᶠ h in 𝓝[≠] (0 : ℝ), tan (β 0 h) ≠ 0 := by
      filter_upwards [htend_tan.eventually (isOpen_ne.mem_nhds hlim_ne), self_mem_nhdsWithin]
        with h hne hh0
      intro h0
      rw [h0, zero_div] at hne
      exact hne rfl
    have hgeom : ∀ᶠ h in 𝓝[≠] (0 : ℝ), tan (β 0 h) ≠ 0 ∧
        h + (X h - h / tan (β 0 h) - X h) * tan (β 0 h) = 0 := by
      filter_upwards [htan_ne] with h hne
      refine ⟨hne, ?_⟩
      field_simp [hne]
      ring
    have htend_s' : Tendsto (fun h => X h - h / tan (β 0 h)) (𝓝[≠] (0 : ℝ)) (𝓝 s'₀) := by
      have hX_t : Tendsto X (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
        (hX_cont.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hX0])
      have hinv : Tendsto (fun h => (tan (β 0 h) / h)⁻¹) (𝓝[≠] (0 : ℝ)) (𝓝 ((-P / n₂)⁻¹)) :=
        htend_tan.inv₀ hlim_ne
      have heq : (fun h => X h - h / tan (β 0 h)) =ᶠ[𝓝[≠] (0 : ℝ)]
          fun h => X h - (tan (β 0 h) / h)⁻¹ := by
        filter_upwards [self_mem_nhdsWithin] with h _
        rw [inv_div]
      have hval : 0 - (-P / n₂)⁻¹ = s'₀ := by
        simp only [s'₀]; field_simp [hP, hn₂.ne']; ring
      rw [← hval]
      exact (hX_t.sub hinv).congr' heq.symm
    have hs'0_ne : s'₀ ≠ 0 := div_ne_zero hn₂.ne' hP
    have hgauss : n₁ / s + n₂ / s'₀ = (n₂ - n₁) / R := by
      simp only [s'₀, P]
      field_simp [hP, hn₂.ne', hs.ne', hR]
      ring
    have hsign : s'₀ < 0 ↔ P < 0 := by
      simp only [s'₀]
      exact div_neg_iff.trans
        ⟨fun h => h.elim (fun h1 => h1.2) (fun h2 => absurd hn₂ (not_lt.mpr h2.1.le)),
          fun h => Or.inl ⟨hn₂, h⟩⟩
    have hmag : ∀ a b : ℝ, HasDerivAt (fun t => Y (a * t) (b * t)) (m * a) 0 := by
      intro a b
      have hbt : HasDerivAt (fun t : ℝ => b * t) b 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
      have hX_t : HasDerivAt (fun t : ℝ => X (b * t)) 0 0 := by
        have h0 : HasDerivAt X 0 (b * 0) := by simpa using hX_deriv
        have h : HasDerivAt (fun t : ℝ => X (b * t)) (0 * b) 0 := h0.comp (0 : ℝ) hbt
        exact h.congr_deriv (by ring)
      have hβ_t : HasDerivAt (fun t : ℝ => β (a * t) (b * t))
          (-(b / R) + n₁ / n₂ * ((b - a) / s + b / R)) 0 :=
        hasDerivAt_sphericalRefractionAngle_line (n₁ := n₁) (n₂ := n₂) (R := R) hs.ne' a b
      have hβ_t0 : β (a * 0) (b * 0) = 0 := by
        simp [β, sphericalRefractionAngle, sphericalSurfaceNormalAngle_zero,
          sphericalSurfaceAbscissa_zero]
      have htan_t : HasDerivAt (fun t : ℝ => tan (β (a * t) (b * t)))
          (-(b / R) + n₁ / n₂ * ((b - a) / s + b / R)) 0 := by
        have h : HasDerivAt (fun t : ℝ => tan (β (a * t) (b * t)))
            (1 / cos (β (a * 0) (b * 0)) ^ 2 *
              (-(b / R) + n₁ / n₂ * ((b - a) / s + b / R))) 0 :=
          (Real.hasDerivAt_tan (by rw [hβ_t0, Real.cos_zero]; norm_num)).comp (0 : ℝ) hβ_t
        exact h.congr_deriv (by rw [hβ_t0, Real.cos_zero]; ring)
      have hprod : HasDerivAt (fun t : ℝ => (s'₀ - X (b * t)) * tan (β (a * t) (b * t)))
          (s'₀ * (-(b / R) + n₁ / n₂ * ((b - a) / s + b / R))) 0 := by
        have h := ((hasDerivAt_const (0 : ℝ) s'₀).sub hX_t).mul htan_t
        exact h.congr_deriv (by simp [hX0])
      refine (hbt.add hprod).congr_deriv ?_
      have hPeq : -(b / R) + n₁ / n₂ * ((b - a) / s + b / R) =
          -b * P / n₂ - n₁ * a / (n₂ * s) := by
        simp only [P]; field_simp [hn₂.ne', hR, hs.ne']; ring
      rw [hPeq]
      simp only [m, s'₀]
      field_simp [hP, hn₂.ne', hs.ne']
      ring
    exact ⟨hgeom, htend_s', hs'0_ne, hgauss, hsign, hmag⟩
  -- 5. Zero power `P = 0`
  have hP0 : P = 0 → Tendsto (fun h => β 0 h / h) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    intro h
    simpa [h] using htend_β
  -- 6. Parallel incident rays and outgoing focal distance `f'`
  have hf'_ne : f' ≠ 0 := div_ne_zero (mul_ne_zero hn₂.ne' hR) hn21
  have hβP_0 : βParallel 0 = 0 := by simp [βParallel, hν0]
  have hβP_deriv : HasDerivAt βParallel (-(1 / f')) 0 := by
    have hnegν : HasDerivAt (fun h => -ν h) (1 / R) 0 :=
      hν_deriv.neg.congr_deriv (by ring)
    have hsin : HasDerivAt (fun h => n₁ / n₂ * sin (-ν h)) (n₁ / n₂ * (1 / R)) 0 := by
      have h : HasDerivAt (fun h => n₁ / n₂ * sin (-ν h))
          (n₁ / n₂ * (cos (-ν 0) * (1 / R))) 0 :=
        ((Real.hasDerivAt_sin (-ν 0)).comp (0 : ℝ) hnegν).const_mul (n₁ / n₂)
      exact h.congr_deriv (by rw [hν0, neg_zero, Real.cos_zero]; ring)
    have harcsin : HasDerivAt (fun h => arcsin (n₁ / n₂ * sin (-ν h))) (n₁ / n₂ * (1 / R)) 0 := by
      have hval0 : n₁ / n₂ * sin (-ν 0) = 0 := by simp [hν0]
      have h : HasDerivAt (fun h => arcsin (n₁ / n₂ * sin (-ν h)))
          (1 / sqrt (1 - (n₁ / n₂ * sin (-ν 0)) ^ 2) * (n₁ / n₂ * (1 / R))) 0 :=
        (hasDerivAt_arcsin (by rw [hval0]; norm_num) (by rw [hval0]; norm_num)).comp (0 : ℝ) hsin
      exact h.congr_deriv (by rw [hval0]; norm_num)
    refine (hν_deriv.add harcsin).congr_deriv ?_
    simp only [f']
    field_simp [hn₂.ne', hR, hn21]
    ring
  have hβP_cont : ContinuousAt βParallel 0 := hβP_deriv.continuousAt
  have htanP_deriv : HasDerivAt (fun h => tan (βParallel h)) (-(1 / f')) 0 := by
    have h : HasDerivAt (fun h => tan (βParallel h))
        (1 / cos (βParallel 0) ^ 2 * (-(1 / f'))) 0 :=
      (Real.hasDerivAt_tan (by rw [hβP_0, Real.cos_zero]; norm_num)).comp (0 : ℝ) hβP_deriv
    exact h.congr_deriv (by rw [hβP_0, Real.cos_zero]; ring)
  have htanP_0 : tan (βParallel 0) = 0 := by rw [hβP_0, Real.tan_zero]
  have htend_tanP : Tendsto (fun h => tan (βParallel h) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / f'))) :=
    tendsto_div_of_hasDerivAt_zero htanP_0 htanP_deriv
  have hlimP_ne : -(1 / f') ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hf'_ne)
  have hadmP : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < |R| ∧
      |n₁ / n₂ * sin (-ν h)| < 1 ∧ |βParallel h| < π / 2 ∧ tan (βParallel h) ≠ 0 ∧
      n₁ * sin (-ν h) = n₂ * sin (βParallel h - ν h) := by
    have h1 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < |R| :=
      (continuous_abs.continuousAt.eventually
        (Iio_mem_nhds (by simpa using abs_pos.mpr hR))).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |n₁ / n₂ * sin (-ν h)| < 1 :=
      ((continuousAt_const.mul (Real.continuous_sin.continuousAt.comp
        hν_cont.neg)).abs.eventually (Iio_mem_nhds (by simp [hν0]))).filter_mono
        nhdsWithin_le_nhds
    have h3 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |βParallel h| < π / 2 :=
      (hβP_cont.abs.eventually
        (Iio_mem_nhds (by simpa [hβP_0] using half_pos pi_pos))).filter_mono nhdsWithin_le_nhds
    have h4 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), tan (βParallel h) ≠ 0 := by
      filter_upwards [htend_tanP.eventually (isOpen_ne.mem_nhds hlimP_ne), self_mem_nhdsWithin]
        with h hne _
      intro h0
      rw [h0, zero_div] at hne
      exact hne rfl
    filter_upwards [h1, h2, h3, h4] with h hh1 hh2 hh3 hh4
    have hsnell : n₁ * sin (-ν h) = n₂ * sin (βParallel h - ν h) := by
      have hsub : βParallel h - ν h = arcsin (n₁ / n₂ * sin (-ν h)) := by
        simp only [βParallel]; ring
      rw [hsub, Real.sin_arcsin (neg_le_of_abs_le hh2.le) (le_of_abs_le hh2.le)]
      field_simp [hn₂.ne']
    exact ⟨hh1, hh2, hh3, hh4, hsnell⟩
  have htend_f' : Tendsto (fun h => X h - h / tan (βParallel h)) (𝓝[≠] (0 : ℝ)) (𝓝 f') := by
    have hX_t : Tendsto X (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      (hX_cont.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hX0])
    have hinv : Tendsto (fun h => (tan (βParallel h) / h)⁻¹) (𝓝[≠] (0 : ℝ)) (𝓝 ((-(1 / f'))⁻¹)) :=
      htend_tanP.inv₀ hlimP_ne
    have heq : (fun h => X h - h / tan (βParallel h)) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun h => X h - (tan (βParallel h) / h)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with h _
      rw [inv_div]
    have hval : 0 - (-(1 / f'))⁻¹ = f' := by field_simp [hf'_ne]; ring
    rw [← hval]
    exact (hX_t.sub hinv).congr' heq.symm
  -- 7. Incoming focal distance `f`
  have hf_ne : f ≠ 0 := div_ne_zero (mul_ne_zero hn₁.ne' hR) hn21
  have htend_f : Tendsto (fun h => sphericalRefractionAngle n₁ n₂ R f 0 h / h)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hderiv : HasDerivAt (fun h => sphericalRefractionAngle n₁ n₂ R f 0 h) 0 0 := by
      have h := hasDerivAt_sphericalRefractionAngle_line (n₁ := n₁) (n₂ := n₂) (R := R) hf_ne 0 1
      convert h using 1
      · funext t; simp
      · simp only [f]; field_simp [hn₁.ne', hn₂.ne', hR, hn21]; ring
    have h0 : sphericalRefractionAngle n₁ n₂ R f 0 0 = 0 := by
      simp [sphericalRefractionAngle, sphericalSurfaceNormalAngle_zero,
        sphericalSurfaceAbscissa_zero]
    exact tendsto_div_of_hasDerivAt_zero h0 hderiv
  exact ⟨hX0, hadm, htend_β, hPne, hP0, ⟨hf'_ne, hadmP, htend_f'⟩, ⟨hf_ne, htend_f⟩⟩

end WantedExt.Physics
