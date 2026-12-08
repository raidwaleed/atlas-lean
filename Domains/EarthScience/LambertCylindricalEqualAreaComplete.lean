/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.SphericalCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lambert cylindrical equal-area projection of a spherical cell -/

namespace WantedExt.EarthScience

open MeasureTheory
open scoped ContDiff

private lemma cos_eq_one_imp_zero {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2 * Real.pi)
    (hcos : Real.cos t = 1) : t = 0 := by
  by_contra hne
  have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne)
  by_cases hle : t ≤ Real.pi
  · have hlt : Real.cos t < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0, hle⟩ hpos
    rw [Real.cos_zero] at hlt
    linarith
  · have hlt : Real.cos (2 * Real.pi - t) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by linarith, by linarith⟩ (by linarith)
    rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt
    linarith

private lemma cos_sin_eq_imp_eq {c lam₁ lam₂ x y : ℝ}
    (hlam₁ : c < lam₁) (hlam₂ : lam₂ < c + 2 * Real.pi)
    (hx : x ∈ Set.Icc lam₁ lam₂) (hy : y ∈ Set.Icc lam₁ lam₂)
    (hcos : Real.cos x = Real.cos y) (hsin : Real.sin x = Real.sin y) :
    x = y := by
  have hsub_cos : Real.cos (x - y) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    simpa [sq] using Real.cos_sq_add_sin_sq y
  rcases le_total y x with hle | hle
  · have h0 := cos_eq_one_imp_zero (sub_nonneg.mpr hle)
      (by linarith [hx.1, hx.2, hy.1, hy.2, hlam₁, hlam₂]) hsub_cos
    linarith
  · have hsub_cos' : Real.cos (y - x) = 1 := by
      rw [← Real.cos_neg, neg_sub]
      exact hsub_cos
    have h0 := cos_eq_one_imp_zero (sub_nonneg.mpr hle)
      (by linarith [hx.1, hx.2, hy.1, hy.2, hlam₁, hlam₂]) hsub_cos'
    linarith

/-- On a sphere of radius `R > 0`, the equatorial Lambert cylindrical equal-area projection
sends a closed latitude–longitude cell strictly inside one longitude chart and away from the
poles bijectively onto the specified rectangle. All angles are in radians; the central meridian
`lam₀` is arbitrary. `P` is the spherical parametrization whose squared norm is given by
`EarthScience.spherical_point_norm_sq`.

The projection sends `(φ, λ)` to `(x, y) = (R * (λ - lam₀), R * sin φ)`, where `λ` is the
continuous longitude of the chosen chart `(c, c + 2π)` and `λ - lam₀` is not reduced. Snyder's
formulas for the sphere (§10, p. 77, after (10-2b)) instead add or subtract 360° to bring
`λ - lam₀` within ±180°, so a cell that is one rectangle here can be split at that seam on
Snyder's map.

The partial derivatives `u` and `v` are computed from the ambient derivative of `P`.
`J` is their cross product's Euclidean norm, and `areaS` is its parametric surface-area integral.
The patch is smooth, injective and regular on the compact parameter rectangle, and `J` is
integrable there. Its surface area equals the rectangle's two-dimensional Lebesgue area
`areaQ`, namely `R ^ 2 * (lam₂ - lam₁) * (sin φ₂ - sin φ₁) > 0`.

Sources: J. P. Snyder, *Map Projections: A Working Manual*, USGS Professional Paper 1395
(1987), §10, pp. 76–85, especially p. 77 and equations (10-1), (10-2), (10-2a), (10-2b),
specialized to standard parallel zero; §4, p. 20.
https://pubs.usgs.gov/pp/1395/report.pdf
OpenStax, *Calculus Volume 3*, §6.6, equation (6.18), for parametric surface area.
https://openstax.org/books/calculus-volume-3/pages/6-6-surface-integrals
Penn State GEOG 160, §2.3, “What are Map Projections?”
https://courses.ems.psu.edu/geog160/node/1918 -/
public theorem lambert_cylindrical_equal_area
    (R c lam₀ φ₁ φ₂ lam₁ lam₂ : ℝ) (hR : 0 < R)
    (hφ₁ : -Real.pi / 2 < φ₁) (hφ : φ₁ < φ₂) (hφ₂ : φ₂ < Real.pi / 2)
    (hlam₁ : c < lam₁) (hlam : lam₁ < lam₂) (hlam₂ : lam₂ < c + 2 * Real.pi) :
    let D : Set (ℝ × ℝ) := Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂
    let P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
      WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
        R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]
    let S := P '' D
    let L : ℝ × ℝ → ℝ × ℝ := fun p => (R * (p.2 - lam₀), R * Real.sin p.1)
    let Q : Set (ℝ × ℝ) :=
      Set.Icc (R * (lam₁ - lam₀)) (R * (lam₂ - lam₀)) ×ˢ
        Set.Icc (R * Real.sin φ₁) (R * Real.sin φ₂)
    let u : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => fderiv ℝ P p (1, 0)
    let v : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => fderiv ℝ P p (0, 1)
    let J : ℝ × ℝ → ℝ := fun p =>
      ‖(WithLp.toLp 2 (crossProduct (WithLp.ofLp (u p)) (WithLp.ofLp (v p))) :
        EuclideanSpace ℝ (Fin 3))‖
    let areaS : ℝ := ∫ p in D, J p ∂(volume.prod volume)
    let areaQ : ℝ := volume.real Q
    IsCompact D ∧ ContDiff ℝ ∞ P ∧ Set.InjOn P D ∧
      (∀ p ∈ D, J p ≠ 0) ∧ IntegrableOn J D (volume.prod volume) ∧
      (∃ F : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ,
        (∀ p ∈ D, F (P p) = L p) ∧ Set.BijOn F S Q) ∧
      areaS = areaQ ∧
      areaQ = R ^ 2 * (lam₂ - lam₁) * (Real.sin φ₂ - Real.sin φ₁) ∧
      0 < R ^ 2 * (lam₂ - lam₁) * (Real.sin φ₂ - Real.sin φ₁) := by
  intro D P S L Q u v J areaS areaQ
  have hD_compact : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hD_nonempty : D.Nonempty := ⟨(φ₁, lam₁), ⟨le_rfl, hφ.le⟩, ⟨le_rfl, hlam.le⟩⟩
  have hφ₁' : -(Real.pi / 2) < φ₁ := by linarith
  have hcos_pos : ∀ φ ∈ Set.Icc φ₁ φ₂, 0 < Real.cos φ := fun φ hφm =>
    Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le hφ₁' hφm.1, lt_of_le_of_lt hφm.2 hφ₂⟩
  have hsin_lt : Real.sin φ₁ < Real.sin φ₂ :=
    Real.strictMonoOn_sin ⟨hφ₁'.le, (hφ.trans hφ₂).le⟩ ⟨(hφ₁'.trans hφ).le, hφ₂.le⟩ hφ
  have harea_pos : 0 < R ^ 2 * (lam₂ - lam₁) * (Real.sin φ₂ - Real.sin φ₁) := by
    have h1 : 0 < lam₂ - lam₁ := sub_pos.mpr hlam
    have h2 : 0 < Real.sin φ₂ - Real.sin φ₁ := sub_pos.mpr hsin_lt
    positivity
  -- Smoothness of `P`
  have hP_smooth : ContDiff ℝ ∞ P := by
    let P0 : ℝ × ℝ → (Fin 3 → ℝ) := fun p =>
      ![R * Real.cos p.1 * Real.cos p.2, R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]
    have hP0 : ContDiff ℝ ∞ P0 := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · exact ((contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst)).mul
          (Real.contDiff_cos.comp contDiff_snd))
      · exact ((contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst)).mul
          (Real.contDiff_sin.comp contDiff_snd))
      · exact contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff).comp hP0
  -- Injectivity of `P` on `D`
  have hP_inj : Set.InjOn P D := by
    intro p hp q hq heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) heq
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) heq
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) heq
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at h0 h1 h2
    have hsin_eq : Real.sin p.1 = Real.sin q.1 := mul_left_cancel₀ (ne_of_gt hR) h2
    have hφ_eq : p.1 = q.1 :=
      Real.strictMonoOn_sin.injOn
        ⟨(lt_of_lt_of_le hφ₁' hp.1.1).le, (lt_of_le_of_lt hp.1.2 hφ₂).le⟩
        ⟨(lt_of_lt_of_le hφ₁' hq.1.1).le, (lt_of_le_of_lt hq.1.2 hφ₂).le⟩
        hsin_eq
    have hRc_pos : 0 < R * Real.cos p.1 := mul_pos hR (hcos_pos p.1 hp.1)
    rw [← hφ_eq] at h0 h1
    have hcos_eq : Real.cos p.2 = Real.cos q.2 := mul_left_cancel₀ (ne_of_gt hRc_pos) h0
    have hsin2_eq : Real.sin p.2 = Real.sin q.2 := mul_left_cancel₀ (ne_of_gt hRc_pos) h1
    have hlam_eq : p.2 = q.2 :=
      cos_sin_eq_imp_eq hlam₁ hlam₂ hp.2 hq.2 hcos_eq hsin2_eq
    exact Prod.ext hφ_eq hlam_eq
  -- Compute partial derivatives `u p` and `v p`
  have hP_diff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ P p := fun p =>
    (hP_smooth.differentiable (by decide)).differentiableAt
  have hu_eq : ∀ p : ℝ × ℝ, u p =
      WithLp.toLp 2 ![-R * Real.sin p.1 * Real.cos p.2,
        -R * Real.sin p.1 * Real.sin p.2, R * Real.cos p.1] := by
    intro p
    have hline : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hcomp : HasDerivAt (fun t : ℝ => P (t, p.2)) (fderiv ℝ P p (1, 0)) p.1 :=
      (hP_diff p).hasFDerivAt.comp_hasDerivAt p.1 hline
    have hcoord : HasDerivAt (fun t : ℝ => P (t, p.2))
        (WithLp.toLp 2 ![-R * Real.sin p.1 * Real.cos p.2,
          -R * Real.sin p.1 * Real.sin p.2, R * Real.cos p.1]) p.1 := by
      have h0 : HasDerivAt (fun t : ℝ => R * Real.cos t * Real.cos p.2)
          (-R * Real.sin p.1 * Real.cos p.2) p.1 := by
        convert (((Real.hasDerivAt_cos p.1).const_mul R).mul_const (Real.cos p.2)) using 1
        ring
      have h1 : HasDerivAt (fun t : ℝ => R * Real.cos t * Real.sin p.2)
          (-R * Real.sin p.1 * Real.sin p.2) p.1 := by
        convert (((Real.hasDerivAt_cos p.1).const_mul R).mul_const (Real.sin p.2)) using 1
        ring
      have h2 : HasDerivAt (fun t : ℝ => R * Real.sin t) (R * Real.cos p.1) p.1 :=
        (Real.hasDerivAt_sin p.1).const_mul R
      have hpi : HasDerivAt (fun t : ℝ =>
          ![R * Real.cos t * Real.cos p.2, R * Real.cos t * Real.sin p.2, R * Real.sin t])
          ![-R * Real.sin p.1 * Real.cos p.2,
            -R * Real.sin p.1 * Real.sin p.2, R * Real.cos p.1] p.1 := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        p.1 hpi
    exact hcomp.unique hcoord
  have hv_eq : ∀ p : ℝ × ℝ, v p =
      WithLp.toLp 2 ![-R * Real.cos p.1 * Real.sin p.2,
        R * Real.cos p.1 * Real.cos p.2, 0] := by
    intro p
    have hline : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hcomp : HasDerivAt (fun t : ℝ => P (p.1, t)) (fderiv ℝ P p (0, 1)) p.2 :=
      (hP_diff p).hasFDerivAt.comp_hasDerivAt p.2 hline
    have hcoord : HasDerivAt (fun t : ℝ => P (p.1, t))
        (WithLp.toLp 2 ![-R * Real.cos p.1 * Real.sin p.2,
          R * Real.cos p.1 * Real.cos p.2, 0]) p.2 := by
      have h0 : HasDerivAt (fun t : ℝ => R * Real.cos p.1 * Real.cos t)
          (-R * Real.cos p.1 * Real.sin p.2) p.2 := by
        convert ((Real.hasDerivAt_cos p.2).const_mul (R * Real.cos p.1)) using 1
        ring
      have h1 : HasDerivAt (fun t : ℝ => R * Real.cos p.1 * Real.sin t)
          (R * Real.cos p.1 * Real.cos p.2) p.2 :=
        (Real.hasDerivAt_sin p.2).const_mul (R * Real.cos p.1)
      have h2 : HasDerivAt (fun _ : ℝ => R * Real.sin p.1) 0 p.2 :=
        hasDerivAt_const p.2 _
      have hpi : HasDerivAt (fun t : ℝ =>
          ![R * Real.cos p.1 * Real.cos t, R * Real.cos p.1 * Real.sin t, R * Real.sin p.1])
          ![-R * Real.cos p.1 * Real.sin p.2,
            R * Real.cos p.1 * Real.cos p.2, 0] p.2 := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        p.2 hpi
    exact hcomp.unique hcoord
  -- Jacobian formula `J p = R ^ 2 * Real.cos p.1` on `D`
  have hJ_eq : ∀ p ∈ D, J p = R ^ 2 * Real.cos p.1 := by
    intro p hp
    dsimp [J]
    rw [hu_eq p, hv_eq p, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 3,
        ‖(WithLp.toLp 2
          (crossProduct
            ![-R * Real.sin p.1 * Real.cos p.2,
              -R * Real.sin p.1 * Real.sin p.2, R * Real.cos p.1]
            ![-R * Real.cos p.1 * Real.sin p.2,
              R * Real.cos p.1 * Real.cos p.2, 0]) :
          EuclideanSpace ℝ (Fin 3)) i‖ ^ 2 =
        (R ^ 2 * Real.cos p.1) ^ 2 := by
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
        crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Matrix.cons_val_succ]
      calc
        _ = R ^ 4 * Real.cos p.1 ^ 4 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) +
            R ^ 4 * Real.sin p.1 ^ 2 * Real.cos p.1 ^ 2 *
              (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) ^ 2 := by ring
        _ = R ^ 4 * Real.cos p.1 ^ 2 * (Real.cos p.1 ^ 2 + Real.sin p.1 ^ 2) := by
            rw [Real.cos_sq_add_sin_sq]; ring
        _ = (R ^ 2 * Real.cos p.1) ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (sq_nonneg R) (hcos_pos p.1 hp.1).le)]
  have hJ_ne : ∀ p ∈ D, J p ≠ 0 := fun p hp => by
    rw [hJ_eq p hp]
    exact ne_of_gt (mul_pos (sq_pos_of_pos hR) (hcos_pos p.1 hp.1))
  have hJ_int : IntegrableOn J D (volume.prod volume) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => R ^ 2 * Real.cos p.1) D :=
      (continuous_const.mul (Real.continuous_cos.comp continuous_fst)).continuousOn
    exact (hcont.integrableOn_compact hD_compact).congr_fun
      (fun p hp => (hJ_eq p hp).symm) (measurableSet_Icc.prod measurableSet_Icc)
  -- Bijection `F` from `S` onto `Q` satisfying `F (P p) = L p` on `D`
  have hBij : ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ,
      (∀ p ∈ D, F (P p) = L p) ∧ Set.BijOn F S Q := by
    classical
    refine ⟨fun x => L (Function.invFunOn P D x), ?_, ?_⟩
    · intro p hp
      dsimp only
      rw [hP_inj.leftInvOn_invFunOn hp]
    · have hL_bij : Set.BijOn L D Q := by
        refine ⟨?_, ?_, ?_⟩
        · rintro p ⟨hp1, hp2⟩
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · exact mul_le_mul_of_nonneg_left (sub_le_sub_right hp2.1 lam₀) hR.le
          · exact mul_le_mul_of_nonneg_left (sub_le_sub_right hp2.2 lam₀) hR.le
          · exact mul_le_mul_of_nonneg_left
              (Real.strictMonoOn_sin.monotoneOn
                ⟨hφ₁'.le, (hφ.trans hφ₂).le⟩
                ⟨(lt_of_lt_of_le hφ₁' hp1.1).le, (lt_of_le_of_lt hp1.2 hφ₂).le⟩ hp1.1) hR.le
          · exact mul_le_mul_of_nonneg_left
              (Real.strictMonoOn_sin.monotoneOn
                ⟨(lt_of_lt_of_le hφ₁' hp1.1).le, (lt_of_le_of_lt hp1.2 hφ₂).le⟩
                ⟨(hφ₁'.trans hφ).le, hφ₂.le⟩ hp1.2) hR.le
        · intro p hp q hq heq
          have hx := congrArg Prod.fst heq
          have hy := congrArg Prod.snd heq
          dsimp [L] at hx hy
          have hlam_eq : p.2 = q.2 := by
            have := mul_left_cancel₀ (ne_of_gt hR) hx
            linarith
          have hsin_eq : Real.sin p.1 = Real.sin q.1 := mul_left_cancel₀ (ne_of_gt hR) hy
          have hφ_eq : p.1 = q.1 :=
            Real.strictMonoOn_sin.injOn
              ⟨(lt_of_lt_of_le hφ₁' hp.1.1).le, (lt_of_le_of_lt hp.1.2 hφ₂).le⟩
              ⟨(lt_of_lt_of_le hφ₁' hq.1.1).le, (lt_of_le_of_lt hq.1.2 hφ₂).le⟩
              hsin_eq
          exact Prod.ext hφ_eq hlam_eq
        · rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
          have hlam_mem : x / R + lam₀ ∈ Set.Icc lam₁ lam₂ := by
            constructor
            · exact sub_le_iff_le_add.mp ((le_div_iff₀ hR).mpr (by linarith))
            · exact le_sub_iff_add_le.mp ((div_le_iff₀ hR).mpr (by linarith))
          have hsin_mem : y / R ∈ Set.Icc (Real.sin φ₁) (Real.sin φ₂) := by
            constructor
            · rw [le_div_iff₀ hR]; linarith
            · rw [div_le_iff₀ hR]; linarith
          obtain ⟨φ, hφm, hφsin⟩ :=
            intermediate_value_Icc hφ.le Real.continuous_sin.continuousOn hsin_mem
          refine ⟨(φ, x / R + lam₀), ⟨hφm, hlam_mem⟩, ?_⟩
          apply Prod.ext
          · dsimp [L]
            field_simp [ne_of_gt hR]
            ring
          · dsimp [L]
            rw [hφsin]
            field_simp [ne_of_gt hR]
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        dsimp only
        rw [hP_inj.leftInvOn_invFunOn hp]
        exact hL_bij.mapsTo hp
      · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ heq
        dsimp only at heq
        rw [hP_inj.leftInvOn_invFunOn hp, hP_inj.leftInvOn_invFunOn hq] at heq
        rw [hL_bij.injOn hp hq heq]
      · intro y hy
        obtain ⟨p, hp, rfl⟩ := hL_bij.surjOn hy
        exact ⟨P p, ⟨p, hp, rfl⟩, by dsimp only; rw [hP_inj.leftInvOn_invFunOn hp]⟩
  -- Area computation: `areaQ = R ^ 2 * (lam₂ - lam₁) * (sin φ₂ - sin φ₁)`
  have hareaQ : areaQ = R ^ 2 * (lam₂ - lam₁) * (Real.sin φ₂ - Real.sin φ₁) := by
    dsimp [areaQ, Q]
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (by nlinarith),
      ENNReal.toReal_ofReal (by nlinarith)]
    ring
  -- Area computation: `areaS = areaQ`
  have hareaS : areaS = areaQ := by
    rw [hareaQ]
    dsimp [areaS, D]
    rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hJ_eq]
    have hprod := setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun φ : ℝ => R ^ 2 * Real.cos φ) (fun _ : ℝ => (1 : ℝ))
      (Set.Icc φ₁ φ₂) (Set.Icc lam₁ lam₂)
    simp only [mul_one] at hprod
    rw [hprod]
    have hIφ : ∫ φ in Set.Icc φ₁ φ₂, R ^ 2 * Real.cos φ =
        R ^ 2 * (Real.sin φ₂ - Real.sin φ₁) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hφ.le,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => Real.hasDerivAt_sin t)
          (Real.continuous_cos.intervalIntegrable _ _)]
    have hIlam : ∫ _ in Set.Icc lam₁ lam₂, (1 : ℝ) = lam₂ - lam₁ := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    rw [hIφ, hIlam]
    ring
  exact ⟨hD_compact, hP_smooth, hP_inj, hJ_ne, hJ_int, hBij, hareaS, hareaQ, harea_pos⟩

end WantedExt.EarthScience
