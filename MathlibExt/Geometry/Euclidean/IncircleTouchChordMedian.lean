/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import MathlibExt.Geometry.Euclidean.IncircleTangentLengths

/-!
# The touch chord, the median and the inradius to a side concur

Proves Yufei Zhao's Lemma 7: in a nondegenerate triangle $ABC$, the touch chord $EF$, the
inradius line $DI$, and the median $AM$ concur at the explicit point
$N = \frac{b}{b+c} E + \frac{c}{b+c} F$ with barycentric coordinates $(a, s - a, s - a) / (b + c)$,
where $a = BC$, $b = CA$, $c = AB$, and $s = (a + b + c) / 2$.

## References

* Yufei Zhao, *Lemmas in Euclidean Geometry*, IMO training notes (2007), Lemma 7.
-/

open AffineSubspace
open scoped Affine BigOperators

namespace Affine.Triangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma lineMap_vsub_left_ref (p q o : P) (r : ℝ) :
    AffineMap.lineMap p q r -ᵥ o = (1 - r) • (p -ᵥ o : V) + r • (q -ᵥ o : V) := by
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right q p o]
  module

private lemma vsub_eq_dist_ratio_smul_of_sbtw {p x q : P} (h : Sbtw ℝ p x q) :
    x -ᵥ p = (dist p x / dist p q) • (q -ᵥ p : V) := by
  obtain ⟨r, hr, hx⟩ := h.mem_image_Ioo
  have hpq : dist p q ≠ 0 := (dist_pos.mpr h.left_ne_right).ne'
  have hd : dist p x = r * dist p q := by
    rw [← hx, dist_comm p (AffineMap.lineMap p q r), dist_eq_norm_vsub V,
      AffineMap.lineMap_apply, vadd_vsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1.le,
      ← dist_eq_norm_vsub V, dist_comm q p]
  rw [hd, mul_div_cancel_right₀ _ hpq, ← hx, AffineMap.lineMap_apply, vadd_vsub]

private lemma incenter_vsub_zero (t : Triangle ℝ P) :
    let a := dist (t.points 1) (t.points 2)
    let b := dist (t.points 2) (t.points 0)
    let c := dist (t.points 0) (t.points 1)
    t.incenter -ᵥ t.points 0 =
      (b / (a + b + c)) • (t.points 1 -ᵥ t.points 0 : V) +
        (c / (a + b + c)) • (t.points 2 -ᵥ t.points 0 : V) := by
  intro a b c
  let w := t.excenterWeights ∅
  have ha : 0 < a := dist_pos.mpr (t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hb : 0 < b := dist_pos.mpr (t.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  have hc : 0 < c := dist_pos.mpr (t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have habc : 0 < a + b + c := by linarith
  have harea₀ : t.volume = 2⁻¹ * t.height 0 * a :=
    t.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have harea₁ : t.volume = 2⁻¹ * t.height 1 * b :=
    t.volume_eq_height_mul (i₁ := 1) (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide)
  have harea₂ : t.volume = 2⁻¹ * t.height 2 * c :=
    t.volume_eq_height_mul (i₁ := 2) (i₂ := 0) (i₃ := 1) (by decide) (by decide) (by decide)
  have hinv₀₁ : (t.height 0)⁻¹ * b = (t.height 1)⁻¹ * a := by
    rw [inv_mul_eq_div, inv_mul_eq_div,
      div_eq_div_iff (t.height_pos 0).ne' (t.height_pos 1).ne']
    nlinarith only [harea₀, harea₁]
  have hinv₀₂ : (t.height 0)⁻¹ * c = (t.height 2)⁻¹ * a := by
    rw [inv_mul_eq_div, inv_mul_eq_div,
      div_eq_div_iff (t.height_pos 0).ne' (t.height_pos 2).ne']
    nlinarith only [harea₀, harea₂]
  have hw₀₁ : w 0 * b = w 1 * a := by
    simp only [w, Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul,
      Simplex.excenterWeightsUnnorm_empty_apply, mul_assoc, hinv₀₁]
  have hw₀₂ : w 0 * c = w 2 * a := by
    simp only [w, Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul,
      Simplex.excenterWeightsUnnorm_empty_apply, mul_assoc, hinv₀₂]
  have hsum : w 0 + w 1 + w 2 = 1 := by
    simpa [Fin.sum_univ_three] using t.excenterExists_empty.sum_excenterWeights_eq_one
  have hw₁ : w 1 = b / (a + b + c) := by
    rw [eq_div_iff habc.ne']
    have h1 : w 1 * a = w 0 * b := hw₀₁.symm
    have h2 : w 2 * a = w 0 * c := hw₀₂.symm
    have h3 : (w 0 + w 1 + w 2) * a = a := by rw [hsum, one_mul]
    have h4 : w 0 * (a + b + c) = a := by linarith
    have h5 : w 1 * a * (a + b + c) = a * b := by
      calc w 1 * a * (a + b + c) = w 0 * b * (a + b + c) := by rw [h1]
        _ = (w 0 * (a + b + c)) * b := by ring
        _ = a * b := by rw [h4]
    nlinarith
  have hw₂ : w 2 = c / (a + b + c) := by
    rw [eq_div_iff habc.ne']
    have h1 : w 1 * a = w 0 * b := hw₀₁.symm
    have h2 : w 2 * a = w 0 * c := hw₀₂.symm
    have h3 : (w 0 + w 1 + w 2) * a = a := by rw [hsum, one_mul]
    have h4 : w 0 * (a + b + c) = a := by linarith
    have h5 : w 2 * a * (a + b + c) = a * c := by
      calc w 2 * a * (a + b + c) = w 0 * c * (a + b + c) := by rw [h2]
        _ = (w 0 * (a + b + c)) * c := by ring
        _ = a * c := by rw [h4]
    nlinarith
  rw [t.incenter_eq_affineCombination,
    ← Finset.sum_smul_vsub_const_eq_affineCombination_vsub (s := Finset.univ) (k := ℝ)
      (w := w) (p₁ := t.points) (p₂ := t.points 0)
      t.excenterExists_empty.sum_excenterWeights_eq_one,
    Fin.sum_univ_three, vsub_self, smul_zero, zero_add, hw₁, hw₂]

/-- **The touch chord, the median and the inradius to a side concur.**
Let `ABC` be a nondegenerate triangle in a two-dimensional real Euclidean affine space.
Let its incircle have center `I` and touch `BC`, `CA`, `AB` at `D`, `E`, `F`, respectively,
and let `M` be the midpoint of `BC`. There exists a point on all three whole lines
`EF`, `DI`, and `AM`, including when `AB` and `AC` have equal lengths.

Source: Yufei Zhao, *Lemmas in Euclidean Geometry*, IMO training notes (2007), Lemma 7,
https://yufeizhao.com/olympiad/geolemmas.pdf. -/
public theorem touchChord_inradius_median_concur
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (t : Triangle ℝ P) :
    ∃ N : P,
      N ∈ line[ℝ, t.touchpoint ∅ 1, t.touchpoint ∅ 2] ∧
      N ∈ line[ℝ, t.touchpoint ∅ 0, t.incenter] ∧
      N ∈ line[ℝ, t.points 0, midpoint ℝ (t.points 1) (t.points 2)] := by
  let A := t.points 0
  let B := t.points 1
  let C := t.points 2
  let D := t.touchpoint ∅ 0
  let E := t.touchpoint ∅ 1
  let F := t.touchpoint ∅ 2
  let M := midpoint ℝ B C
  let a := dist B C
  let b := dist C A
  let c := dist A B
  let s := (a + b + c) / 2
  let u : V := B -ᵥ A
  let v : V := C -ᵥ A
  have ha : 0 < a := dist_pos.mpr (t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hb : 0 < b := dist_pos.mpr (t.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  have hc : 0 < c := dist_pos.mpr (t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have hbc : 0 < b + c := by linarith
  have habc : 0 < a + b + c := by linarith
  have hAE : dist A E = s - a := by
    simpa [A, E, a, b, c, s, Fin.sum_univ_three] using
      t.dist_touchpoint_eq_semiperimeter_sub 0 1 (by decide)
  have hAF : dist A F = s - a := by
    simpa [A, F, a, b, c, s, Fin.sum_univ_three] using
      t.dist_touchpoint_eq_semiperimeter_sub 0 2 (by decide)
  have hBD : dist B D = s - b := by
    simpa [B, D, a, b, c, s, Fin.sum_univ_three] using
      t.dist_touchpoint_eq_semiperimeter_sub 1 0 (by decide)
  have hE_vsub : E -ᵥ A = ((s - a) / b) • v := by
    have hsbtw : Sbtw ℝ A E C :=
      t.sbtw_touchpoint_empty (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide) (by decide)
    have hv := vsub_eq_dist_ratio_smul_of_sbtw hsbtw
    rw [hAE, dist_comm A C] at hv
    exact hv
  have hF_vsub : F -ᵥ A = ((s - a) / c) • u := by
    have hsbtw : Sbtw ℝ A F B :=
      t.sbtw_touchpoint_empty (i₁ := 0) (i₂ := 2) (i₃ := 1)
        (by decide) (by decide) (by decide)
    have hv := vsub_eq_dist_ratio_smul_of_sbtw hsbtw
    rw [hAF] at hv
    exact hv
  have hD_vsub : D -ᵥ A = ((s - c) / a) • u + ((s - b) / a) • v := by
    have hsbtw : Sbtw ℝ B D C :=
      t.sbtw_touchpoint_empty (i₁ := 1) (i₂ := 0) (i₃ := 2)
        (by decide) (by decide) (by decide)
    have hv := vsub_eq_dist_ratio_smul_of_sbtw hsbtw
    rw [hBD] at hv
    have hCB : C -ᵥ B = v - u := (vsub_sub_vsub_cancel_right C B A).symm
    have hDA : D -ᵥ A = (D -ᵥ B) + u := (vsub_add_vsub_cancel D B A).symm
    have hcoef : (1 : ℝ) - (s - b) / a = (s - c) / a := by
      have ha' : a ≠ 0 := ha.ne'
      simp only [s]; field_simp; ring
    rw [hDA, hv, hCB]
    calc ((s - b) / a) • (v - u) + u
        = (1 - (s - b) / a) • u + ((s - b) / a) • v := by module
      _ = ((s - c) / a) • u + ((s - b) / a) • v := by rw [hcoef]
  have hI_vsub : t.incenter -ᵥ A = (b / (a + b + c)) • u + (c / (a + b + c)) • v :=
    incenter_vsub_zero t
  have hM_vsub : M -ᵥ A = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by
    simpa only [M, u, v, invOf_eq_inv, one_div] using midpoint_vsub (R := ℝ) B C A
  let N : P := AffineMap.lineMap E F (c / (b + c))
  have hN_vsub : N -ᵥ A = ((s - a) / (b + c)) • u + ((s - a) / (b + c)) • v := by
    rw [lineMap_vsub_left_ref, hE_vsub, hF_vsub, smul_smul, smul_smul]
    have h1 : (1 - c / (b + c)) * ((s - a) / b) = (s - a) / (b + c) := by
      have hb' : b ≠ 0 := hb.ne'
      have hbc' : b + c ≠ 0 := hbc.ne'
      field_simp; ring
    have h2 : c / (b + c) * ((s - a) / c) = (s - a) / (b + c) := by
      have hc' : c ≠ 0 := hc.ne'
      have hbc' : b + c ≠ 0 := hbc.ne'
      field_simp
    rw [h1, h2, add_comm]
  refine ⟨N, AffineMap.lineMap_mem_affineSpan_pair (c / (b + c)) E F, ?_, ?_⟩
  · have hDI : AffineMap.lineMap D t.incenter ((a + b + c) / (b + c)) = N := by
      rw [← vsub_eq_zero_iff_eq]
      have hsub : AffineMap.lineMap D t.incenter ((a + b + c) / (b + c)) -ᵥ A = N -ᵥ A := by
        rw [lineMap_vsub_left_ref, hD_vsub, hI_vsub, hN_vsub]
        have hu : (1 - (a + b + c) / (b + c)) * ((s - c) / a) +
            (a + b + c) / (b + c) * (b / (a + b + c)) = (s - a) / (b + c) := by
          have ha' : a ≠ 0 := ha.ne'
          have hbc' : b + c ≠ 0 := hbc.ne'
          have habc' : a + b + c ≠ 0 := habc.ne'
          simp only [s]; field_simp; ring
        have hv : (1 - (a + b + c) / (b + c)) * ((s - b) / a) +
            (a + b + c) / (b + c) * (c / (a + b + c)) = (s - a) / (b + c) := by
          have ha' : a ≠ 0 := ha.ne'
          have hbc' : b + c ≠ 0 := hbc.ne'
          have habc' : a + b + c ≠ 0 := habc.ne'
          simp only [s]; field_simp; ring
        calc (1 - (a + b + c) / (b + c)) • (((s - c) / a) • u + ((s - b) / a) • v) +
              ((a + b + c) / (b + c)) • ((b / (a + b + c)) • u + (c / (a + b + c)) • v)
            = ((1 - (a + b + c) / (b + c)) * ((s - c) / a) +
                (a + b + c) / (b + c) * (b / (a + b + c))) • u +
              ((1 - (a + b + c) / (b + c)) * ((s - b) / a) +
                (a + b + c) / (b + c) * (c / (a + b + c))) • v := by module
          _ = ((s - a) / (b + c)) • u + ((s - a) / (b + c)) • v := by rw [hu, hv]
      rw [← vsub_sub_vsub_cancel_right _ N A, hsub, sub_self]
    rw [← hDI]
    exact AffineMap.lineMap_mem_affineSpan_pair ((a + b + c) / (b + c)) D t.incenter
  · have hAM : AffineMap.lineMap A M (2 * (s - a) / (b + c)) = N := by
      rw [← vsub_eq_zero_iff_eq]
      have hsub : AffineMap.lineMap A M (2 * (s - a) / (b + c)) -ᵥ A = N -ᵥ A := by
        rw [lineMap_vsub_left_ref, vsub_self, smul_zero, zero_add, hM_vsub, hN_vsub]
        have hcoef : 2 * (s - a) / (b + c) * (1 / 2) = (s - a) / (b + c) := by ring
        rw [smul_add, smul_smul, smul_smul, hcoef]
      rw [← vsub_sub_vsub_cancel_right _ N A, hsub, sub_self]
    rw [← hAM]
    exact AffineMap.lineMap_mem_affineSpan_pair (2 * (s - a) / (b + c)) A M

end Affine.Triangle
