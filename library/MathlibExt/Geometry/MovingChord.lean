/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import MathlibExt.Geometry.Euclidean.SimsonWallace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The signed Jacobian of a chord map with moving contact

Differentiate the vanishing area of the chord and contact displacement. This does not
require a differentiable choice of the interpolation parameter. The chord and its quarter
turn give an area test that also works when the chord is a diameter.
-/

open Filter Set
open scoped RealInnerProductSpace EuclideanSpace Topology

namespace MovingChord

local notation "V" => EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev orient : Orientation ℝ V (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

-- Differentiate the collinearity identity before substituting the contact parameter at x.
private theorem chord_transverse {F Z : V → V} {x : V} {q : ℝ}
    (hF : DifferentiableAt ℝ F x) (hZ : DifferentiableAt ℝ Z x)
    (hline : (fun u ↦ orient.areaForm (F u - u) (Z u - u)) =ᶠ[𝓝 x] fun _ ↦ 0)
    (hq : Z x - x = q • (F x - x))
    (hpar : ∀ v, ∃ c : ℝ, fderiv ℝ Z x v = c • (F x - x)) (v : V) :
    q * orient.areaForm (F x - x) (fderiv ℝ F x v) = (q - 1) * orient.areaForm (F x - x) v := by
  have hf := hF.hasFDerivAt.sub (hasFDerivAt_id (𝕜 := ℝ) x)
  have hz := hZ.hasFDerivAt.sub (hasFDerivAt_id (𝕜 := ℝ) x)
  have hd := (orient.areaForm'.hasFDerivAt.comp x hf).clm_apply hz
  have hzero := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hline
  have hv := DFunLike.congr_fun (hd.unique hzero) v
  change orient.areaForm (F x - x) (fderiv ℝ Z x v - v) +
    orient.areaForm (fderiv ℝ F x v - v) (Z x - x) = 0 at hv
  obtain ⟨c, hc⟩ := hpar v
  rw [hc, hq, orient.areaForm_swap (fderiv ℝ F x v - v)] at hv
  generalize F x - x = d at hv ⊢
  simp [map_sub] at hv
  linarith only [hv]

private theorem radial {F : V → V} {x : V} (hF : DifferentiableAt ℝ F x)
    (heq : (fun u ↦ ‖F u‖ ^ 2) =ᶠ[𝓝 x] fun u ↦ ‖u‖ ^ 2) (v : V) :
    ⟪F x, fderiv ℝ F x v⟫ = ⟪x, v⟫ := by
  have h := hF.hasFDerivAt.norm_sq.unique
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_of_eventuallyEq heq)
  have hv := DFunLike.congr_fun h v
  simp [two_smul] at hv
  linarith only [hv]

-- The derivative preserves the chord line. The radial equation fixes its multiplier at −1.
private theorem chord_reversal {x y : V} (A : V →L[ℝ] V) (hne : y ≠ x) (hn : ‖y‖ = ‖x‖)
    (hrad : ⟪y, A (y - x)⟫ = ⟪x, y - x⟫)
    (hline : orient.areaForm (y - x) (A (y - x)) = 0) : A (y - x) = -(y - x) := by
  have hop : ⟪x, y - x⟫ = -⟪y, y - x⟫ := by
    rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hn, real_inner_comm x y]
    ring
  have hy : ⟪y, y - x⟫ ≠ 0 := by
    intro h
    apply (inner_self_ne_zero (𝕜 := ℝ)).mpr (sub_ne_zero.mpr hne)
    rw [inner_sub_left, hop, h, neg_zero, sub_zero]
  obtain ⟨c, hc⟩ :=
    Affine.Simplex.exists_smul_of_areaForm_zero orient (sub_ne_zero.mpr hne) hline
  rw [← hc, real_inner_smul_right, hop] at hrad
  have hneg : c = -1 := mul_right_cancel₀ hy (by rw [hrad, neg_one_mul])
  rw [← hc, hneg, neg_one_smul]

private theorem det_of_chord (A : V →L[ℝ] V) {d : V} {q : ℝ} (hd : d ≠ 0) (hq : 0 < q)
    (hflip : A d = -d)
    (ht : ∀ v, q * orient.areaForm d (A v) = (q - 1) * orient.areaForm d v) :
    LinearMap.det A.toLinearMap = (1 - q) / q := by
  let w := orient.rightAngleRotation d
  have ha : orient.areaForm d w ≠ 0 := by
    rw [show w = orient.rightAngleRotation d from rfl, orient.areaForm_rightAngleRotation_right]
    exact inner_self_ne_zero.mpr hd
  have hdet : orient.areaForm (A d) (A w) = LinearMap.det A.toLinearMap * orient.areaForm d w := by
    rw [orient.areaForm_to_volumeForm, orient.areaForm_to_volumeForm,
      orient.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl, ← Module.Basis.det_comp]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hflip, map_neg, LinearMap.neg_apply] at hdet
  apply (eq_div_iff hq.ne').mpr
  apply mul_right_cancel₀ ha
  linear_combination -q * hdet - ht w

/-- Let `F` send each point `u` of an open set in the Euclidean plane to a distinct point
of the same norm, and let `Z u` lie strictly between `u` and `F u`. If both maps are
differentiable at `x` in that set and the image of `DZ(x)` lies along `F x - x`, then the
signed determinant of `DF(x)` equals the distance from `F x` to `Z x` divided by the distance
from `x` to `Z x`. The values of the maps outside the open set are unrestricted.

Source: derived here. -/
public theorem signed_chord_determinant (U : Set V) (F Z : V → V) (x : V)
    (hU : IsOpen U) (hx : x ∈ U)
    (h : ∀ u ∈ U, ‖F u‖ = ‖u‖ ∧ F u ≠ u ∧
      ∃ q ∈ Ioo (0 : ℝ) 1, Z u = (1 - q) • u + q • F u)
    (hF : DifferentiableAt ℝ F x) (hZ : DifferentiableAt ℝ Z x)
    (hpar : ∀ v, ∃ c : ℝ, fderiv ℝ Z x v = c • (F x - x)) :
    LinearMap.det (fderiv ℝ F x).toLinearMap = ‖F x - Z x‖ / ‖x - Z x‖ := by
  obtain ⟨hn, hne, q, hq, hz⟩ := h x hx
  have hd := sub_ne_zero.mpr hne
  have hs : Z x - x = q • (F x - x) := by rw [hz]; module
  have ht : F x - Z x = (1 - q) • (F x - x) := by rw [hz]; module
  have heq : (fun u ↦ ‖F u‖ ^ 2) =ᶠ[𝓝 x] fun u ↦ ‖u‖ ^ 2 := by
    filter_upwards [hU.mem_nhds hx] with u hu using congrArg (· ^ 2) (h u hu).1
  have hline : (fun u ↦ orient.areaForm (F u - u) (Z u - u)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hU.mem_nhds hx] with u hu
    obtain ⟨p, _, hp⟩ := (h u hu).2.2
    have hz' : Z u - u = p • (F u - u) := by rw [hp]; module
    rw [hz', map_smul, orient.areaForm_apply_self, smul_zero]
  have htrans := chord_transverse hF hZ hline hs hpar
  have hflip : fderiv ℝ F x (F x - x) = -(F x - x) := by
    apply chord_reversal _ hne hn (radial hF heq _)
    have hzero := htrans (F x - x)
    rw [orient.areaForm_apply_self, mul_zero] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hq.1.ne'
  rw [det_of_chord _ hd hq.1 hflip htrans, ht, norm_sub_rev x (Z x), hs,
    norm_smul_of_nonneg (sub_nonneg.mpr hq.2.le), norm_smul_of_nonneg hq.1.le,
    mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hd)]

end MovingChord
