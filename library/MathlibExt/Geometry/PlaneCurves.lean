/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.HopfUmlaufsatz

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tangent angles and the congruence theorem for plane curves

We work with curves `γ : ℝ → ℝ²` in the Euclidean plane, using the conventions of
`MathlibExt.Geometry.HopfUmlaufsatz` (`Plane`, `velocity`, `det2`, `IsTangentAngleLift`,
`signedCurvature`). A curve is *regular* when its velocity never vanishes.

* A continuous tangent angle of `γ` is a continuous `θ : ℝ → ℝ` with
  `γ'(t) = ‖γ'(t)‖ (cos θ(t), sin θ(t))` (`PlaneCurve.IsContinuousTangentAngle`). A regular curve
  with continuous velocity has one, obtained by lifting the unit tangent through the covering map
  `ℝ → S¹` (`PlaneCurve.exists_isContinuousTangentAngle`), and two of them differ by a constant
  integer multiple of `2π` (`PlaneCurve.IsContinuousTangentAngle.exists_int_eq_add`).
* If the velocity of a regular curve is periodic with period `L`, then `θ(t + L) - θ(t)` is the
  same integer multiple of `2π` for every `t` and every continuous tangent angle `θ`: the rotation
  index is an integer (`PlaneCurve.exists_int_tangentAngle_add_sub`).
* For a unit-speed `C²` curve, every continuous tangent angle is continuously differentiable, with
  derivative the signed curvature `det(γ', γ'')`; in particular it is a tangent-angle lift in the
  sense of `IsTangentAngleLift`, and such lifts exist
  (`PlaneCurve.IsContinuousTangentAngle.hasDerivAt`,
  `PlaneCurve.IsContinuousTangentAngle.isTangentAngleLift`,
  `PlaneCurve.exists_isTangentAngleLift`, `PlaneCurve.signedCurvature_eq_det2`). Combined with
  `hopf_umlaufsatz`: if `r` is of class `C²`, `2π`-periodic, injective on `[0, 2π)`, of unit speed
  (so of length `2π` over a period) and of positive signed area `½∫₀^{2π} det(r, r') > 0`, then
  `∫₀^{2π} det(r', r'') = 2π` (`PlaneCurve.integral_det2_velocity_eq_two_pi`).
* Two unit-speed `C²` curves have the same signed curvature `det(γ', γ'')` at every parameter if
  and only if one is obtained from the other by a rotation followed by a translation
  (`PlaneCurve.det2_velocity_eq_iff_exists_rotation`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Theorem 1.5 (stated there for
  smooth curves on a compact interval `[a, b]`; here for `C²` curves on all of `ℝ`), Theorem 1.6
  (total curvature, for the integral corollary), and Chapter 9 (tangent angle functions and the
  rotation index; Problem 9-12).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology Complex
open scoped Real ComplexConjugate
open MathlibExt.Geometry.HopfUmlaufsatzWanted.Geometry.HopfUmlaufsatz

namespace PlaneCurve

/-! ### Identification of the plane with `ℂ` -/

/-- The identification of the Euclidean plane with `ℂ`, `(x, y) ↦ x + y i`. -/
private noncomputable def toC : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private theorem toC_apply (v : Plane) : toC v = (v 0 : ℂ) + (v 1 : ℂ) * I :=
  Complex.orthonormalBasisOneI_repr_symm_apply v

private theorem toC_cos_sin (θ : ℝ) : toC !₂[Real.cos θ, Real.sin θ] = (Circle.exp θ : ℂ) := by
  rw [toC_apply, Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

private theorem det2_eq (u v : Plane) : det2 u v = (conj (toC u) * toC v).im := by
  simp only [det2, toC_apply]
  simp
  ring

/-- For a nonzero vector `v`, `v = ‖v‖ (cos θ, sin θ)` exactly when the unit vector of `v` is
`e^{iθ}`. -/
private theorem eq_norm_smul_iff {v : Plane} (hv : v ≠ 0) (θ : ℝ) :
    v = ‖v‖ • !₂[Real.cos θ, Real.sin θ] ↔ (Circle.exp θ : ℂ) = toC v / (‖v‖ : ℂ) := by
  have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
  rw [← toC.injective.eq_iff, map_smul, toC_cos_sin, Complex.real_smul, eq_div_iff hn, eq_comm,
    mul_comm]

/-! ### Continuous tangent angles -/

/-- A **continuous tangent angle** of a plane curve `γ : ℝ → ℝ²` is a continuous function
`θ : ℝ → ℝ` such that the velocity of `γ` is `γ'(t) = ‖γ'(t)‖ (cos θ(t), sin θ(t))` for every
`t ∈ ℝ`. Where the velocity does not vanish, `θ(t)` is an angle of the unit tangent vector; where
it vanishes, the condition places no constraint on `θ(t)`. -/
def IsContinuousTangentAngle (γ : ℝ → Plane) (θ : ℝ → ℝ) : Prop :=
  Continuous θ ∧ ∀ t, velocity γ t = ‖velocity γ t‖ • !₂[Real.cos (θ t), Real.sin (θ t)]

private theorem isContinuousTangentAngle_iff {γ : ℝ → Plane} (hreg : ∀ t, velocity γ t ≠ 0)
    {θ : ℝ → ℝ} : IsContinuousTangentAngle γ θ ↔
      Continuous θ ∧ ∀ t, (Circle.exp (θ t) : ℂ) = toC (velocity γ t) / (‖velocity γ t‖ : ℂ) := by
  simp only [IsContinuousTangentAngle, eq_norm_smul_iff (hreg _)]

/-- The unit tangent of a regular curve with continuous velocity, as a continuous map to the
circle. -/
private noncomputable def unitTangent {γ : ℝ → Plane} (hγ : Continuous (velocity γ))
    (hreg : ∀ t, velocity γ t ≠ 0) : C(ℝ, Circle) where
  toFun t := ⟨toC (velocity γ t) / (‖velocity γ t‖ : ℂ), by simp [Submonoid.unitSphere, hreg t]⟩
  continuous_toFun := ((toC.continuous.comp hγ).div (by fun_prop)
    fun t => by simpa using hreg t).subtype_mk _

/-- Let `γ : ℝ → ℝ²` be a plane curve whose velocity is continuous and never vanishes. Then `γ`
has a continuous tangent angle: a continuous `θ : ℝ → ℝ` with
`γ'(t) = ‖γ'(t)‖ (cos θ(t), sin θ(t))` for all `t`. -/
theorem exists_isContinuousTangentAngle {γ : ℝ → Plane} (hγ : Continuous (velocity γ))
    (hreg : ∀ t, velocity γ t ≠ 0) : ∃ θ, IsContinuousTangentAngle γ θ := by
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (unitTangent hγ hreg 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts (unitTangent hγ hreg) 0 θ₀ hθ₀
  exact ⟨F, (isContinuousTangentAngle_iff hreg).2
    ⟨F.continuous, fun t => congrArg Subtype.val (congrFun hF t)⟩⟩

/-- Let `γ : ℝ → ℝ²` be a plane curve whose velocity never vanishes. Any two continuous tangent
angles `θ₁`, `θ₂` of `γ` differ by a constant integer multiple of `2π`: there is `k : ℤ` with
`θ₂(t) = θ₁(t) + 2πk` for all `t`. -/
theorem IsContinuousTangentAngle.exists_int_eq_add {γ : ℝ → Plane}
    (hreg : ∀ t, velocity γ t ≠ 0) {θ₁ θ₂ : ℝ → ℝ} (h₁ : IsContinuousTangentAngle γ θ₁)
    (h₂ : IsContinuousTangentAngle γ θ₂) : ∃ k : ℤ, ∀ t, θ₂ t = θ₁ t + 2 * π * k := by
  rw [isContinuousTangentAngle_iff hreg] at h₁ h₂
  have h t : Circle.exp (θ₂ t) = Circle.exp (θ₁ t) := Circle.ext ((h₂.2 t).trans (h₁.2 t).symm)
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (h 0)
  refine ⟨k, congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq h₂.1
    (h₁.1.add continuous_const) (funext fun t => ?_) 0 (by rw [hk]; ring))⟩
  simp [h, Circle.exp_add, Circle.exp_two_pi_mul_int]

/-- Let `γ : ℝ → ℝ²` be a plane curve whose velocity never vanishes and is periodic with period
`L` (`γ'(t + L) = γ'(t)` for all `t`). Then there is an integer `k` such that every continuous
tangent angle `θ` of `γ` satisfies `θ(t + L) - θ(t) = 2πk` for every `t`. When `γ` has a continuous
tangent angle (for instance when its velocity is continuous,
`PlaneCurve.exists_isContinuousTangentAngle`), `k` is unique: it is the rotation index of `γ` over
a period. Otherwise the statement holds for every `k`. -/
theorem exists_int_tangentAngle_add_sub {γ : ℝ → Plane} (hreg : ∀ t, velocity γ t ≠ 0) {L : ℝ}
    (hper : ∀ t, velocity γ (t + L) = velocity γ t) :
    ∃ k : ℤ, ∀ θ, IsContinuousTangentAngle γ θ → ∀ t, θ (t + L) - θ t = 2 * π * k := by
  by_cases hex : ∃ θ, IsContinuousTangentAngle γ θ
  swap
  · exact ⟨0, fun θ hθ => absurd ⟨θ, hθ⟩ hex⟩
  obtain ⟨θ₀, hθ₀⟩ := hex
  have hshift : IsContinuousTangentAngle γ fun t => θ₀ (t + L) :=
    ⟨hθ₀.1.comp (continuous_id.add continuous_const), fun t => by
      rw [← hper t]; exact hθ₀.2 (t + L)⟩
  obtain ⟨k, hk⟩ := hθ₀.exists_int_eq_add hreg hshift
  refine ⟨k, fun θ hθ t => ?_⟩
  obtain ⟨m, hm⟩ := hθ₀.exists_int_eq_add hreg hθ
  rw [hm, hm, hk]
  ring

/-! ### Unit-speed curves of class `C²` -/

section UnitSpeed

variable {γ : ℝ → Plane}

private theorem hasDerivAt_velocity (hγ : ContDiff ℝ 2 γ) (t : ℝ) :
    HasDerivAt (velocity γ) (deriv (velocity γ) t) t :=
  ((hγ.differentiable_deriv_two) t).hasDerivAt

private theorem continuous_det2 (hγ : ContDiff ℝ 2 γ) :
    Continuous fun t => det2 (velocity γ t) (deriv (velocity γ) t) := by
  have h1 : Continuous (velocity γ) := hγ.continuous_deriv (by norm_num)
  have h2 : Continuous (deriv (velocity γ)) :=
    (hγ.deriv' (n := 1)).continuous_deriv le_rfl
  simp only [det2]
  fun_prop

/-- Let `γ : ℝ → ℝ²` be a unit-speed curve of class `C²`, and let `θ` be a continuous tangent angle
of `γ`. Then `θ` is differentiable, and its derivative at `t` is the signed curvature
`det(γ'(t), γ''(t))` of `γ`, where `det(u, v) = u₀ v₁ - u₁ v₀`. -/
theorem IsContinuousTangentAngle.hasDerivAt (hγ : ContDiff ℝ 2 γ)
    (hunit : ∀ t, ‖velocity γ t‖ = 1) {θ : ℝ → ℝ} (hθ : IsContinuousTangentAngle γ θ) (t : ℝ) :
    HasDerivAt θ (det2 (velocity γ t) (deriv (velocity γ) t)) t := by
  have hw s : toC (velocity γ s) = Circle.exp (θ s) := by
    rw [hθ.2 s, hunit s, one_smul, toC_cos_sin]
  have h1 : conj (toC (velocity γ t)) * toC (velocity γ t) = 1 := by
    rw [Complex.conj_mul', toC.norm_map, hunit t]; simp
  -- near `t`, `θ` is `θ t` plus the argument of `conj γ'(t) * γ'`
  have hd := (((toC.toContinuousLinearEquiv.hasFDerivAt (x := velocity γ t)).comp_hasDerivAt t
    (hasDerivAt_velocity hγ t)).const_mul (conj (toC (velocity γ t)))).clog_real
      (by simp [h1])
  have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd).const_add (θ t)
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, h1, div_one, Complex.imCLM_apply,
    ← det2_eq] at him
  refine him.congr_of_eventuallyEq ?_
  filter_upwards [hθ.1.continuousAt.eventually (Ioo_mem_nhds (sub_lt_self (θ t) Real.pi_pos)
    (lt_add_of_pos_right (θ t) Real.pi_pos))] with s hs
  rw [Complex.log_im, hw, hw, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← Circle.exp_neg,
    ← Circle.exp_add, Circle.arg_exp (by linarith [hs.1]) (by linarith [hs.2])]
  ring

/-- Let `γ : ℝ → ℝ²` be a unit-speed curve of class `C²`. Then every continuous tangent angle of
`γ` is a tangent-angle lift of `γ`: it is continuously differentiable and
`γ'(t) = (cos θ(t), sin θ(t))` for all `t`. -/
theorem IsContinuousTangentAngle.isTangentAngleLift (hγ : ContDiff ℝ 2 γ)
    (hunit : ∀ t, ‖velocity γ t‖ = 1) {θ : ℝ → ℝ} (hθ : IsContinuousTangentAngle γ θ) :
    IsTangentAngleLift γ θ where
  smooth := contDiff_one_iff_deriv.2 ⟨fun t => (hθ.hasDerivAt hγ hunit t).differentiableAt, by
    rw [show deriv θ = fun t => det2 (velocity γ t) (deriv (velocity γ) t) from
      funext fun t => (hθ.hasDerivAt hγ hunit t).deriv]
    exact continuous_det2 hγ⟩
  velocity_eq t := by
    have := hθ.2 t
    rwa [hunit t, one_smul] at this

/-- A unit-speed curve `γ : ℝ → ℝ²` of class `C²` has a tangent-angle lift: a continuously
differentiable `θ : ℝ → ℝ` with `γ'(t) = (cos θ(t), sin θ(t))` for all `t`. -/
theorem exists_isTangentAngleLift (hγ : ContDiff ℝ 2 γ) (hunit : ∀ t, ‖velocity γ t‖ = 1) :
    ∃ θ, IsTangentAngleLift γ θ := by
  have hreg : ∀ t, velocity γ t ≠ 0 := fun t h => by simpa [h] using hunit t
  obtain ⟨θ, hθ⟩ := exists_isContinuousTangentAngle (hγ.continuous_deriv (by norm_num)) hreg
  exact ⟨θ, hθ.isTangentAngleLift hγ hunit⟩

/-- Let `γ : ℝ → ℝ²` be a curve of class `C²` and `θ` a tangent-angle lift of `γ`, so that
`γ'(t) = (cos θ(t), sin θ(t))` and `γ` has unit speed. Then the signed curvature `θ'(t)` equals
`det(γ'(t), γ''(t))` for every `t`, where `det(u, v) = u₀ v₁ - u₁ v₀`. -/
theorem signedCurvature_eq_det2 (hγ : ContDiff ℝ 2 γ) {θ : ℝ → ℝ} (hθ : IsTangentAngleLift γ θ)
    (t : ℝ) : signedCurvature θ t = det2 (velocity γ t) (deriv (velocity γ) t) := by
  have hunit : ∀ t, ‖velocity γ t‖ = 1 := fun t => by
    rw [hθ.velocity_eq t, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  have hθ' : IsContinuousTangentAngle γ θ := ⟨hθ.smooth.continuous, fun t => by
    rw [hunit t, one_smul]; exact hθ.velocity_eq t⟩
  exact (hθ'.hasDerivAt hγ hunit t).deriv

/-- Turning tangents theorem in curvature form, for curves of length `2π`. Let `r : ℝ → ℝ²` be of
class `C²`, `2π`-periodic and injective on `[0, 2π)`, with `‖r'(t)‖ = 1` for all `t` (so its length
over a period is `2π`) and positive signed area `½∫₀^{2π} det(r(t), r'(t)) dt > 0`, where
`det(u, v) = u₀ v₁ - u₁ v₀` (these are the hypotheses `IsPositiveSimpleClosedUnitSpeedCurve` of
`hopf_umlaufsatz`, together with `C²` regularity). Then its signed curvature integrates to `2π`
over one period: `∫₀^{2π} det(r'(t), r''(t)) dt = 2π`. -/
theorem integral_det2_velocity_eq_two_pi {r : ℝ → Plane}
    (hr : IsPositiveSimpleClosedUnitSpeedCurve r) (h2 : ContDiff ℝ 2 r) :
    ∫ t in (0 : ℝ)..period, det2 (velocity r t) (deriv (velocity r) t) = 2 * π := by
  obtain ⟨α, hα⟩ := exists_isTangentAngleLift h2 hr.unit_speed
  rw [← hopf_umlaufsatz hr hα, totalCurvature]
  exact intervalIntegral.integral_congr fun t _ =>
    (signedCurvature_eq_det2 h2 hα t).symm

end UnitSpeed

/-! ### Congruence of unit-speed curves -/

section Congruence

variable {γ γ₁ γ₂ : ℝ → Plane}

private theorem det2_eq_basis_det (u v : Plane) :
    det2 u v = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![u, v] := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [det2, Module.Basis.toMatrix_apply]
  ring

private theorem det2_map (R : Plane →ₗ[ℝ] Plane) (u v : Plane) :
    det2 (R u) (R v) = LinearMap.det R * det2 u v := by
  rw [det2_eq_basis_det, det2_eq_basis_det, ← Module.Basis.det_comp]
  congr 1
  ext i : 1
  fin_cases i <;> rfl

private theorem hasDerivAt_rigid (R : Plane ≃ₗᵢ[ℝ] Plane) (p : Plane) {f : ℝ → Plane} {v : Plane}
    {t : ℝ} (hf : HasDerivAt f v t) : HasDerivAt (fun t => R (f t) + p) (R v) t :=
  ((R.toContinuousLinearEquiv.hasFDerivAt (x := f t)).comp_hasDerivAt t hf).add_const p

/-- If `f` and `g`, with values in a real normed space, have the same derivative `f' t` at every
real `t`, then `f t = g t + (f 0 - g 0)` for all `t`. -/
private theorem eq_add_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g f' : ℝ → E} (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (f' t) t) (t : ℝ) :
    f t = g t + (f 0 - g 0) := by
  have hd t : HasDerivAt (f - g) 0 t := by simpa using (hf t).sub (hg t)
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  exact sub_eq_iff_eq_add'.1 h

/-- Let `γ : ℝ → ℝ²` be a curve of class `C²`, let `R` be a linear isometry of the plane with
determinant `1` (a rotation) and `p ∈ ℝ²`. Then the curve `t ↦ R(γ(t)) + p` has the same value of
`det(γ'(t), γ''(t))` as `γ` at every `t`, where `det(u, v) = u₀ v₁ - u₁ v₀`. -/
theorem det2_velocity_rotation_add (hγ : ContDiff ℝ 2 γ) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (hR : LinearMap.det (R : Plane →ₗ[ℝ] Plane) = 1) (p : Plane) (t : ℝ) :
    det2 (velocity (fun s => R (γ s) + p) t) (deriv (velocity fun s => R (γ s) + p) t) =
      det2 (velocity γ t) (deriv (velocity γ) t) := by
  have hv : velocity (fun s => R (γ s) + p) = fun s => R (velocity γ s) := funext fun s =>
    (hasDerivAt_rigid R p ((hγ.differentiable (by norm_num)) s).hasDerivAt).deriv
  have ha : deriv (velocity fun s => R (γ s) + p) t = R (deriv (velocity γ) t) := by
    rw [hv]
    have := hasDerivAt_rigid R 0 (hasDerivAt_velocity hγ t)
    simpa using this.deriv
  rw [ha, hv]
  change det2 ((R : Plane →ₗ[ℝ] Plane) _) ((R : Plane →ₗ[ℝ] Plane) _) = _
  rw [det2_map, hR, one_mul]

/-- Congruence theorem for plane curves. Let `γ₁, γ₂ : ℝ → ℝ²` be unit-speed curves of class `C²`.
Then `γ₁` and `γ₂` have the same signed curvature at every parameter,
`det(γ₁'(t), γ₁''(t)) = det(γ₂'(t), γ₂''(t))` for all `t` (where `det(u, v) = u₀ v₁ - u₁ v₀`), if
and only if `γ₂` is obtained from `γ₁` by a rotation followed by a translation: there are a linear
isometry `R` of the plane with determinant `1` and `p ∈ ℝ²` such that `γ₂(t) = R(γ₁(t)) + p` for
all `t`. -/
theorem det2_velocity_eq_iff_exists_rotation (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (h₁ : ∀ t, ‖velocity γ₁ t‖ = 1) (h₂ : ∀ t, ‖velocity γ₂ t‖ = 1) :
    (∀ t, det2 (velocity γ₁ t) (deriv (velocity γ₁) t) =
        det2 (velocity γ₂ t) (deriv (velocity γ₂) t)) ↔
      ∃ R : Plane ≃ₗᵢ[ℝ] Plane, LinearMap.det (R : Plane →ₗ[ℝ] Plane) = 1 ∧
        ∃ p : Plane, ∀ t, γ₂ t = R (γ₁ t) + p := by
  refine ⟨fun hκ => ?_, fun ⟨R, hR, p, hp⟩ t => ?_⟩
  swap
  · have : γ₂ = fun s => R (γ₁ s) + p := funext hp
    rw [this, det2_velocity_rotation_add hγ₁ R hR p t]
  -- tangent angles with the same derivative differ by a constant
  obtain ⟨θ₁, hθ₁⟩ := exists_isTangentAngleLift hγ₁ h₁
  obtain ⟨θ₂, hθ₂⟩ := exists_isTangentAngleLift hγ₂ h₂
  set c := θ₂ 0 - θ₁ 0
  have hθ : ∀ t, θ₂ t = θ₁ t + c := by
    refine eq_add_of_hasDerivAt (fun t => (hθ₂.smooth.differentiable one_ne_zero t).hasDerivAt)
      fun t => ?_
    rw [← signedCurvature, signedCurvature_eq_det2 hγ₂ hθ₂, ← hκ t,
      ← signedCurvature_eq_det2 hγ₁ hθ₁]
    exact (hθ₁.smooth.differentiable one_ne_zero t).hasDerivAt
  -- the rotation by `c`
  set R : Plane ≃ₗᵢ[ℝ] Plane := toC.trans ((rotation (Circle.exp c)).trans toC.symm) with hRdef
  have hRC : ∀ v, toC (R v) = Circle.exp c * toC v := fun v => by
    simp [hRdef, rotation_apply]
  have hRdet : LinearMap.det (R : Plane →ₗ[ℝ] Plane) = 1 := by
    have h := LinearMap.det_conj ((rotation (Circle.exp c)).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
      toC.symm.toLinearEquiv
    rw [det_rotation] at h
    rw [← h]
    rfl
  -- the velocities correspond under `R`
  have hvel : ∀ t, velocity γ₂ t = R (velocity γ₁ t) := fun t => by
    apply toC.injective
    rw [hRC, hθ₂.velocity_eq t, hθ₁.velocity_eq t, toC_cos_sin, toC_cos_sin, hθ t,
      Circle.exp_add, Circle.coe_mul, mul_comm]
  -- so `γ₂` and `R ∘ γ₁` differ by a constant
  refine ⟨R, hRdet, γ₂ 0 - R (γ₁ 0), eq_add_of_hasDerivAt
    (fun t => (hγ₂.differentiable two_ne_zero t).hasDerivAt) fun t => ?_⟩
  rw [← velocity, hvel t]
  simpa [velocity] using hasDerivAt_rigid R 0 (hγ₁.differentiable two_ne_zero t).hasDerivAt

end Congruence

end PlaneCurve
