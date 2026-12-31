/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.AnalyticJets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Analytic parametrisation of critical values

Let `P` be an analytic map on a complete space with derivative `A` at `x`. For any bounded linear
map `J` in the reverse direction the map `y ↦ y + J (P y - A y)` has a local inverse near `x`, which
is analytic at the image of `x`. For a real function with nonzero differential a suitable `J` makes
the function equal to its differential in the new coordinates.
-/

@[expose] public section

open Filter Set Topology Module
open scoped ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f d : ℝ → ℝ} {S : Set X} {t g e : X → ℝ}

/- A set of configurations at which `t`, `g` and `e` are analytic, `g` agrees with the selected
value at parameter `t`, `e` agrees with the prescribed slope, and the differentials satisfy
`dg = e dt`. -/
structure AnalyticLocus (f d : ℝ → ℝ) (S : Set X) (t g e : X → ℝ) : Prop where
  /- The parameter is analytic at every configuration in the locus. -/
  parameter : ∀ x ∈ S, AnalyticAt ℝ t x
  /- The action is analytic at each configuration in the locus. -/
  action : ∀ x ∈ S, AnalyticAt ℝ g x
  /- The slope function on configurations is analytic at each point of the locus. -/
  slope : ∀ x ∈ S, AnalyticAt ℝ e x
  /- The selected value at the parameter equals the action on this locus. -/
  value_eq : ∀ x ∈ S, f (t x) = g x
  /- The prescribed derivative at the parameter equals the slope on this locus. -/
  slope_eq : ∀ x ∈ S, d (t x) = e x
  /- At each configuration in the locus, the action differential is the slope times the parameter
  differential. -/
  stationary : ∀ x ∈ S, fderiv ℝ g x = e x • fderiv ℝ t x

namespace AnalyticLocus

/- Restricting the configurations of an analytic locus to a subset preserves its defining
identities. -/
theorem mono (h : AnalyticLocus f d S t g e) {T : Set X} (hT : T ⊆ S) :
    AnalyticLocus f d T t g e where
  parameter x hx := h.parameter x (hT hx)
  action x hx := h.action x (hT hx)
  slope x hx := h.slope x (hT hx)
  value_eq x hx := h.value_eq x (hT hx)
  slope_eq x hx := h.slope_eq x (hT hx)
  stationary x hx := h.stationary x (hT hx)

/- An analytic map taking a set into an analytic locus pulls the parameter, action and slope back
to an analytic locus on that set. -/
theorem pullback (h : AnalyticLocus f d S t g e) {T : Set Y} {p : Y → X} (hp : MapsTo p T S)
    (ha : ∀ y ∈ T, AnalyticAt ℝ p y) : AnalyticLocus f d T (t ∘ p) (g ∘ p) (e ∘ p) where
  parameter y hy := (h.parameter _ (hp hy)).comp (ha y hy)
  action y hy := (h.action _ (hp hy)).comp (ha y hy)
  slope y hy := (h.slope _ (hp hy)).comp (ha y hy)
  value_eq y hy := h.value_eq _ (hp hy)
  slope_eq y hy := h.slope_eq _ (hp hy)
  stationary y hy := by
    have h₁ := (h.parameter _ (hp hy)).differentiableAt
    have h₂ := (h.action _ (hp hy)).differentiableAt
    have h₃ := (ha y hy).differentiableAt
    rw [fderiv_comp y h₂ h₃, fderiv_comp y h₁ h₃, h.stationary _ (hp hy)]
    rfl

end AnalyticLocus

section Inverse

variable [CompleteSpace X] {P : X → Y} {x : X}

private theorem analytic_change (h : AnalyticAt ℝ P x) (J : Y →L[ℝ] X) :
    let A := fderiv ℝ P x
    let F := fun y ↦ y + J (P y - A y)
    ∃ G : X → X, G (F x) = x ∧ ContinuousAt F x ∧ AnalyticAt ℝ G (F x) ∧
      (∀ᶠ y in 𝓝 x, G (F y) = y) ∧ ∀ᶠ z in 𝓝 (F x), F (G z) = z := by
  intro A F
  have h₁ : AnalyticAt ℝ F x := analyticAt_id.add ((J.analyticAt _).comp (h.sub (A.analyticAt x)))
  have h₂ : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ X : X →L[ℝ] X) x := by
    have h₃ : HasFDerivAt (P - ⇑A) (0 : X →L[ℝ] Y) x := by
      simpa only [A, sub_self] using h.differentiableAt.hasFDerivAt.sub (A.hasFDerivAt (x := x))
    have h₄ := (hasFDerivAt_id (𝕜 := ℝ) x).add ((J.hasFDerivAt).comp x h₃)
    refine h₄.congr_fderiv ?_
    ext
    simp
  have hω : ContDiffAt ℝ ω F x := h₁.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hs := hω.hasStrictFDerivAt h₂ hn
  exact ⟨hω.localInverse h₂ hn, hω.localInverse_apply_image h₂ hn, h₁.continuousAt,
    (hω.to_localInverse h₂ hn).analyticAt, hs.eventually_left_inverse, hs.eventually_right_inverse⟩

/- At a point where an analytic real parameter has nonzero differential, a local change of
coordinates makes the parameter equal to this differential. The change has a local inverse that is
analytic at the image of the point, and the differential takes the value one on some vector. -/
theorem analytic_straighten (h : AnalyticAt ℝ t x) (hne : fderiv ℝ t x ≠ 0) :
    let A := fderiv ℝ t x
    ∃ (F G : X → X) (v : X), A v = 1 ∧ (∀ y, A (F y) = t y) ∧ G (F x) = x ∧
      ContinuousAt F x ∧ AnalyticAt ℝ G (F x) ∧ (∀ᶠ y in 𝓝 x, G (F y) = y) ∧
      ∀ᶠ z in 𝓝 (F x), t (G z) = A z := by
  intro A
  obtain ⟨w, hw⟩ : ∃ w, A w ≠ 0 := by
    by_contra! h₀
    exact hne (ContinuousLinearMap.ext h₀)
  let v := (A w)⁻¹ • w
  have hv : A v = 1 := by simp [v, hw]
  let J := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let F := fun y ↦ y + J (t y - A y)
  obtain ⟨G, hi, hc, ha, hl, hr⟩ := analytic_change h J
  have hF : ∀ y, A (F y) = t y := by
    intro y
    simp [F, J, hv]
  refine ⟨F, G, v, hv, hF, hi, hc, ha, hl, ?_⟩
  filter_upwards [hr] with z hz
  exact (hF _).symm.trans (congrArg A hz)

end Inverse

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
