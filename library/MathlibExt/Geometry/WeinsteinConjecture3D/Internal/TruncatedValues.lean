/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.IndexCount
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleSets
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleBand
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.SelectedValues
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Min-max values of the truncated action

Under the a priori bounds for large vectors and a lower bound at the left end of the parameter
interval, the min-max values of the truncated action, with a small confining function of the free
parameters, are finite, Lipschitz in the parameter of the operator, and attained at critical points
with free fields and bounded index.
-/

@[expose] public section

open Metric Set Filter Module
open scoped Topology ContDiff RealInnerProductSpace

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U V₁ V₂ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/- The confining function `κ (√(1 + ‖u‖²) - 1)`. -/
noncomputable def confine (κ : ℝ) (u : U) : ℝ := κ * (√(1 + ‖u‖ ^ 2) - 1)

namespace ActionData

/- A priori bounds for the data `𝒟` and the operators `A₀ + r Λ`, for `r ∈ [r₀, ρ]`, fields of norm
at most `R` and parameters of norm at most `L`: large vectors have a large image under the operator
of their fields or a large current, and the fields of a vector in the kernel of that operator with
current of norm at most one are free. -/
structure HasBounds (𝒟 : ActionData U V₁ V₂ W) (A₀ Λ : W →L[ℂ] W) (r₀ ρ R γ B C M L : ℝ) :
    Prop where
  /- The initial operator is symmetric for the real inner product. -/
  symm₀ : ∀ φ ψ, reInner (A₀ φ) ψ = reInner φ (A₀ ψ)
  /- The operator giving the parameter variation is symmetric for the real inner product. -/
  symmΛ : ∀ φ ψ, reInner (Λ φ) ψ = reInner φ (Λ ψ)
  /- The absolute quadratic form of the varying part is bounded by `C` times the squared norm. -/
  boundΛ : ∀ φ, |reInner φ (Λ φ)| ≤ C * ‖φ‖ ^ 2
  /- The second field quadratic form is at most `M` on the radius `R` ball. -/
  boundS : ∀ b, ‖b‖ ≤ R → ⟪b, 𝒟.S₂ b⟫ ≤ M
  /- In the specified parameter interval and real band, for admissible fields with spinor norm at
  least `B`, either the total operator or the current has the indicated lower bound. -/
  large : ∀ r ∈ Icc r₀ ρ, ∀ u φ b₁ b₂ ν₁ ν₂, ‖u‖ ≤ L → 𝒟.IsFields R φ b₁ b₂ ν₁ ν₂ → B ≤ ‖φ‖ →
    γ * ‖φ‖ ≤ ‖𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ‖ ∨ γ * ‖φ‖ ^ 2 ≤ ‖current 𝒟.σ φ φ‖
  /- In the same interval and band, admissible fields solving the spinor equation with current of
  norm at most one lie strictly inside both truncation balls. -/
  free : ∀ r ∈ Icc r₀ ρ, ∀ u φ b₁ b₂ ν₁ ν₂, ‖u‖ ≤ L → 𝒟.IsFields R φ b₁ b₂ ν₁ ν₂ →
    𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ = 0 → ‖current 𝒟.σ φ φ‖ ≤ 1 → ‖b₁‖ < R ∧ ‖b₂‖ < R

/- The number `β₀ - C (ρ - r₀) (max B 0 + 2 / γ + 1)²`. Under the a priori bounds on a sufficiently
wide band it is a lower bound of the min-max values for `r ∈ [r₀, ρ]`, if `β₀ ≤ 0` is one at `r₀`
(`value_mem_Icc`). -/
noncomputable def lowerValue (β₀ r₀ ρ γ B C : ℝ) : ℝ :=
  β₀ - C * (ρ - r₀) * (max B 0 + 2 / γ + 1) ^ 2

variable [MeasurableSpace U] [BorelSpace U] (𝒟 : ActionData U V₁ V₂ W) {A₀ Λ : W →L[ℂ] W}
  {β₀ r₀ ρ R γ B C M L κ₁ H : ℝ} {k : ℕ}

/- The min-max value of the truncated action for the operator `A₀ + r Λ` and the confining
function with factor `κ`. -/
noncomputable def value (A₀ Λ : W →L[ℂ] W) (R H : ℝ) (k : ℕ) (r κ : ℝ) : ℝ :=
  setValue H k (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ))

omit [MeasurableSpace U] [BorelSpace U] in
/- **Shrinking for large parameters.** For `‖u‖ ≥ L₀`, multiplying `φ` by a factor in `[0, 1]` does
not raise the action above the larger of its value and the level `β`, when `L₀` is large in terms of
`β` and `κ`. -/
theorem exists_shrink (h : 𝒟.HasBounds A₀ Λ r₀ ρ R γ B C M L) (hR : 0 < R) {κ β : ℝ} (hκ : 0 < κ)
    {r L₀ : ℝ} (hL₀ : (M / 2 - β + 1) / κ + 1 ≤ L₀) :
    ∀ u φ, L₀ ≤ ‖u‖ → ∀ s ∈ Icc (0 : ℝ) 1,
      𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) (u, s • φ) ≤
        max (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) (u, φ)) β := by
  intro u φ hu
  set f := 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) with hf
  have hA : ∀ φ ψ, reInner ((A₀ + (r : ℂ) • Λ) φ) ψ = reInner φ ((A₀ + (r : ℂ) • Λ) ψ) := by
    intro φ ψ
    have h1 := h.symm₀ φ ψ
    have h2 := h.symmΛ φ ψ
    simp only [reInner] at h1 h2 ⊢
    simp only [add_apply, smul_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul, h1, h2]
  have hM : 0 ≤ M := by simpa using h.boundS 0 (by simpa using hR.le)
  have hG : M / 2 - β + 1 ≤ confine κ u := by
    have h1 : ‖u‖ ≤ √(1 + ‖u‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have h2 : (M / 2 - β + 1) / κ ≤ √(1 + ‖u‖ ^ 2) - 1 := by linarith
    rw [div_le_iff₀ hκ] at h2
    rw [confine, mul_comm]
    exact h2
  have hGc : ContDiff ℝ 2 (confine κ : U → ℝ) := by
    unfold confine
    refine contDiff_const.mul (ContDiff.sub ?_ contDiff_const)
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x ↦ by positivity
  obtain ⟨-, hd⟩ := 𝒟.hasFDerivAt_action (A₀ + (r : ℂ) • Λ) hA hR hGc
  -- the action along the ray
  let g : ℝ → ℝ := fun s ↦ f (u, s • φ)
  have hg : ∀ s : ℝ, ∃ g', HasDerivAt g g' s ∧ (0 < s → β < g s → 0 < g') := by
    intro s
    obtain ⟨b₁, b₂, ν₁, ν₂, hb, hval, hdiff, hder⟩ := hd u (s • φ)
    have hsm : HasDerivAt (fun s : ℝ ↦ s • φ) φ s := by
      simpa using (hasDerivAt_id s).smul_const φ
    have hray : HasDerivAt (fun s : ℝ ↦ ((u, s • φ) : U × W)) (0, φ) s :=
      HasDerivAt.prodMk (hasDerivAt_const s u) hsm
    have hgs : HasDerivAt (f ∘ fun s : ℝ ↦ ((u, s • φ) : U × W))
        (fderiv ℝ f (u, s • φ) (0, φ)) s := hdiff.hasFDerivAt.comp_hasDerivAt s hray
    refine ⟨_, hgs, fun hs hβ ↦ ?_⟩
    rw [hder]
    have h1 : reInner (𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ (s • φ)) φ * s =
        reInner (s • φ) (𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ (s • φ)) := by
      rw [reInner_comm (s • φ)]
      simp only [reInner]
      rw [show (s • φ : W) = (s : ℂ) • φ from (Complex.coe_smul s φ).symm, inner_smul_right,
        Complex.re_ofReal_mul, mul_comm]
    have h2 := h.boundS b₂ hb.norm₂
    have h3 : 0 ≤ ⟪b₁, 𝒟.S₁ b₁⟫ := (mul_nonneg 𝒟.pos.le (sq_nonneg _)).trans (𝒟.le₁ b₁)
    have h4 : g s = _ := hval
    have h5 : 0 < -2 * reInner (𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ (s • φ)) φ * s := by
      linarith
    have h6 := pos_of_mul_pos_left h5 hs.le
    have h7 : reInner (s • φ) (𝒟.σ 0 (s • φ)) = 0 := by simp [reInner]
    rw [h7, map_zero, sub_zero, sub_zero]
    exact h6
  intro s hs
  by_contra! hlt
  have hcont : Continuous g := continuous_iff_continuousAt.2 fun s ↦
    (hg s).choose_spec.1.continuousAt
  have hg1 : g 1 ≤ max (f (u, φ)) β := by
    simp only [g, one_smul]
    exact le_max_left _ _
  -- the first point of the ray where the action is not above the level
  have hcomp : IsCompact (Icc s 1 ∩ g ⁻¹' Iic (max (f (u, φ)) β)) :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage hcont)
  obtain ⟨t, ht, hmin⟩ := hcomp.exists_isLeast ⟨1, ⟨hs.2, le_rfl⟩, hg1⟩
  have hst : s < t := lt_of_le_of_ne ht.1.1 fun h ↦ absurd ht.2 (by
    rw [← h]
    exact not_le.2 hlt)
  have hmono : StrictMonoOn g (Icc s t) :=
    strictMonoOn_of_deriv_pos (convex_Icc s t) hcont.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx
      obtain ⟨g', h1, h2⟩ := hg x
      rw [h1.deriv]
      refine h2 (hs.1.trans_lt hx.1) ?_
      by_contra! h3
      exact absurd (hmin ⟨⟨hx.1.le, hx.2.le.trans ht.1.2⟩, h3.trans (le_max_right _ _)⟩)
        (not_le.2 hx.2)
  exact absurd ((hmono (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst).le.trans ht.2)
    (not_le.2 hlt)

omit [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] in
/- The derivative of the confining function. -/
theorem hasFDerivAt_confine (κ : ℝ) (u : U) :
    HasFDerivAt (confine κ) ((κ / √(1 + ‖u‖ ^ 2)) • innerSL ℝ u) u := by
  have h0 : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have h := (((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_add 1).sqrt h0.ne').sub_const 1
    |>.const_mul κ
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have h1 : √(1 + ‖u‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, coe_innerSL_apply]
  field_simp

omit [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] in
/- The confining function is smooth. -/
theorem contDiff_confine {n : ℕ∞ω} (κ : ℝ) : ContDiff ℝ n (confine κ : U → ℝ) := by
  unfold confine
  refine contDiff_const.mul (ContDiff.sub ?_ contDiff_const)
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x ↦ by positivity

/- A functional whose value at `y` is at least `t ‖y‖²` has norm at least `t ‖y‖`. -/
private theorem mul_norm_le_opNorm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Y →L[ℝ] ℝ) (y : Y) (t : ℝ) (h : t * ‖y‖ ^ 2 ≤ |D y|) : t * ‖y‖ ≤ ‖D‖ := by
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg D
  · refine le_of_mul_le_mul_right ?_ h0
    calc t * ‖y‖ * ‖y‖ = t * ‖y‖ ^ 2 := by ring
      _ ≤ ‖D y‖ := h
      _ ≤ ‖D‖ * ‖y‖ := D.le_opNorm y

omit [MeasurableSpace U] [BorelSpace U] in
/- At every point the fields of `φ` control the partial derivatives of the action from below. -/
theorem exists_fields_le_fderiv {A : W →L[ℂ] W} (hA : ∀ φ ψ, reInner (A φ) ψ = reInner φ (A ψ))
    (hR : 0 < R) {κ : ℝ} (hκ : 0 ≤ κ) (u : U) (φ : W) :
    ∃ b₁ b₂ ν₁ ν₂, 𝒟.IsFields R φ b₁ b₂ ν₁ ν₂ ∧
      𝒟.action A R (confine κ) (u, φ) = -reInner φ (𝒟.total A u b₁ b₂ φ) - ⟪b₁, 𝒟.S₁ b₁⟫ / 2 +
        ⟪b₂, 𝒟.S₂ b₂⟫ / 2 - confine κ u ∧
      2 * ‖𝒟.total A u b₁ b₂ φ‖ ≤ ‖fderiv ℝ (fun y ↦ 𝒟.action A R (confine κ) (u, y)) φ‖ ∧
      ‖current 𝒟.σ φ φ - (κ / √(1 + ‖u‖ ^ 2)) • u‖ ≤
        ‖fderiv ℝ (fun y ↦ 𝒟.action A R (confine κ) (y, φ)) u‖ ∧
      ‖(κ / √(1 + ‖u‖ ^ 2)) • u‖ ≤ κ ∧ ∀ v η,
        fderiv ℝ (𝒟.action A R (confine κ)) (u, φ) (v, η) = -2 * reInner (𝒟.total A u b₁ b₂ φ) η +
          ⟪v, current 𝒟.σ φ φ - (κ / √(1 + ‖u‖ ^ 2)) • u⟫ := by
  obtain ⟨b₁, b₂, ν₁, ν₂, hb, hval, hdiff, hder⟩ :=
    (𝒟.hasFDerivAt_action A hA hR (contDiff_confine κ)).2 u φ
  have hder' : ∀ v η, fderiv ℝ (𝒟.action A R (confine κ)) (u, φ) (v, η) =
      -2 * reInner (𝒟.total A u b₁ b₂ φ) η +
        ⟪v, current 𝒟.σ φ φ - (κ / √(1 + ‖u‖ ^ 2)) • u⟫ := fun v η ↦ by
    rw [hder, (hasFDerivAt_confine κ u).fderiv, inner_sub_right, inner_current, inner_smul_right,
      smul_apply, coe_innerSL_apply, smul_eq_mul, real_inner_comm]
    ring
  refine ⟨b₁, b₂, ν₁, ν₂, hb, hval, ?_, ?_, ?_, hder'⟩
  · have h : HasFDerivAt (fun y ↦ 𝒟.action A R (confine κ) (u, y)) _ φ :=
      hdiff.hasFDerivAt.comp φ (hasFDerivAt_prodMk_right u φ)
    rw [h.fderiv]
    refine mul_norm_le_opNorm _ (𝒟.total A u b₁ b₂ φ) 2 ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hder', inner_zero_left,
      add_zero, abs_mul, reInner]
    have h1 : (inner ℂ (𝒟.total A u b₁ b₂ φ) (𝒟.total A u b₁ b₂ φ)).re =
        ‖𝒟.total A u b₁ b₂ φ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [h1, abs_of_nonneg (sq_nonneg ‖𝒟.total A u b₁ b₂ φ‖)]
    norm_num
  · have h : HasFDerivAt (𝒟.action A R (confine κ) ∘ fun y ↦ (y, φ))
        ((fderiv ℝ (𝒟.action A R (confine κ)) (u, φ)).comp (ContinuousLinearMap.inl ℝ U W)) u :=
      HasFDerivAt.comp (g := 𝒟.action A R (confine κ)) u hdiff.hasFDerivAt
        (hasFDerivAt_prodMk_left u φ)
    change _ ≤ ‖fderiv ℝ (𝒟.action A R (confine κ) ∘ fun y ↦ (y, φ)) u‖
    rw [h.fderiv]
    have h1 := mul_norm_le_opNorm ((fderiv ℝ (𝒟.action A R (confine κ)) (u, φ)).comp
      (ContinuousLinearMap.inl ℝ U W)) (current 𝒟.σ φ φ - (κ / √(1 + ‖u‖ ^ 2)) • u) 1
      (by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hder']
        simp [reInner])
    rwa [one_mul] at h1
  · have h0 : 0 < √(1 + ‖u‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h1 : ‖u‖ ≤ √(1 + ‖u‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ h0]
    exact mul_le_mul_of_nonneg_left h1 hκ

omit [FiniteDimensional ℂ W] [MeasurableSpace U] [BorelSpace U] in
/- The operator `A₀ + r Λ` is symmetric. -/
theorem HasBounds.symm {𝒟 : ActionData U V₁ V₂ W} (h : 𝒟.HasBounds A₀ Λ r₀ ρ R γ B C M L)
    (r : ℝ) (φ ψ : W) :
    reInner ((A₀ + (r : ℂ) • Λ) φ) ψ = reInner φ ((A₀ + (r : ℂ) • Λ) ψ) := by
  have h1 := h.symm₀ φ ψ
  have h2 := h.symmΛ φ ψ
  simp only [reInner] at h1 h2 ⊢
  simp only [add_apply, smul_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul, h1, h2]

omit [FiniteDimensional ℝ U] [FiniteDimensional ℂ W] [MeasurableSpace U] [BorelSpace U] in
/- The action at `φ = 0`. -/
theorem action_zero (hR : 0 < R) (A : W →L[ℂ] W) (F : U → ℝ) (u : U) :
    𝒟.action A R F (u, 0) = -F u := by
  have h1 : current 𝒟.σ₁ (0 : W) 0 = 0 := by simp [current, reInner]
  have h2 : current 𝒟.σ₂ (0 : W) 0 = 0 := by simp [current, reInner]
  have e1 := (ballEnvelope_of_norm_lt 𝒟.S₁ 𝒟.symmS₁ 𝒟.pos 𝒟.le₁ (map_zero 𝒟.S₁)
    (by simpa using hR)).1
  have e2 := (ballEnvelope_of_norm_lt 𝒟.S₂ 𝒟.symmS₂ 𝒟.pos 𝒟.le₂ (map_zero 𝒟.S₂)
    (by simpa using hR)).1
  simp only [action, h1, h2, e1, e2]
  simp [reInner]

omit [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] in
/- A bound of the confining function bounds its argument. -/
private theorem norm_le_of_confine_le {κ a : ℝ} (hκ : 0 < κ) {u : U} (h : confine κ u ≤ a) :
    ‖u‖ ≤ a / κ + 1 := by
  have h1 : ‖u‖ ≤ √(1 + ‖u‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : √(1 + ‖u‖ ^ 2) - 1 ≤ a / κ := by
    rw [le_div_iff₀ hκ, mul_comm]
    exact h
  linarith

omit [MeasurableSpace U] [BorelSpace U] in
/- **Nearly critical points are bounded.** Let the action at `(u, φ)` be at least `a`, let `L` be
large in terms of `a` and `κ`, and let the norm of the derivative be at most `1 / (1 + ‖(u, φ)‖)`.
Then `‖u‖ ≤ L` and `‖φ‖ ≤ max B 0 + 2 / γ + 1`. -/
theorem HasBounds.bound_of_near_critical {𝒟 : ActionData U V₁ V₂ W}
    (h : 𝒟.HasBounds A₀ Λ r₀ ρ R γ B C M L) (hR : 0 < R)
    (hγ : 0 < γ) {a κ : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) 1) (hL : (M / 2 - a + 1) / κ + 1 ≤ L) {r : ℝ}
    (hr : r ∈ Icc r₀ ρ) {u : U} {φ : W}
    (hval : a ≤ 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) (u, φ))
    (hcrit : (1 + ‖(u, φ)‖) *
      ‖fderiv ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ)) (u, φ)‖ ≤ 1) :
    ‖u‖ ≤ L ∧ ‖φ‖ ≤ max B 0 + 2 / γ + 1 := by
  set f := 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) with hf
  have hdiff := ((𝒟.hasFDerivAt_action (A₀ + (r : ℂ) • Λ) (h.symm r) hR (contDiff_confine κ)).2
    u φ).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  obtain ⟨b₁, b₂, ν₁, ν₂, hb, hfv, e1, e2, e3, -⟩ :=
    𝒟.exists_fields_le_fderiv (h.symm r) hR hκ.1.le u φ
  set D := ‖fderiv ℝ f (u, φ)‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg (fderiv ℝ f (u, φ))
  have p1 : ‖fderiv ℝ (fun y ↦ f (u, y)) φ‖ ≤ D := by
    have h1 : HasFDerivAt (f ∘ fun y ↦ (u, y))
        ((fderiv ℝ f (u, φ)).comp (ContinuousLinearMap.inr ℝ U W)) φ :=
      HasFDerivAt.comp (g := f) φ hdiff.hasFDerivAt (hasFDerivAt_prodMk_right u φ)
    change ‖fderiv ℝ (f ∘ fun y ↦ (u, y)) φ‖ ≤ D
    rw [h1.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_of_le_one_right hD0 (ContinuousLinearMap.norm_inr_le_one ℝ U W)
  have p2 : ‖fderiv ℝ (fun y ↦ f (y, φ)) u‖ ≤ D := by
    have h1 : HasFDerivAt (f ∘ fun y ↦ (y, φ))
        ((fderiv ℝ f (u, φ)).comp (ContinuousLinearMap.inl ℝ U W)) u :=
      HasFDerivAt.comp (g := f) u hdiff.hasFDerivAt (hasFDerivAt_prodMk_left u φ)
    change ‖fderiv ℝ (f ∘ fun y ↦ (y, φ)) u‖ ≤ D
    rw [h1.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_of_le_one_right hD0 (ContinuousLinearMap.norm_inl_le_one ℝ U W)
  set T := ‖𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ‖ with hT
  have hT0 : 0 ≤ T := norm_nonneg _
  have hφx : ‖φ‖ ≤ ‖(u, φ)‖ := le_max_right _ _
  have hD1 : D ≤ 1 := by nlinarith [norm_nonneg (u, φ)]
  have hφT : ‖φ‖ * T ≤ 1 / 2 := by
    have : ‖φ‖ * (2 * T) ≤ ‖(u, φ)‖ * D :=
      mul_le_mul hφx (e1.trans p1) (by positivity) (norm_nonneg _)
    nlinarith
  have hu : ‖u‖ ≤ L := by
    have h1 : |reInner φ (𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ)| ≤ ‖φ‖ * T :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 := h.boundS b₂ hb.norm₂
    have h3 : 0 ≤ ⟪b₁, 𝒟.S₁ b₁⟫ := (mul_nonneg 𝒟.pos.le (sq_nonneg _)).trans (𝒟.le₁ b₁)
    have h4 : confine κ u ≤ M / 2 - a + 1 := by
      have h5 : f (u, φ) = _ := hfv
      linarith [(abs_le.1 h1).1]
    exact (norm_le_of_confine_le hκ.1 h4).trans hL
  refine ⟨hu, ?_⟩
  have hB : B ≤ max B 0 := le_max_left _ _
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hγ2 : 0 < 2 / γ := by positivity
  rcases le_or_gt ‖φ‖ (max B 0) with h1 | h1
  · linarith
  have h2 : γ * ‖φ‖ ^ 2 ≤ 2 := by
    rcases h.large r hr u φ b₁ b₂ ν₁ ν₂ hu hb (hB.trans h1.le) with h3 | h3
    · nlinarith [norm_nonneg φ]
    · have h4 := norm_le_insert' (current 𝒟.σ φ φ) ((κ / √(1 + ‖u‖ ^ 2)) • u)
      linarith [hκ.2]
  have h3 : ‖φ‖ ^ 2 ≤ 2 / γ := by
    rw [le_div_iff₀ hγ, mul_comm]
    exact h2
  nlinarith [sq_nonneg (‖φ‖ - 1)]

/- Regularity of the difference of a function of the second variable and a smooth function. -/
private theorem differentiable_sub_of_snd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (hf : Differentiable ℝ f) (hf' : LocallyLipschitz (fderiv ℝ f)) {q : ℝ × X → ℝ}
    (hq : ContDiff ℝ 2 q) : Differentiable ℝ (fun p : ℝ × X ↦ f p.2 - q p) ∧
      LocallyLipschitz (fderiv ℝ fun p : ℝ × X ↦ f p.2 - q p) := by
  have hq1 : Differentiable ℝ q := hq.differentiable (by norm_num)
  refine ⟨(hf.comp differentiable_snd).sub hq1, ?_⟩
  let J : (X →L[ℝ] ℝ) →L[ℝ] (ℝ × X) →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (ℝ × X) X ℝ).flip (ContinuousLinearMap.snd ℝ ℝ X)
  have h1 : (fderiv ℝ fun p : ℝ × X ↦ f p.2 - q p) =
      fun p ↦ (J ∘ fderiv ℝ f ∘ Prod.snd) p - fderiv ℝ q p := by
    funext p
    have h2 : HasFDerivAt (f ∘ Prod.snd)
        ((fderiv ℝ f p.2).comp (ContinuousLinearMap.snd ℝ ℝ X)) p :=
      (hf p.2).hasFDerivAt.comp p hasFDerivAt_snd
    exact (h2.sub (hq1 p).hasFDerivAt).fderiv
  rw [h1]
  exact (J.lipschitzWith.locallyLipschitz.comp
    (hf'.comp LipschitzWith.prod_snd.locallyLipschitz)).sub
      (hq.fderiv_right (m := 1) (by norm_num)).locallyLipschitz

/- The truncated actions on the straight path from `r` to `r'`. -/
noncomputable def path (A₀ Λ : W →L[ℂ] W) (R κ r r' : ℝ) (p : ℝ × (U × W)) : ℝ :=
  𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) p.2 - p.1 * ((r' - r) * reInner p.2.2 (Λ p.2.2))

omit [FiniteDimensional ℝ U] [FiniteDimensional ℂ W] [MeasurableSpace U] [BorelSpace U] in
/- The value of the path at the time `t`. -/
private theorem path_apply (κ r r' t : ℝ) (x : U × W) : 𝒟.path A₀ Λ R κ r r' (t, x) =
    𝒟.action (A₀ + ((r + t * (r' - r) : ℝ) : ℂ) • Λ) R (confine κ) x := by
  simp only [path, action, reInner, add_apply, smul_apply, inner_add_right, inner_smul_right,
    Complex.add_re, Complex.re_ofReal_mul]
  ring

omit [MeasurableSpace U] [BorelSpace U] in
/- The path is differentiable with locally Lipschitz derivative in all variables together. -/
private theorem HasBounds.path_regular
    {𝒟 : ActionData U V₁ V₂ W} (h : 𝒟.HasBounds A₀ Λ r₀ ρ R γ B C M L)
    (hR : 0 < R) (κ r r' : ℝ) : Differentiable ℝ (𝒟.path A₀ Λ R κ r r') ∧
      LocallyLipschitz (fderiv ℝ (𝒟.path A₀ Λ R κ r r')) := by
  have hreg := 𝒟.hasFDerivAt_action (A₀ + (r : ℂ) • Λ) (h.symm r) hR (contDiff_confine κ)
  have hdiff : Differentiable ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ)) := fun x ↦
    (hreg.2 x.1 x.2).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  refine differentiable_sub_of_snd hdiff hreg.1 ?_
  have h1 := contDiff_quadratic (n := 2) Λ (0 : U →ₗ[ℝ] W →L[ℂ] W)
  have h2 : ∀ u : U, Λ + (0 : U →ₗ[ℝ] W →L[ℂ] W) u = Λ := fun _ ↦ add_zero Λ
  simp only [h2] at h1
  exact contDiff_fst.mul (contDiff_const.mul (h1.comp contDiff_snd))

omit [FiniteDimensional ℂ W] [MeasurableSpace U] [BorelSpace U] in
/- The derivative of the truncated actions along the path. -/
private theorem HasBounds.abs_deriv_path_le {𝒟 : ActionData U V₁ V₂ W}
    (h : 𝒟.HasBounds A₀ Λ r₀ ρ R γ B C M L) (κ r r' t : ℝ) (u : U) (w : W) :
    |deriv (fun s ↦ 𝒟.path A₀ Λ R κ r r' (s, (u, w))) t| ≤ C * |r' - r| * ‖w‖ ^ 2 := by
  have h1 : HasDerivAt (fun s ↦ 𝒟.path A₀ Λ R κ r r' (s, (u, w)))
      (-((r' - r) * reInner w (Λ w))) t := by
    have h2 := ((hasDerivAt_id t).mul_const ((r' - r) * reInner w (Λ w))).const_sub
      (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) (u, w))
    simpa [path] using h2
  rw [h1.deriv, abs_neg, abs_mul]
  calc |r' - r| * |reInner w (Λ w)| ≤ |r' - r| * (C * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h.boundΛ w) (abs_nonneg _)
    _ = C * |r' - r| * ‖w‖ ^ 2 := by ring

omit [MeasurableSpace U] [BorelSpace U] in
/- Large vectors have a large partial derivative in one of the two variables, along the path. -/
theorem HasBounds.le_fderiv_path {𝒟 : ActionData U V₁ V₂ W}
    (h : 𝒟.HasBounds A₀ Λ r₀ ρ R γ B C M L) (hR : 0 < R) (hγ : 0 < γ) {κ : ℝ}
    (hκ : κ ∈ Ioc (0 : ℝ) 1) {r r' : ℝ} (hr : r ∈ Icc r₀ ρ) (hr' : r' ∈ Icc r₀ ρ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (u : U) (w : W) (hu : ‖u‖ ≤ L)
    (hw : max B 0 + 2 / γ + 1 ≤ ‖w‖) :
    γ / 2 * ‖w‖ ≤ ‖fderiv ℝ (fun y ↦ 𝒟.path A₀ Λ R κ r r' (t, (u, y))) w‖ ∨
      γ / 2 * ‖w‖ ^ 2 ≤ ‖fderiv ℝ (fun y ↦ 𝒟.path A₀ Λ R κ r r' (t, (y, w))) u‖ := by
  have hγ2 : 0 < 2 / γ := by positivity
  have hB0 := le_max_right B 0
  have hBw : B ≤ ‖w‖ := by linarith [le_max_left B 0]
  have hw2 : 2 / γ ≤ ‖w‖ ^ 2 := by nlinarith
  have hpath : r + t * (r' - r) ∈ Icc r₀ ρ := by
    constructor <;> nlinarith [ht.1, ht.2, hr.1, hr.2, hr'.1, hr'.2]
  obtain ⟨b₁, b₂, ν₁, ν₂, hb, -, e1, e2, e3, -⟩ :=
    𝒟.exists_fields_le_fderiv (h.symm (r + t * (r' - r))) hR hκ.1.le u w
  simp only [path_apply]
  rcases h.large _ hpath u w b₁ b₂ ν₁ ν₂ hu hb hBw with h3 | h3
  · left
    nlinarith [norm_nonneg w]
  · right
    have h4 := norm_le_insert' (current 𝒟.σ w w) ((κ / √(1 + ‖u‖ ^ 2)) • u)
    rw [div_le_iff₀ hγ] at hw2
    nlinarith [hκ.2]

/- **Bounds of the values.** A common lower bound `β₀ ≤ 0` for the action at `r₀` on all families
of order `k` gives the lower bound `lowerValue` for all `r ∈ [r₀, ρ]`; the constant family shows
that the values are at most zero. -/
theorem value_mem_Icc (h : 𝒟.HasBounds A₀ Λ r₀ ρ R γ B C M L) (hR : 0 < R) (hγ : 0 < γ)
    (hC : 0 ≤ C) (hβ₀ : β₀ ≤ 0) {r κ : ℝ} (hr : r ∈ Icc r₀ ρ)
    (hκ : κ ∈ Ioc (0 : ℝ) 1)
    (hL : 8 * (C * (ρ - r₀) + 1) / γ + (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ + 4 ≤ L)
    (hβ : IsSetBound H k (𝒟.action (A₀ + (r₀ : ℂ) • Λ) R (confine κ)) β₀) :
    IsSetBound H k (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ)) (lowerValue β₀ r₀ ρ γ B C) ∧
      𝒟.value A₀ Λ R H k r κ ∈ Icc (lowerValue β₀ r₀ ρ γ B C) 0 := by
  have hρ : 0 ≤ ρ - r₀ := by linarith [hr.1, hr.2]
  have hlow : lowerValue β₀ r₀ ρ γ B C ≤ 0 := by
    have : 0 ≤ C * (ρ - r₀) * (max B 0 + 2 / γ + 1) ^ 2 := by positivity
    unfold lowerValue
    linarith
  set a := lowerValue β₀ r₀ ρ γ B C with ha
  set P := max B 0 + 2 / γ + 1 with hP
  have hP0 : 0 < P := by positivity
  have hL₀ : 0 ≤ (|M| - a + 2) / κ := div_nonneg (by linarith [abs_nonneg M]) hκ.1.le
  have hwidth : (|M| - a + 2) / κ + 1 + 1 + 2 * (C * (ρ - r₀)) / (γ / 2) ≤ L := by
    have h1 : 2 * (C * (ρ - r₀)) / (γ / 2) ≤ 8 * (C * (ρ - r₀) + 1) / γ := by
      rw [div_le_div_iff₀ (half_pos hγ) hγ]
      nlinarith [mul_nonneg (mul_nonneg hC hρ) hγ.le]
    linarith
  have hCr : ∀ y : ℝ, 0 ≤ y → C * |r - r₀| * y ≤ C * (ρ - r₀) * y := fun y hy ↦ by
    rw [abs_of_nonneg (by linarith [hr.1] : 0 ≤ r - r₀)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hC) hy
  have hr₀ : r₀ ∈ Icc r₀ ρ := ⟨le_rfl, by linarith⟩
  obtain ⟨hF, hF'⟩ := h.path_regular hR κ r₀ r
  have hz : (fun x ↦ 𝒟.path A₀ Λ R κ r₀ r (0, x)) =
      𝒟.action (A₀ + (r₀ : ℂ) • Λ) R (confine κ) := by funext x; simp [path]
  have ho : (fun x ↦ 𝒟.path A₀ Λ R κ r₀ r (1, x)) =
      𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) := by
    funext x
    rw [path_apply, one_mul, add_sub_cancel]
  have hset := IsSetBound.of_band (H := H) (k := k) (β := β₀) (β' := a - 1) hF
    hF'.continuous (fun y u w z hz ↦ by rw [path_apply, path_apply, 𝒟.action_smul _ R _ u w z hz])
    (fun y u ↦ by rw [path_apply, path_apply, 𝒟.action_zero hR, 𝒟.action_zero hR]) hP0
    (half_pos hγ) (mul_nonneg hC hρ) (add_nonneg hL₀ zero_le_one) hwidth
    (fun t ht u w hu hw ↦ h.le_fderiv_path hR hγ hκ hr₀ hr ht u w hu hw)
    (fun t _ u w ↦ (h.abs_deriv_path_le κ r₀ r t u w).trans (hCr _ (sq_nonneg _)))
    (fun u w hu s hs ↦ by
      rw [path_apply, path_apply, one_mul, add_sub_cancel]
      refine 𝒟.exists_shrink h hR hκ.1 (add_le_add ?_ le_rfl) u w hu s hs
      exact div_le_div_of_nonneg_right (by linarith [le_abs_self M, abs_nonneg M]) hκ.1.le)
    (by rw [ha]; unfold lowerValue; linarith) (by rw [hz]; exact hβ)
  rw [ho] at hset
  have hset' : IsSetBound H k (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ)) a := hset
  refine ⟨hset', ?_⟩
  -- the constant family `(v, s) ↦ (H v, 0)`
  obtain ⟨Q, hQ⟩ := exists_param_of_le (U := U) (k := k) le_rfl
  have hmem : (0 : ℝ) ∈ {c | ∃ (K : ℕ) (P : Set (U × EuclideanSpace ℂ (Fin K)))
      (g : U × EuclideanSpace ℂ (Fin K) → U × W), IsParam k P ∧ IsFamily H P g ∧
        ∀ q ∈ P, 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) (g q) ≤ c} := by
    refine ⟨k + 1, Q, fun q ↦ (H • q.1, 0), hQ,
      ⟨by fun_prop, fun q _ z _ ↦ by simp, fun q _ _ ↦ rfl⟩,
      fun q _ ↦ ?_⟩
    rw [𝒟.action_zero hR]
    have h1 : 1 ≤ √(1 + ‖H • q.1‖ ^ 2) := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖H • q.1‖])
    exact neg_nonpos.2 (mul_nonneg hκ.1.le (by linarith))
  have hlb : ∀ c ∈ {c | ∃ (K : ℕ) (P : Set (U × EuclideanSpace ℂ (Fin K)))
      (g : U × EuclideanSpace ℂ (Fin K) → U × W), IsParam k P ∧ IsFamily H P g ∧
        ∀ q ∈ P, 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) (g q) ≤ c},
      lowerValue β₀ r₀ ρ γ B C ≤ c := by
    rintro c ⟨K, P', g, hP', hg, hc⟩
    obtain ⟨q, hq, h1⟩ := hset' K P' g hP' hg
    exact h1.trans (hc q hq)
  exact ⟨le_csInf ⟨0, hmem⟩ hlb, csInf_le ⟨_, hlb⟩ hmem⟩

/- **The values are Lipschitz in `r`**, with a constant that depends only on the bounds. -/
theorem abs_value_sub_le (h : 𝒟.HasBounds A₀ Λ r₀ ρ R γ B C M L) (hR : 0 < R) (hγ : 0 < γ)
    (hC : 0 ≤ C) (hβ₀ : β₀ ≤ 0) (hκ₁ : κ₁ ∈ Ioc (0 : ℝ) 1)
    (hL : 8 * (C * (ρ - r₀) + 1) / γ + (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ₁ + 4 ≤ L)
    {κ : ℝ} (hκ : κ ∈ Icc κ₁ 1)
    (hβ : IsSetBound H k (𝒟.action (A₀ + (r₀ : ℂ) • Λ) R (confine κ)) β₀)
    {r r' : ℝ} (hr : r ∈ Icc r₀ ρ) (hr' : r' ∈ Icc r₀ ρ) :
    |𝒟.value A₀ Λ R H k r κ - 𝒟.value A₀ Λ R H k r' κ| ≤
      C * (max B 0 + 2 / γ + 1) ^ 2 * |r - r'| := by
  let β := lowerValue β₀ r₀ ρ γ B C
  let L₀ := (|M| - β + 2) / κ₁ + 1
  let P := max B 0 + 2 / γ + 1
  have hκ0 : κ ∈ Ioc (0 : ℝ) 1 := ⟨hκ₁.1.trans_le hκ.1, hκ.2⟩
  have hρ : 0 ≤ ρ - r₀ := sub_nonneg.mpr (hr.1.trans hr.2)
  have hβ0 : β ≤ 0 := by
    have : 0 ≤ C * (ρ - r₀) * (max B 0 + 2 / γ + 1) ^ 2 := by positivity
    unfold β lowerValue
    linarith
  have hM : 0 ≤ |M| - β + 2 := by linarith [abs_nonneg M]
  have hL₀ : 0 ≤ L₀ := add_nonneg (div_nonneg hM hκ₁.1.le) zero_le_one
  have hP : 0 < P := by unfold P; positivity
  have hL' : 8 * (C * (ρ - r₀) + 1) / γ + L₀ + 3 ≤ L := by
    unfold L₀ β
    linarith
  have hsmall : (M / 2 - β + 1) / κ + 1 ≤ L₀ := by
    exact add_le_add (div_le_div₀ hM (by linarith [le_abs_self M, abs_nonneg M])
      hκ₁.1 hκ.1) le_rfl
  have hset (s : ℝ) (hs : s ∈ Icc r₀ ρ) :
      IsSetBound H k (𝒟.action (A₀ + (s : ℂ) • Λ) R (confine κ)) β :=
    (𝒟.value_mem_Icc h hR hγ hC hβ₀ hs hκ0 (le_trans (by
      have : (|M| - β + 2) / κ ≤ (|M| - β + 2) / κ₁ :=
        div_le_div_of_nonneg_left hM hκ₁.1 hκ.1
      change _ + (|M| - β + 2) / κ + 4 ≤ _ + (|M| - β + 2) / κ₁ + 4
      linarith) hL) hβ).1
  have hcomp (s t : ℝ) (hs : s ∈ Icc r₀ ρ) (ht : t ∈ Icc r₀ ρ) :
      𝒟.value A₀ Λ R H k s κ - 𝒟.value A₀ Λ R H k t κ ≤ C * P ^ 2 * |t - s| := by
    have hΔ : C * |t - s| ≤ C * (ρ - r₀) := mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩) hC
    have hwidth : L₀ + 1 + 2 * (C * |t - s|) / (γ / 2) ≤ L := by
      have hstep : 2 * (C * |t - s|) / (γ / 2) ≤ 8 * (C * (ρ - r₀) + 1) / γ := by
        rw [div_le_div_iff₀ (half_pos hγ) hγ]
        nlinarith [mul_le_mul_of_nonneg_right hΔ hγ.le,
          mul_nonneg (mul_nonneg hC hρ) hγ.le]
      linarith
    obtain ⟨hF, hF'⟩ := h.path_regular hR κ s t
    have hz : (fun x => 𝒟.path A₀ Λ R κ s t (0, x)) =
        𝒟.action (A₀ + (s : ℂ) • Λ) R (confine κ) := by funext x; simp [path]
    have ho : (fun x => 𝒟.path A₀ Λ R κ s t (1, x)) =
        𝒟.action (A₀ + (t : ℂ) • Λ) R (confine κ) := by
      funext x
      rw [path_apply, one_mul, add_sub_cancel]
    have hbound := setValue_le_of_band (k := k) (H := H) (β := β) hF hF'.continuous
      (fun y u w z hz => by rw [path_apply, path_apply, 𝒟.action_smul _ R _ u w z hz])
      (fun y u => by rw [path_apply, path_apply, 𝒟.action_zero hR, 𝒟.action_zero hR])
      hP (half_pos hγ) (mul_nonneg hC (abs_nonneg (t - s))) hL₀ hwidth
      (fun y hy u w hu hw => h.le_fderiv_path hR hγ hκ0 hs ht hy u w hu hw)
      (fun y _ u w => h.abs_deriv_path_le κ s t y u w)
      (by rw [hz]; exact hset s hs) (by rw [ho]; exact hset t ht)
      (fun u w hu a ha => by
        rw [path_apply, path_apply, one_mul, add_sub_cancel]
        exact 𝒟.exists_shrink h hR hκ0.1 hsmall u w hu a ha)
    rw [hz, ho] at hbound
    unfold value
    linarith
  rw [abs_sub_le_iff]
  exact ⟨by simpa only [abs_sub_comm r' r] using hcomp r r' hr hr', hcomp r' r hr' hr⟩

/- **Critical points at the values**, with free fields and bounded index. -/
theorem exists_critical_value (h : 𝒟.HasBounds A₀ Λ r₀ ρ R γ B C M L) (hR : 0 < R) (hγ : 0 < γ)
    (hC : 0 ≤ C) (hβ₀ : β₀ ≤ 0) (hκ₁ : κ₁ ∈ Ioc (0 : ℝ) 1)
    (hH : (1 - lowerValue β₀ r₀ ρ γ B C) / κ₁ + 1 ≤ H)
    (hL : 8 * (C * (ρ - r₀) + 1) / γ + (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ₁ + 4 ≤ L)
    {r κ : ℝ} (hr : r ∈ Icc r₀ ρ) (hκ : κ ∈ Icc κ₁ 1)
    (hβ : IsSetBound H k (𝒟.action (A₀ + (r₀ : ℂ) • Λ) R (confine κ)) β₀) :
    ∃ u φ b₁ b₂, 𝒟.IsFields R φ b₁ b₂ 0 0 ∧ ‖b₁‖ < R ∧ ‖b₂‖ < R ∧ ‖u‖ ≤ L ∧
      𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ = 0 ∧ current 𝒟.σ φ φ = (κ / √(1 + ‖u‖ ^ 2)) • u ∧
      𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) (u, φ) = 𝒟.value A₀ Λ R H k r κ ∧
      𝒟.value A₀ Λ R H k r κ = -⟪b₁, 𝒟.S₁ b₁⟫ / 2 + ⟪b₂, 𝒟.S₂ b₂⟫ / 2 - confine κ u ∧
      ∀ N' : Submodule ℝ (U × W), (∀ y ∈ N', y ≠ 0 →
        fderiv ℝ (fderiv ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ))) (u, φ) y y < 0) →
          finrank ℝ N' ≤ finrank ℝ U + 2 * k + 1 := by
  have hρ : 0 ≤ ρ - r₀ := by linarith [hr.1, hr.2]
  have hlow : lowerValue β₀ r₀ ρ γ B C ≤ 0 := by
    have : 0 ≤ C * (ρ - r₀) * (max B 0 + 2 / γ + 1) ^ 2 := by positivity
    unfold lowerValue
    linarith
  set a := lowerValue β₀ r₀ ρ γ B C with ha
  have hκ0 : κ ∈ Ioc (0 : ℝ) 1 := ⟨hκ₁.1.trans_le hκ.1, hκ.2⟩
  have hH1 : 1 ≤ H := le_trans (by
    have : 0 ≤ (1 - a) / κ₁ := div_nonneg (by linarith) hκ₁.1.le
    linarith) hH
  have hrest : 0 ≤ (|M| - a + 2) / κ₁ :=
    div_nonneg (by linarith [abs_nonneg M]) hκ₁.1.le
  have hL₁ : 8 * (C * (ρ - r₀) + 1) / γ + (|M| - a + 2) / κ + 4 ≤ L := by
    have : (|M| - a + 2) / κ ≤ (|M| - a + 2) / κ₁ :=
      div_le_div_of_nonneg_left (by linarith [abs_nonneg M]) hκ₁.1 hκ.1
    linarith
  have hL₂ : (M / 2 - (a - 1) + 1) / κ + 1 ≤ L := by
    have h0 : M / 2 - (a - 1) + 1 ≤ |M| - a + 2 := by
      linarith [le_abs_self M, abs_nonneg M]
    have h1 : (M / 2 - (a - 1) + 1) / κ ≤ (|M| - a + 2) / κ₁ :=
      div_le_div₀ (by linarith [abs_nonneg M]) h0 hκ₁.1 hκ.1
    have h2 : 0 ≤ 8 * (C * (ρ - r₀) + 1) / γ := by positivity
    linarith
  obtain ⟨hset, hc1, hc0⟩ := 𝒟.value_mem_Icc h hR hγ hC hβ₀ hr hκ0 hL₁ hβ
  set f := 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) with hf
  set c := 𝒟.value A₀ Λ R H k r κ with hc
  -- the data at a critical point of the level `c`
  have hcrit : ∀ x : U × W, fderiv ℝ f x = 0 → f x = c → ∃ b₁ b₂,
      𝒟.IsFields R x.2 b₁ b₂ 0 0 ∧ ‖b₁‖ < R ∧ ‖b₂‖ < R ∧ ‖x.1‖ ≤ L ∧
      𝒟.total (A₀ + (r : ℂ) • Λ) x.1 b₁ b₂ x.2 = 0 ∧
      current 𝒟.σ x.2 x.2 = (κ / √(1 + ‖x.1‖ ^ 2)) • x.1 ∧
      c = -⟪b₁, 𝒟.S₁ b₁⟫ / 2 + ⟪b₂, 𝒟.S₂ b₂⟫ / 2 - confine κ x.1 := by
    rintro ⟨u, φ⟩ hx hxc
    have hu := (h.bound_of_near_critical hR hγ hκ0 hL₂ hr (u := u) (φ := φ)
      (by change a - 1 ≤ f (u, φ); rw [hxc]; linarith)
      (by
        have h0 : ‖fderiv ℝ f (u, φ)‖ = 0 := by
          rw [hx]
          exact ContinuousLinearMap.opNorm_zero
        change (1 + ‖(u, φ)‖) * ‖fderiv ℝ f (u, φ)‖ ≤ 1
        rw [h0, mul_zero]
        exact zero_le_one)).1
    obtain ⟨b₁, b₂, ν₁, ν₂, hb, hfv, -, -, e3, hder⟩ :=
      𝒟.exists_fields_le_fderiv (h.symm r) hR hκ0.1.le u φ
    have hT : 𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ = 0 := by
      have h1 := hder 0 (𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ)
      have h2 : fderiv ℝ f (u, φ) = 0 := hx
      rw [h2, inner_zero_left, add_zero, zero_apply] at h1
      have h3 : reInner (𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ)
          (𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ) = ‖𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [h3] at h1
      have h4 : ‖𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ‖ ^ 2 = 0 := by linarith
      simpa using h4
    have hcur : current 𝒟.σ φ φ = (κ / √(1 + ‖u‖ ^ 2)) • u := by
      have h1 := hder (current 𝒟.σ φ φ - (κ / √(1 + ‖u‖ ^ 2)) • u) 0
      have h2 : fderiv ℝ f (u, φ) = 0 := hx
      rw [h2, zero_apply, real_inner_self_eq_norm_sq] at h1
      have h3 : reInner (𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ) 0 = 0 := by simp [reInner]
      rw [h3, mul_zero, zero_add] at h1
      exact sub_eq_zero.1 (by simpa using h1.symm)
    obtain ⟨h₁, h₂⟩ := h.free r hr u φ b₁ b₂ ν₁ ν₂ hu hb hT (by rw [hcur]; exact e3.trans hκ.2)
    obtain rfl := hb.free₁ h₁
    obtain rfl := hb.free₂ h₂
    refine ⟨b₁, b₂, hb, h₁, h₂, hu, hT, hcur, ?_⟩
    rw [← hxc]
    rw [hf, hfv, hT]
    simp only [reInner, inner_zero_right, Complex.zero_re]
    ring
  have hC' : IsCeramiAt f (setValue H k f) := by
    intro x hx hx'
    have := FiniteDimensional.proper ℝ U
    have := FiniteDimensional.proper ℂ W
    have h1 : ∀ᶠ n in atTop, x n ∈ closedBall (0 : U × W) (max L (max B 0 + 2 / γ + 1)) := by
      filter_upwards [hx.eventually (lt_mem_nhds (show a - 1 < setValue H k f by
        change a - 1 < c; linarith)), hx'.eventually (gt_mem_nhds zero_lt_one)] with n h2 h3
      have h4 := h.bound_of_near_critical hR hγ hκ0 hL₂ hr (u := (x n).1) (φ := (x n).2)
        h2.le h3.le
      rw [mem_closedBall_zero_iff]
      exact max_le_max h4.1 h4.2
    obtain ⟨y, -, φ, hφ, hy⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall
      h1.frequently
    exact ⟨y, φ, hφ, hy⟩
  have hreg := 𝒟.hasFDerivAt_action (A₀ + (r : ℂ) • Λ) (h.symm r) hR (contDiff_confine κ)
  have hdiff : Differentiable ℝ f := fun x ↦
    (hreg.2 x.1 x.2).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  obtain ⟨x, hx, hxc, hind⟩ := exists_critical_setValue_index hdiff hreg.1
    (fun u w z hz ↦ 𝒟.action_smul _ R _ u w z hz) hset (fun v hv ↦ by
      rw [hf, 𝒟.action_zero hR]
      have h1 : ‖H • v‖ = H := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by linarith)]
      have h2 : H ≤ √(1 + ‖H • v‖ ^ 2) := Real.le_sqrt_of_sq_le (by rw [h1]; linarith)
      have h3 : (1 - a) / κ₁ ≤ √(1 + ‖H • v‖ ^ 2) - 1 := by linarith
      have h4 : 1 - a ≤ confine κ (H • v) := by
        rw [div_le_iff₀ hκ₁.1] at h3
        refine h3.trans ?_
        rw [confine, mul_comm]
        exact mul_le_mul_of_nonneg_right hκ.1 (by linarith)
      change _ < c
      linarith) hC' (fun x hx hxc ↦ by
      obtain ⟨b₁, b₂, hb, h₁, h₂, -⟩ := hcrit x hx hxc
      exact (𝒟.second_derivative_action _ (contDiff_confine κ) hb h₁ h₂).1)
  obtain ⟨b₁, b₂, hb, h₁, h₂, hu, hT, hcur, hval⟩ := hcrit x hx hxc
  exact ⟨x.1, x.2, b₁, b₂, hb, h₁, h₂, hu, hT, hcur, hxc, hval, hind⟩

omit [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] in
/- The envelope of the current is analytic where the maximizer has norm less than `R`. -/
private theorem analyticAt_envelope {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {S : V →L[ℝ] V} (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) {μ : ℝ} (hμ : 0 < μ)
    (hpos : ∀ x, μ * ‖x‖ ^ 2 ≤ ⟪x, S x⟫) {σ : V →ₗ[ℝ] W →L[ℂ] W} {b : V} {φ : W}
    (hb : S b = current σ φ φ) (hbR : ‖b‖ < R) (u : U) :
    AnalyticAt ℝ (fun x : U × W ↦ ballEnvelope S R (current σ x.2 x.2)) (u, φ) := by
  have hi : Function.Injective (S : V →ₗ[ℝ] V) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have h := hpos x
    have h0 : S x = 0 := hx
    rw [h0, inner_zero_right] at h
    simpa using le_antisymm (nonpos_of_mul_nonpos_right h hμ) (sq_nonneg _)
  let T : V →L[ℝ] V :=
    LinearMap.toContinuousLinearMap (LinearEquiv.ofInjectiveEndo _ hi).symm.toLinearMap
  have hT : ∀ j, S (T j) = j := (LinearEquiv.ofInjectiveEndo _ hi).apply_symm_apply
  have hT' : ∀ x, T (S x) = x := (LinearEquiv.ofInjectiveEndo _ hi).symm_apply_apply
  have hcur : ContDiff ℝ ω fun x : U × W ↦ current σ x.2 x.2 := contDiff_current σ
  have h1 : ∀ᶠ x : U × W in 𝓝 (u, φ), ‖T (current σ x.2 x.2)‖ < R := by
    have h : Continuous fun x : U × W ↦ ‖T (current σ x.2 x.2)‖ :=
      (T.continuous.comp hcur.continuous).norm
    refine h.continuousAt.eventually_lt continuousAt_const ?_
    change ‖T (current σ φ φ)‖ < R
    rwa [← hb, hT']
  have h2 : ContDiff ℝ ω fun x : U × W ↦ ⟪T (current σ x.2 x.2), current σ x.2 x.2⟫ / 2 :=
    ((T.contDiff.comp hcur).inner ℝ hcur).div_const 2
  refine h2.contDiffAt.analyticAt.congr (h1.mono fun x hx ↦ ?_)
  change _ = ballEnvelope S R (current σ x.2 x.2)
  rw [(ballEnvelope_of_norm_lt S hS hμ hpos (hT _) hx).1, hT]

omit [MeasurableSpace U] [BorelSpace U] in
/- **Analyticity.** Near a point with free fields the truncated action is an analytic function of
`r`, `κ`, `u` and `φ` together. -/
theorem analyticAt_action {r κ : ℝ} {u : U} {φ : W} {b₁ : V₁} {b₂ : V₂}
    (hb : 𝒟.IsFields R φ b₁ b₂ 0 0) (h₁ : ‖b₁‖ < R) (h₂ : ‖b₂‖ < R) :
    AnalyticAt ℝ (fun z : (ℝ × ℝ) × (U × W) ↦
      𝒟.action (A₀ + (z.1.1 : ℂ) • Λ) R (confine z.1.2) z.2) ((r, κ), (u, φ)) := by
  have e₁ : AnalyticAt ℝ (fun x : U × W ↦ ballEnvelope 𝒟.S₁ R (current 𝒟.σ₁ x.2 x.2)) (u, φ) :=
    analyticAt_envelope 𝒟.symmS₁ 𝒟.pos 𝒟.le₁ (by simpa using hb.eq₁) h₁ u
  have e₂ : AnalyticAt ℝ (fun x : U × W ↦ ballEnvelope 𝒟.S₂ R (current 𝒟.σ₂ x.2 x.2)) (u, φ) :=
    analyticAt_envelope 𝒟.symmS₂ 𝒟.pos 𝒟.le₂ (by simpa using hb.eq₂) h₂ u
  have q₁ : ContDiff ℝ ω fun z : (ℝ × ℝ) × (U × W) ↦ reInner z.2.2 ((A₀ + 𝒟.σ z.2.1) z.2.2) :=
    (contDiff_quadratic A₀ 𝒟.σ).comp contDiff_snd
  have hΛ : ContDiff ℝ ω fun x : U × W ↦ reInner x.2 (Λ x.2) := by
    have h := contDiff_quadratic (n := ω) Λ (0 : U →ₗ[ℝ] W →L[ℂ] W)
    have h' : ∀ u : U, Λ + (0 : U →ₗ[ℝ] W →L[ℂ] W) u = Λ := fun _ ↦ add_zero Λ
    simpa only [h'] using h
  have q₂ : ContDiff ℝ ω fun z : (ℝ × ℝ) × (U × W) ↦ z.1.1 * reInner z.2.2 (Λ z.2.2) :=
    (contDiff_fst.comp contDiff_fst).mul (hΛ.comp contDiff_snd)
  have q₃ : ContDiff ℝ ω fun z : (ℝ × ℝ) × (U × W) ↦ confine z.1.2 z.2.1 := by
    unfold confine
    refine (contDiff_snd.comp contDiff_fst).mul (ContDiff.sub ?_ contDiff_const)
    exact (contDiff_const.add ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd))).sqrt
      fun x ↦ (by positivity : (0 : ℝ) < 1 + ‖x.2.1‖ ^ 2).ne'
  have h := (((q₁.contDiffAt (x := ((r, κ), (u, φ)))).analyticAt.add
    q₂.contDiffAt.analyticAt).neg.add (e₁.comp_of_eq analyticAt_snd rfl)).sub
      (e₂.comp_of_eq analyticAt_snd rfl) |>.sub q₃.contDiffAt.analyticAt
  refine h.congr (Eventually.of_forall fun z ↦ ?_)
  simp only [action, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Function.comp_apply, reInner,
    add_apply, smul_apply, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  ring

end ActionData

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
