/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.TruncatedValues

/-!
# Selected critical points of the truncated action

The min-max values of the truncated action are Lipschitz in the operator parameter `r` and in the
factor `κ` of the confining function, and the critical points at the values, of bounded index, form
a compact set when `r` and `κ` vary.
-/

@[expose] public section

open Metric Set Filter Module MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U V₁ V₂ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

namespace ActionData

variable [MeasurableSpace U] [BorelSpace U] (𝒟 : ActionData U V₁ V₂ W) {A₀ Λ : W →L[ℂ] W}
  {β₀ r₀ ρ R γ B C M L κ₁ H : ℝ} {k : ℕ}

/- The point `x = (u, φ)` solves, with free fields, the equations for a critical point of the
truncated action for `r` and `κ`, the min-max value is given by the formula for the action at such
points, and the negative subspaces of the second derivative of the action at `x` have dimension at
most `dim U + 2 k + 1`. In an admissible range these are the critical points at the min-max value
with this index bound (`isSelected_iff`). -/
def IsSelected (A₀ Λ : W →L[ℂ] W) (R H : ℝ) (k : ℕ) (r κ : ℝ) (x : U × W) : Prop :=
  ∃ b₁ b₂, 𝒟.IsFields R x.2 b₁ b₂ 0 0 ∧ ‖b₁‖ < R ∧ ‖b₂‖ < R ∧
    𝒟.total (A₀ + (r : ℂ) • Λ) x.1 b₁ b₂ x.2 = 0 ∧
    current 𝒟.σ x.2 x.2 = (κ / √(1 + ‖x.1‖ ^ 2)) • x.1 ∧
    𝒟.value A₀ Λ R H k r κ = -⟪b₁, 𝒟.S₁ b₁⟫ / 2 + ⟪b₂, 𝒟.S₂ b₂⟫ / 2 - confine κ x.1 ∧
    ∀ N : Submodule ℝ (U × W), (∀ y ∈ N, y ≠ 0 →
      fderiv ℝ (fderiv ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ))) x y y < 0) →
        finrank ℝ N ≤ finrank ℝ U + 2 * k + 1

/- The hypotheses under which the min-max values are studied, for confining factors in
`[κ₁, 1]`. -/
structure IsAdmissibleRange (A₀ Λ : W →L[ℂ] W) (β₀ r₀ ρ R γ B C M L κ₁ H : ℝ) (k : ℕ) :
    Prop where
  /- The action satisfies the operator, field and large-vector estimates on the range. -/
  bounds : 𝒟.HasBounds A₀ Λ r₀ ρ R γ B C M L
  /- The truncation radius is positive. -/
  pos_R : 0 < R
  /- The constant controlling the gradient at large vectors is positive. -/
  pos_γ : 0 < γ
  /- The quadratic bound on the varying operator has a nonnegative coefficient. -/
  nonneg_C : 0 ≤ C
  /- The least confining factor belongs to `(0, 1]`. -/
  mem_κ₁ : κ₁ ∈ Ioc (0 : ℝ) 1
  /- The boundary radius is large enough that the confining term forces boundary values below the
  lower bound for every permitted confining factor. -/
  le_H : (1 - lowerValue β₀ r₀ ρ γ B C) / κ₁ + 1 ≤ H
  /- The band contains the real-coordinate region needed for the critical point and transport
  estimates at the least confining factor. -/
  le_L : 8 * (C * (ρ - r₀) + 1) / γ + (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ₁ + 4 ≤ L
  /- The initial lower bound is nonpositive. -/
  nonpos_β₀ : β₀ ≤ 0
  /- At `r₀` every family of order `k` attains at least `β₀` for each permitted confining
  factor. -/
  low : ∀ κ ∈ Icc κ₁ 1, IsSetBound H k (𝒟.action (A₀ + (r₀ : ℂ) • Λ) R (confine κ)) β₀

namespace IsAdmissibleRange

variable {𝒟}

omit [FiniteDimensional ℂ W] in
/- In an admissible range containing `r`, the lower bound for the selected values is
nonpositive. -/
theorem lowerValue_nonpos (h : 𝒟.IsAdmissibleRange A₀ Λ β₀ r₀ ρ R γ B C M L κ₁ H k) {r : ℝ}
    (hr : r ∈ Icc r₀ ρ) : lowerValue β₀ r₀ ρ γ B C ≤ 0 := by
  have := h.nonneg_C
  have : 0 ≤ ρ - r₀ := by linarith [hr.1, hr.2]
  have hγ := h.pos_γ
  have : 0 ≤ C * (ρ - r₀) * (max B 0 + 2 / γ + 1) ^ 2 := by positivity
  unfold lowerValue
  linarith [h.nonpos_β₀]

omit [FiniteDimensional ℂ W] in
/- In an admissible range containing `r`, the boundary radius is at least one. -/
theorem one_le_H (h : 𝒟.IsAdmissibleRange A₀ Λ β₀ r₀ ρ R γ B C M L κ₁ H k) {r : ℝ}
    (hr : r ∈ Icc r₀ ρ) : 1 ≤ H := by
  have h1 : 0 ≤ (1 - lowerValue β₀ r₀ ρ γ B C) / κ₁ :=
    div_nonneg (by linarith [h.lowerValue_nonpos hr]) h.mem_κ₁.1.le
  linarith [h.le_H]

omit [FiniteDimensional ℂ W] in
/- At admissible parameters `r` and `κ`, the band width controls both the displacement estimate
and the real-coordinate bound at confining factor `κ`. -/
theorem levels_le (h : 𝒟.IsAdmissibleRange A₀ Λ β₀ r₀ ρ R γ B C M L κ₁ H k) {r κ : ℝ}
    (hr : r ∈ Icc r₀ ρ) (hκ : κ ∈ Icc κ₁ 1) :
    8 * (C * (ρ - r₀) + 1) / γ ≤ L ∧ (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ + 4 ≤ L := by
  have hC := h.nonneg_C
  have hγ := h.pos_γ
  have hρ : 0 ≤ ρ - r₀ := by linarith [hr.1, hr.2]
  have h1 : 0 ≤ 8 * (C * (ρ - r₀) + 1) / γ := by positivity
  have h2 : 0 ≤ |M| - lowerValue β₀ r₀ ρ γ B C + 2 := by
    linarith [abs_nonneg M, h.lowerValue_nonpos hr]
  have h3 : (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ ≤ (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ₁ :=
    div_le_div_of_nonneg_left h2 h.mem_κ₁.1 hκ.1
  have h4 : 0 ≤ (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ₁ := div_nonneg h2 h.mem_κ₁.1.le
  constructor <;> linarith [h.le_L]

/- At admissible parameters `r` and `κ`, every family attains at least the common lower bound and
the min-max value lies between that bound and zero. -/
theorem value_mem (h : 𝒟.IsAdmissibleRange A₀ Λ β₀ r₀ ρ R γ B C M L κ₁ H k) {r κ : ℝ}
    (hr : r ∈ Icc r₀ ρ) (hκ : κ ∈ Icc κ₁ 1) :
    IsSetBound H k (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ)) (lowerValue β₀ r₀ ρ γ B C) ∧
      𝒟.value A₀ Λ R H k r κ ∈ Icc (lowerValue β₀ r₀ ρ γ B C) 0 := by
  refine 𝒟.value_mem_Icc h.bounds h.pos_R h.pos_γ h.nonneg_C h.nonpos_β₀ hr
    ⟨h.mem_κ₁.1.trans_le hκ.1, hκ.2⟩ (le_trans ?_ h.le_L) (h.low κ hκ)
  have h1 : (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ ≤
      (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ₁ :=
    div_le_div_of_nonneg_left (by linarith [abs_nonneg M, h.lowerValue_nonpos hr]) h.mem_κ₁.1 hκ.1
  linarith

omit [FiniteDimensional ℂ W] in
/- A family whose maximum is close to the value. -/
private theorem exists_family (h : 𝒟.IsAdmissibleRange A₀ Λ β₀ r₀ ρ R γ B C M L κ₁ H k) {r κ : ℝ}
    (hκ : κ ∈ Icc κ₁ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (P : Set (U × EuclideanSpace ℂ (Fin K))) (g : U × EuclideanSpace ℂ (Fin K) → U × W),
      IsParam k P ∧ IsFamily H P g ∧ ∀ q ∈ P,
        𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) (g q) ≤ 𝒟.value A₀ Λ R H k r κ + ε := by
  obtain ⟨Q, hQ⟩ := exists_param_of_le (U := U) (k := k) le_rfl
  have hne : {c | ∃ (K : ℕ) (P : Set (U × EuclideanSpace ℂ (Fin K)))
      (g : U × EuclideanSpace ℂ (Fin K) → U × W), IsParam k P ∧ IsFamily H P g ∧
        ∀ q ∈ P, 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) (g q) ≤ c}.Nonempty := by
    refine ⟨0, k + 1, Q, fun q ↦ (H • q.1, 0), hQ,
      ⟨by fun_prop, fun q _ z _ ↦ by simp, fun q _ _ ↦ rfl⟩,
      fun q _ ↦ ?_⟩
    rw [𝒟.action_zero h.pos_R]
    have h1 : 1 ≤ √(1 + ‖H • q.1‖ ^ 2) := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖H • q.1‖])
    exact neg_nonpos.2 (mul_nonneg (h.mem_κ₁.1.le.trans hκ.1) (by linarith))
  obtain ⟨c, ⟨K, P, g, hP, hg, hc⟩, hlt⟩ := exists_lt_of_csInf_lt hne
    (show sInf _ < 𝒟.value A₀ Λ R H k r κ + ε from lt_add_of_pos_right _ hε)
  exact ⟨K, P, g, hP, hg, fun q hq ↦ (hc q hq).trans hlt.le⟩

end IsAdmissibleRange

/- For `a > 0`, the radial retraction of `u` to the ball of radius `a`, with a factor for `φ` that
vanishes for `u` outside this ball. -/
private noncomputable def squeeze (a : ℝ) (x : U × W) : U × W :=
  ((a / max a ‖x.1‖) • x.1, max 0 (min 1 (a - ‖x.1‖)) • x.2)

private theorem value_le_add (h : 𝒟.IsAdmissibleRange A₀ Λ β₀ r₀ ρ R γ B C M L κ₁ H k)
    {r κ κ' : ℝ} (hr : r ∈ Icc r₀ ρ) (hκ : κ ∈ Icc κ₁ 1) (hκ' : κ' ∈ Icc κ₁ 1) :
    𝒟.value A₀ Λ R H k r κ' ≤ 𝒟.value A₀ Λ R H k r κ + (H + L) * |κ - κ'| := by
  have hH := h.one_le_H hr
  have hlow := h.lowerValue_nonpos hr
  have hκ0 : 0 < κ := h.mem_κ₁.1.trans_le hκ.1
  obtain ⟨hL8, hL4⟩ := h.levels_le hr hκ
  have hq : 0 ≤ (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ :=
    div_nonneg (by linarith [abs_nonneg M]) hκ0.le
  set a := H + L with ha
  have ha0 : 0 < a := by linarith
  have hshrink := 𝒟.exists_shrink (r := r) (β := lowerValue β₀ r₀ ρ γ B C) (L₀ := a - 1) h.bounds
    h.pos_R hκ0 (by
      have h1 : (M / 2 - lowerValue β₀ r₀ ρ γ B C + 1) / κ ≤
          (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ :=
        div_le_div_of_nonneg_right (by linarith [le_abs_self M, abs_nonneg M]) hκ0.le
      linarith)
  -- the squeezed point has a value not above the maximum of the old value and `lowerValue`
  have hval : ∀ x : U × W, 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) (squeeze a x) ≤
      max (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) x) (lowerValue β₀ r₀ ρ γ B C) := by
    rintro ⟨u, φ⟩
    rcases le_or_gt ‖u‖ a with hu | hu
    · have h1 : (a / max a ‖u‖) • u = u := by rw [max_eq_left hu, div_self ha0.ne', one_smul]
      simp only [squeeze, h1]
      rcases le_or_gt (a - 1) ‖u‖ with h2 | h2
      · exact hshrink u φ h2 _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      · rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
        exact le_max_left _ _
    · have h1 : max 0 (min 1 (a - ‖u‖)) = 0 :=
        max_eq_left ((min_le_right _ _).trans (by linarith))
      simp only [squeeze, h1, zero_smul]
      have h2 : ‖(a / max a ‖u‖) • u‖ = a := by
        rw [max_eq_right hu.le, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (ha0.trans hu).ne']
      have h3 := hshrink ((a / max a ‖u‖) • u) 0 (by rw [h2]; linarith) 0 ⟨le_rfl, zero_le_one⟩
      refine le_max_of_le_right ?_
      rw [𝒟.action_zero h.pos_R]
      have h4 : (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ ≤
          √(1 + ‖(a / max a ‖u‖) • u‖ ^ 2) - 1 := by
        have h5 : a ≤ √(1 + ‖(a / max a ‖u‖) • u‖ ^ 2) :=
          Real.le_sqrt_of_sq_le (by rw [h2]; linarith)
        linarith
      rw [div_le_iff₀ hκ0] at h4
      unfold confine
      linarith [abs_nonneg M]
  have hcont : Continuous (squeeze a : U × W → U × W) := by
    have h1 : Continuous fun x : U × W ↦ a / max a ‖x.1‖ :=
      continuous_const.div (continuous_const.max continuous_fst.norm)
        fun x ↦ (ha0.trans_le (le_max_left _ _)).ne'
    have h2 : Continuous fun x : U × W ↦ max 0 (min 1 (a - ‖x.1‖)) := by fun_prop
    exact (h1.smul continuous_fst).prodMk (h2.smul continuous_snd)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨K, P, g, hP, hg, hc⟩ := h.exists_family (r := r) hκ hε
  refine csInf_le ⟨lowerValue β₀ r₀ ρ γ B C, ?_⟩ ⟨K, P, squeeze a ∘ g, hP,
    ⟨hcont.comp_continuousOn hg.continuousOn, fun q hq z hz ↦ ?_, fun q hq hv ↦ ?_⟩, fun q hq ↦ ?_⟩
  · rintro c ⟨K', P', g', hP', hg', hc'⟩
    obtain ⟨q, hq, h1⟩ := (h.value_mem hr hκ').1 K' P' g' hP' hg'
    exact h1.trans (hc' q hq)
  · simp only [Function.comp_apply, hg.equivariant q hq z hz, squeeze]
    exact Prod.ext rfl (smul_comm _ _ _)
  · have h1 : ‖H • q.1‖ = H := by
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by linarith)]
    simp only [Function.comp_apply, hg.boundary q hq hv, squeeze, h1, smul_zero]
    rw [max_eq_left (by linarith), div_self ha0.ne', one_smul]
  · have h1 := (hval (g q)).trans (max_le (hc q hq)
      (by linarith [(h.value_mem hr hκ).2.1] : lowerValue β₀ r₀ ρ γ B C ≤ _))
    have h2 : ‖(squeeze a (g q)).1‖ ≤ a := by
      simp only [squeeze]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_le_iff₀ (ha0.trans_le (le_max_left _ _))]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) ha0.le
    have h3 : √(1 + ‖(squeeze a (g q)).1‖ ^ 2) - 1 ≤ a := by
      have h4 : √(1 + ‖(squeeze a (g q)).1‖ ^ 2) ≤ 1 + ‖(squeeze a (g q)).1‖ :=
        Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (squeeze a (g q)).1]⟩
      linarith
    have h4 : 0 ≤ √(1 + ‖(squeeze a (g q)).1‖ ^ 2) - 1 := by
      have := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖(squeeze a (g q)).1‖] :
        1 ≤ 1 + ‖(squeeze a (g q)).1‖ ^ 2)
      linarith
    have h5 : 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ') (squeeze a (g q)) =
        𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) (squeeze a (g q)) +
          (κ - κ') * (√(1 + ‖(squeeze a (g q)).1‖ ^ 2) - 1) := by
      simp only [action, confine]
      ring
    have h6 : (κ - κ') * (√(1 + ‖(squeeze a (g q)).1‖ ^ 2) - 1) ≤ a * |κ - κ'| := by
      calc _ ≤ |κ - κ'| * (√(1 + ‖(squeeze a (g q)).1‖ ^ 2) - 1) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h4
        _ ≤ |κ - κ'| * a := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = a * |κ - κ'| := mul_comm _ _
    simp only [Function.comp_apply]
    linarith

/- **The values are Lipschitz in `κ`** in an admissible range, with the constant `H + L`. For the
proof, families can be chosen with `‖u‖ ≤ H + L`. -/
theorem abs_value_sub_le_confine (h : 𝒟.IsAdmissibleRange A₀ Λ β₀ r₀ ρ R γ B C M L κ₁ H k)
    {r κ κ' : ℝ} (hr : r ∈ Icc r₀ ρ) (hκ : κ ∈ Icc κ₁ 1) (hκ' : κ' ∈ Icc κ₁ 1) :
    |𝒟.value A₀ Λ R H k r κ - 𝒟.value A₀ Λ R H k r κ'| ≤ (H + L) * |κ - κ'| := by
  have h1 := 𝒟.value_le_add h hr hκ hκ'
  have h2 := 𝒟.value_le_add h hr hκ' hκ
  rw [abs_sub_comm κ' κ] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [FiniteDimensional ℝ U] [FiniteDimensional ℂ W] [MeasurableSpace U] [BorelSpace U] in
/- The fields of a vector are unique. -/
theorem IsFields.unique {𝒟 : ActionData U V₁ V₂ W} (hR : 0 < R) {φ : W} {b₁ b₁' : V₁} {b₂ b₂' : V₂}
    {ν₁ ν₂ ν₁' ν₂' : ℝ} (hb : 𝒟.IsFields R φ b₁ b₂ ν₁ ν₂) (hb' : 𝒟.IsFields R φ b₁' b₂' ν₁' ν₂') :
    b₁ = b₁' ∧ b₂ = b₂' := by
  obtain ⟨β₁, -, -, h₁, -⟩ := exists_ballEnvelope_maximizer 𝒟.S₁ 𝒟.symmS₁ 𝒟.pos 𝒟.le₁
  obtain ⟨β₂, -, -, h₂, -⟩ := exists_ballEnvelope_maximizer 𝒟.S₂ 𝒟.symmS₂ 𝒟.pos 𝒟.le₂
  exact ⟨(h₁ R hR _ _ _ hb.norm₁ hb.nonneg₁ hb.eq₁ hb.free₁).trans
      (h₁ R hR _ _ _ hb'.norm₁ hb'.nonneg₁ hb'.eq₁ hb'.free₁).symm,
    (h₂ R hR _ _ _ hb.norm₂ hb.nonneg₂ hb.eq₂ hb.free₂).trans
      (h₂ R hR _ _ _ hb'.norm₂ hb'.nonneg₂ hb'.eq₂ hb'.free₂).symm⟩

omit [MeasurableSpace U] [BorelSpace U] in
/- At a critical point with `‖u‖ ≤ L` the fields are free and satisfy the critical equations. -/
theorem eqs_of_fderiv_eq_zero (h : 𝒟.HasBounds A₀ Λ r₀ ρ R γ B C M L) (hR : 0 < R) {κ : ℝ}
    (hκ : κ ∈ Ioc (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Icc r₀ ρ) {u : U} {φ : W} (hu : ‖u‖ ≤ L)
    (hx : fderiv ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ)) (u, φ) = 0) :
    ∃ b₁ b₂, 𝒟.IsFields R φ b₁ b₂ 0 0 ∧ ‖b₁‖ < R ∧ ‖b₂‖ < R ∧
      𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ = 0 ∧
      current 𝒟.σ φ φ = (κ / √(1 + ‖u‖ ^ 2)) • u ∧
      𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) (u, φ) =
        -⟪b₁, 𝒟.S₁ b₁⟫ / 2 + ⟪b₂, 𝒟.S₂ b₂⟫ / 2 - confine κ u := by
  obtain ⟨b₁, b₂, ν₁, ν₂, hb, hfv, -, -, e3, hder⟩ :=
    𝒟.exists_fields_le_fderiv (h.symm r) hR hκ.1.le u φ
  have hT : 𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ = 0 := by
    have h1 := hder 0 (𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ)
    rw [hx, inner_zero_left, add_zero, zero_apply] at h1
    have h3 : reInner (𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ)
        (𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ) = ‖𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [h3] at h1
    have h4 : ‖𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ‖ ^ 2 = 0 := by linarith
    simpa using h4
  have hcur : current 𝒟.σ φ φ = (κ / √(1 + ‖u‖ ^ 2)) • u := by
    have h1 := hder (current 𝒟.σ φ φ - (κ / √(1 + ‖u‖ ^ 2)) • u) 0
    rw [hx, zero_apply, real_inner_self_eq_norm_sq] at h1
    have h3 : reInner (𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ) 0 = 0 := by simp [reInner]
    rw [h3, mul_zero, zero_add] at h1
    exact sub_eq_zero.1 (by simpa using h1.symm)
  obtain ⟨h₁, h₂⟩ := h.free r hr u φ b₁ b₂ ν₁ ν₂ hu hb hT (by rw [hcur]; exact e3.trans hκ.2)
  obtain rfl := hb.free₁ h₁
  obtain rfl := hb.free₂ h₂
  refine ⟨b₁, b₂, hb, h₁, h₂, hT, hcur, ?_⟩
  rw [hfv, hT]
  simp only [reInner, inner_zero_right, Complex.zero_re]
  ring

omit [MeasurableSpace U] [BorelSpace U] in
/- The critical equations with free fields imply that the derivative vanishes. -/
private theorem fderiv_eq_zero_of_eqs (h : 𝒟.HasBounds A₀ Λ r₀ ρ R γ B C M L) (hR : 0 < R) {κ : ℝ}
    (hκ : 0 ≤ κ) (r : ℝ) {u : U} {φ : W} {b₁ : V₁} {b₂ : V₂} (hb : 𝒟.IsFields R φ b₁ b₂ 0 0)
    (hT : 𝒟.total (A₀ + (r : ℂ) • Λ) u b₁ b₂ φ = 0)
    (hcur : current 𝒟.σ φ φ = (κ / √(1 + ‖u‖ ^ 2)) • u) :
    fderiv ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ)) (u, φ) = 0 ∧
      𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) (u, φ) =
        -⟪b₁, 𝒟.S₁ b₁⟫ / 2 + ⟪b₂, 𝒟.S₂ b₂⟫ / 2 - confine κ u := by
  obtain ⟨b₁', b₂', ν₁, ν₂, hb', hfv, -, -, -, hder⟩ :=
    𝒟.exists_fields_le_fderiv (h.symm r) hR hκ u φ
  obtain ⟨rfl, rfl⟩ := hb.unique hR hb'
  constructor
  · refine ContinuousLinearMap.ext fun y ↦ ?_
    have h1 := hder y.1 y.2
    rw [hT, hcur, sub_self, inner_zero_right, add_zero] at h1
    have h2 : reInner (0 : W) y.2 = 0 := by simp [reInner]
    rw [h2, mul_zero] at h1
    exact h1
  · rw [hfv, hT]
    simp only [reInner, inner_zero_right, Complex.zero_re]
    ring

/- Critical points at the value are bounded. -/
theorem bound_of_isCritical (h : 𝒟.IsAdmissibleRange A₀ Λ β₀ r₀ ρ R γ B C M L κ₁ H k) {r κ : ℝ}
    (hr : r ∈ Icc r₀ ρ) (hκ : κ ∈ Icc κ₁ 1) {x : U × W}
    (h1 : fderiv ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ)) x = 0)
    (h2 : 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) x = 𝒟.value A₀ Λ R H k r κ) :
    ‖x.1‖ ≤ L ∧ ‖x.2‖ ≤ max B 0 + 2 / γ + 1 := by
  have hκ0 : κ ∈ Ioc (0 : ℝ) 1 := ⟨h.mem_κ₁.1.trans_le hκ.1, hκ.2⟩
  refine h.bounds.bound_of_near_critical h.pos_R h.pos_γ (a := lowerValue β₀ r₀ ρ γ B C) hκ0 ?_ hr
    (u := x.1) (φ := x.2) (by rw [show ((x.1, x.2) : U × W) = x from rfl, h2]
                              exact (h.value_mem hr hκ).2.1) ?_
  · have h3 : (M / 2 - lowerValue β₀ r₀ ρ γ B C + 1) / κ ≤
        (|M| - lowerValue β₀ r₀ ρ γ B C + 2) / κ :=
      div_le_div_of_nonneg_right (by linarith [le_abs_self M, abs_nonneg M]) hκ0.1.le
    linarith [(h.levels_le hr hκ).2]
  · have h0 : ‖fderiv ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ)) (x.1, x.2)‖ = 0 := by
      rw [show ((x.1, x.2) : U × W) = x from rfl, h1]
      exact ContinuousLinearMap.opNorm_zero
    rw [h0, mul_zero]
    exact zero_le_one

/- In an admissible range a point is selected exactly when it is a critical point at the value, of
bounded index. -/
theorem isSelected_iff (h : 𝒟.IsAdmissibleRange A₀ Λ β₀ r₀ ρ R γ B C M L κ₁ H k) {r κ : ℝ}
    (hr : r ∈ Icc r₀ ρ) (hκ : κ ∈ Icc κ₁ 1) (x : U × W) :
    𝒟.IsSelected A₀ Λ R H k r κ x ↔
      fderiv ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ)) x = 0 ∧
      𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) x = 𝒟.value A₀ Λ R H k r κ ∧
      ∀ N : Submodule ℝ (U × W), (∀ y ∈ N, y ≠ 0 →
        fderiv ℝ (fderiv ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ))) x y y < 0) →
          finrank ℝ N ≤ finrank ℝ U + 2 * k + 1 := by
  have hκ0 : κ ∈ Ioc (0 : ℝ) 1 := ⟨h.mem_κ₁.1.trans_le hκ.1, hκ.2⟩
  constructor
  · rintro ⟨b₁, b₂, hb, -, -, hT, hcur, hval, hind⟩
    obtain ⟨h1, h2⟩ := 𝒟.fderiv_eq_zero_of_eqs h.bounds h.pos_R hκ0.1.le r hb hT hcur
    exact ⟨h1, h2.trans hval.symm, hind⟩
  · rintro ⟨h1, h2, hind⟩
    have hu := (𝒟.bound_of_isCritical h hr hκ h1 h2).1
    obtain ⟨b₁, b₂, hb, h₁, h₂, hT, hcur, hval⟩ :=
      𝒟.eqs_of_fderiv_eq_zero h.bounds h.pos_R hκ0 hr (u := x.1) (φ := x.2) hu h1
    exact ⟨b₁, b₂, hb, h₁, h₂, hT, hcur, h2.symm.trans hval, hind⟩

/- Continuity of an affine combination with coefficients depending on the parameters. -/
private theorem continuousAt_add_smul_smul {Y Z : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f g l : Y → Z} {y : Y} {r κ : ℝ}
    (hf : ContinuousAt f y) (hg : ContinuousAt g y) (hl : ContinuousAt l y) :
    ContinuousAt (fun z : (ℝ × ℝ) × Y ↦ f z.2 - z.1.1 • g z.2 + (1 - z.1.2) • l z.2)
      ((r, κ), y) :=
  ((hf.comp_of_eq continuousAt_snd rfl).sub ((continuous_fst.comp continuous_fst).continuousAt.smul
    (hg.comp_of_eq continuousAt_snd rfl))).add
      ((continuous_const.sub (continuous_snd.comp continuous_fst)).continuousAt.smul
        (hl.comp_of_eq continuousAt_snd rfl))

/- A quadratic form that is negative on a subspace stays so under small changes. -/
private theorem eventually_neg_on {Z Y : Type*} [TopologicalSpace Z] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {T : Z → Y →L[ℝ] Y →L[ℝ] ℝ} {z₀ : Z}
    (hT : ContinuousAt T z₀) (N : Submodule ℝ Y) (hN : ∀ y ∈ N, y ≠ 0 → T z₀ y y < 0) :
    ∀ᶠ z in 𝓝 z₀, ∀ y ∈ N, y ≠ 0 → T z y y < 0 := by
  have := FiniteDimensional.proper ℝ Y
  have hK : IsCompact ((N : Set Y) ∩ sphere 0 1) :=
    (isCompact_sphere 0 1).inter_left N.isClosed_of_finiteDimensional
  have h1 : ∀ᶠ z in 𝓝 z₀, ∀ y ∈ (N : Set Y) ∩ sphere 0 1, T z y y < 0 := by
    refine hK.eventually_forall_of_forall_eventually fun y hy ↦ ?_
    have h2 : ContinuousAt (fun p : Z × Y ↦ T p.1 p.2 p.2) (z₀, y) :=
      ((hT.comp_of_eq continuousAt_fst rfl).clm_apply continuousAt_snd).clm_apply continuousAt_snd
    refine h2.eventually_lt continuousAt_const (hN y hy.1 fun h0 ↦ ?_)
    have := mem_sphere_zero_iff_norm.1 hy.2
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  filter_upwards [h1] with z hz y hy hy0
  have h3 : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have h4 := hz (‖y‖⁻¹ • y) ⟨N.smul_mem _ hy, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3.ne']⟩
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul] at h4
  have h5 : 0 < ‖y‖⁻¹ := inv_pos.2 h3
  by_contra! h6
  exact absurd h4 (not_lt.2 (mul_nonneg h5.le (mul_nonneg h5.le h6)))

/- For an affine family of functions, a second derivative that is negative on a subspace stays so
for nearby parameters and points. -/
private theorem eventually_neg_of_affine {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {f₀ q g : Y → ℝ} {x : Y} (h₀ : ContDiffAt ℝ 2 f₀ x)
    (hq : ContDiff ℝ 2 q) (hg : ContDiff ℝ 2 g) {F : ℝ → ℝ → Y → ℝ}
    (hF : ∀ r κ, fderiv ℝ (F r κ) =
      fun y ↦ fderiv ℝ f₀ y - r • fderiv ℝ q y + (1 - κ) • fderiv ℝ g y) {r κ : ℝ}
    (N : Submodule ℝ Y) (hN : ∀ y ∈ N, y ≠ 0 → fderiv ℝ (fderiv ℝ (F r κ)) x y y < 0) :
    ∀ᶠ z in 𝓝 (((r, κ), x) : (ℝ × ℝ) × Y), ∀ y ∈ N, y ≠ 0 →
      fderiv ℝ (fderiv ℝ (F z.1.1 z.1.2)) z.2 y y < 0 := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ f₀) x := h₀.fderiv_right (by norm_num)
  have hq1 : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (by norm_num)
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  let T : (ℝ × ℝ) × Y → Y →L[ℝ] Y →L[ℝ] ℝ := fun z ↦ fderiv ℝ (fderiv ℝ f₀) z.2 -
    z.1.1 • fderiv ℝ (fderiv ℝ q) z.2 + (1 - z.1.2) • fderiv ℝ (fderiv ℝ g) z.2
  have hTeq : ∀ᶠ z in 𝓝 (((r, κ), x) : (ℝ × ℝ) × Y),
      fderiv ℝ (fderiv ℝ (F z.1.1 z.1.2)) z.2 = T z := by
    have h3 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fderiv ℝ f₀) y :=
      (h₁.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    filter_upwards [(continuous_snd.tendsto (((r, κ), x) : (ℝ × ℝ) × Y)).eventually h3] with z hz
    rw [hF]
    exact ((hz.hasFDerivAt.sub ((hq1.differentiable (by norm_num) z.2).hasFDerivAt.const_smul
      z.1.1)).add ((hg1.differentiable (by norm_num) z.2).hasFDerivAt.const_smul
        (1 - z.1.2))).fderiv
  have hTc : ContinuousAt T ((r, κ), x) :=
    continuousAt_add_smul_smul (h₁.fderiv_right (m := 0) (by norm_num)).continuousAt
      (hq1.continuous_fderiv (by norm_num)).continuousAt
        (hg1.continuous_fderiv (by norm_num)).continuousAt
  have hNT : ∀ y ∈ N, y ≠ 0 → T ((r, κ), x) y y < 0 := fun y hy hy0 ↦ by
    rw [← hTeq.self_of_nhds]
    exact hN y hy hy0
  filter_upwards [eventually_neg_on hTc N hNT, hTeq] with z h3 h4 y hy hy0
  rw [h4]
  exact h3 y hy hy0

omit [FiniteDimensional ℝ U] [FiniteDimensional ℂ W] [MeasurableSpace U] [BorelSpace U] in
/- The dependence of the action on the parameters is affine. -/
theorem action_eq (r κ : ℝ) : 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) =
    fun x ↦ 𝒟.action A₀ R (confine 1) x - r * reInner x.2 (Λ x.2) + (1 - κ) * confine 1 x.1 := by
  funext x
  simp only [action, confine, reInner, add_apply, smul_apply, inner_add_right, inner_smul_right,
    Complex.add_re, Complex.re_ofReal_mul]
  ring

omit [MeasurableSpace U] [BorelSpace U] in
/- The quadratic form of `Λ` is smooth. -/
private theorem contDiff_reInner (Λ : W →L[ℂ] W) {n : ℕ∞ω} :
    ContDiff ℝ n fun x : U × W ↦ reInner x.2 (Λ x.2) := by
  have h1 := contDiff_quadratic (n := n) Λ (0 : U →ₗ[ℝ] W →L[ℂ] W)
  have h2 : ∀ u : U, Λ + (0 : U →ₗ[ℝ] W →L[ℂ] W) u = Λ := fun _ ↦ add_zero Λ
  simpa only [h2] using h1

omit [MeasurableSpace U] [BorelSpace U] in
/- The first derivative of the action as a function of the parameters and of the point. -/
private theorem fderiv_action_eq (h : 𝒟.HasBounds A₀ Λ r₀ ρ R γ B C M L) (hR : 0 < R) (r κ : ℝ) :
    fderiv ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ)) =
      fun x ↦ fderiv ℝ (𝒟.action A₀ R (confine 1)) x -
        r • fderiv ℝ (fun x : U × W ↦ reInner x.2 (Λ x.2)) x +
          (1 - κ) • fderiv ℝ (fun x : U × W ↦ confine 1 x.1) x := by
  funext x
  have h1 : DifferentiableAt ℝ (𝒟.action A₀ R (confine 1)) x :=
    ((𝒟.hasFDerivAt_action A₀ h.symm₀ hR (contDiff_confine 1)).2
      x.1 x.2).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have h2 : DifferentiableAt ℝ (fun x : U × W ↦ reInner x.2 (Λ x.2)) x :=
    (contDiff_reInner (n := 1) Λ).differentiable (by norm_num) x
  have h3 : DifferentiableAt ℝ (fun x : U × W ↦ confine 1 x.1) x :=
    ((contDiff_confine (n := 1) 1).comp contDiff_fst).differentiable (by norm_num) x
  rw [𝒟.action_eq]
  exact ((h1.hasFDerivAt.sub (h2.hasFDerivAt.const_mul r)).add
    (h3.hasFDerivAt.const_mul (1 - κ))).fderiv

/- **Compactness of the selected points**, for `r ∈ [r₀, ρ]` and `κ ∈ [κ₁, 1]`. -/
theorem isCompact_selected (h : 𝒟.IsAdmissibleRange A₀ Λ β₀ r₀ ρ R γ B C M L κ₁ H k) :
    IsCompact {p : (ℝ × ℝ) × (U × W) | p.1 ∈ Icc r₀ ρ ×ˢ Icc κ₁ 1 ∧
      𝒟.IsSelected A₀ Λ R H k p.1.1 p.1.2 p.2} := by
  have := FiniteDimensional.proper ℝ U
  have := FiniteDimensional.proper ℂ W
  set S := {p : (ℝ × ℝ) × (U × W) | p.1 ∈ Icc r₀ ρ ×ˢ Icc κ₁ 1 ∧
      𝒟.IsSelected A₀ Λ R H k p.1.1 p.1.2 p.2} with hS
  have hsub : S ⊆ (Icc r₀ ρ ×ˢ Icc κ₁ 1) ×ˢ closedBall 0 (max L (max B 0 + 2 / γ + 1)) := by
    rintro ⟨⟨r, κ⟩, x⟩ ⟨⟨hr, hκ⟩, hx⟩
    obtain ⟨h1, h2, -⟩ := (𝒟.isSelected_iff h hr hκ x).1 hx
    have h3 := 𝒟.bound_of_isCritical h hr hκ h1 h2
    refine ⟨⟨hr, hκ⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact max_le_max h3.1 h3.2
  refine ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)).of_isClosed_subset
    (IsSeqClosed.isClosed ?_) hsub
  rintro p ⟨⟨r, κ⟩, x⟩ hp hlim
  have hQ : (r, κ) ∈ Icc r₀ ρ ×ˢ Icc κ₁ 1 :=
    (isClosed_Icc.prod isClosed_Icc).mem_of_tendsto ((continuous_fst.tendsto _).comp hlim)
      (Eventually.of_forall fun n ↦ (hp n).1)
  obtain ⟨hr, hκ⟩ := hQ
  have hsel : ∀ n, _ := fun n ↦ (𝒟.isSelected_iff h (hp n).1.1 (hp n).1.2 (p n).2).1 (hp n).2
  have hreg := 𝒟.hasFDerivAt_action A₀ h.bounds.symm₀ h.pos_R (contDiff_confine 1)
  have hq2 : ContDiff ℝ 2 fun x : U × W ↦ reInner x.2 (Λ x.2) := contDiff_reInner Λ
  have hg2 : ContDiff ℝ 2 fun x : U × W ↦ confine 1 x.1 := (contDiff_confine 1).comp contDiff_fst
  -- the derivative vanishes in the limit
  have hder : fderiv ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ)) x = 0 := by
    have h1 : Continuous fun z : (ℝ × ℝ) × (U × W) ↦ fderiv ℝ (𝒟.action A₀ R (confine 1)) z.2 -
        z.1.1 • fderiv ℝ (fun x : U × W ↦ reInner x.2 (Λ x.2)) z.2 +
          (1 - z.1.2) • fderiv ℝ (fun x : U × W ↦ confine 1 x.1) z.2 :=
      ((hreg.1.continuous.comp continuous_snd).sub ((continuous_fst.comp continuous_fst).smul
        ((hq2.continuous_fderiv (by norm_num)).comp continuous_snd))).add
          ((continuous_const.sub (continuous_snd.comp continuous_fst)).smul
            ((hg2.continuous_fderiv (by norm_num)).comp continuous_snd))
    have h2 := (h1.tendsto _).comp hlim
    refine (congrFun (𝒟.fderiv_action_eq h.bounds h.pos_R r κ) x).trans
      (tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n ↦ ?_))
    exact ((congrFun (𝒟.fderiv_action_eq h.bounds h.pos_R (p n).1.1 (p n).1.2) (p n).2).symm.trans
      (hsel n).1).symm
  -- the value in the limit
  have hval : 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ) x = 𝒟.value A₀ Λ R H k r κ := by
    have hc : Continuous (𝒟.action A₀ R (confine 1)) := continuous_iff_continuousAt.2 fun x ↦
      (hreg.2 x.1 x.2).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1.continuousAt
    have h1 : Continuous fun z : (ℝ × ℝ) × (U × W) ↦ 𝒟.action A₀ R (confine 1) z.2 -
        z.1.1 * reInner z.2.2 (Λ z.2.2) + (1 - z.1.2) * confine 1 z.2.1 :=
      ((hc.comp continuous_snd).sub ((continuous_fst.comp continuous_fst).mul
        (hq2.continuous.comp continuous_snd))).add
          ((continuous_const.sub (continuous_snd.comp continuous_fst)).mul
            (hg2.continuous.comp continuous_snd))
    have h2 := (h1.tendsto ((r, κ), x)).comp hlim
    have hr' : Tendsto (fun n ↦ (p n).1.1) atTop (𝓝 r) :=
      ((continuous_fst.comp continuous_fst).tendsto _).comp hlim
    have hκ' : Tendsto (fun n ↦ (p n).1.2) atTop (𝓝 κ) :=
      ((continuous_snd.comp continuous_fst).tendsto _).comp hlim
    have h3 : Tendsto (fun n ↦ 𝒟.value A₀ Λ R H k (p n).1.1 (p n).1.2) atTop
        (𝓝 (𝒟.value A₀ Λ R H k r κ)) := by
      have h4 : Tendsto (fun n ↦ C * (max B 0 + 2 / γ + 1) ^ 2 * |(p n).1.1 - r| +
          (H + L) * |(p n).1.2 - κ|) atTop (𝓝 0) := by
        have h5 := ((hr'.sub_const r).abs.const_mul (C * (max B 0 + 2 / γ + 1) ^ 2)).add
          ((hκ'.sub_const κ).abs.const_mul (H + L))
        simpa using h5
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) h4)
      have h5 := 𝒟.abs_value_sub_le h.bounds h.pos_R h.pos_γ h.nonneg_C
        h.nonpos_β₀ h.mem_κ₁ h.le_L (hp n).1.2 (h.low _ (hp n).1.2) (hp n).1.1 hr
      have h6 := 𝒟.abs_value_sub_le_confine h hr (hp n).1.2 hκ
      rw [Real.dist_eq]
      exact (abs_sub_le _ _ _).trans (add_le_add h5 h6)
    refine (congrFun (𝒟.action_eq r κ) x).trans (tendsto_nhds_unique h2 (h3.congr fun n ↦ ?_))
    exact ((congrFun (𝒟.action_eq (p n).1.1 (p n).1.2) (p n).2).symm.trans (hsel n).2.1).symm
  refine ⟨⟨hr, hκ⟩, (𝒟.isSelected_iff h hr hκ x).2 ⟨hder, hval, fun N hN ↦ ?_⟩⟩
  -- the index in the limit
  have hκ0 : κ ∈ Ioc (0 : ℝ) 1 := ⟨h.mem_κ₁.1.trans_le hκ.1, hκ.2⟩
  obtain ⟨b₁, b₂, hb, h₁, h₂, -⟩ := 𝒟.eqs_of_fderiv_eq_zero h.bounds h.pos_R hκ0 hr (u := x.1)
    (φ := x.2) (𝒟.bound_of_isCritical h hr hκ hder hval).1 hder
  have hsm : ContDiffAt ℝ ∞ (𝒟.action A₀ R (confine 1)) x :=
    (𝒟.second_derivative_action A₀ (contDiff_confine 1) hb h₁ h₂).1
  have h3 := eventually_neg_of_affine (F := fun r κ ↦ 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ))
    (hsm.of_le (by norm_num)) hq2 hg2 (𝒟.fderiv_action_eq h.bounds h.pos_R) N hN
  obtain ⟨n, h4⟩ := (hlim.eventually h3).exists
  exact (hsel n).2.2 N h4

end ActionData

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
