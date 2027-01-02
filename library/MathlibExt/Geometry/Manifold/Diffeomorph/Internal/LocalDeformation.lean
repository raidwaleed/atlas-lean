/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathlibExt.Geometry.Manifold.Diffeomorph.Internal.InverseFamily
import MathlibExt.Geometry.Manifold.Diffeomorph.Internal.SlowTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Deforming a family of maps near a common fixed point

Let `E` be a finite-dimensional real inner product space, and let `q` be a smooth family of maps to
`E`, defined near the origin of `E`, that fix the origin and are the identity for large parameters.
If the segment from the identity to the derivative of each map at the origin consists of injective
linear maps, then the family agrees, on a common ball around the origin, with a smooth family of
diffeomorphisms of `E` that is smoothly isotopic to the identity, through diffeomorphisms that are
the identity outside the unit ball and for large parameters.
-/

noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Set Metric

namespace Diffeomorph.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth cut-off function `l` near the origin whose derivative, weighted by the norm of the
point, is small: `|D l(x) w| ‖x‖ ≤ η ‖w‖`. -/
private lemma exists_log_cutoff {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    ∃ l : E → ℝ, ContDiff ℝ ∞ l ∧ (∀ x, 0 ≤ l x ∧ l x ≤ 1) ∧
      (∃ δ > 0, ∀ x, ‖x‖ ≤ δ → l x = 1) ∧ (∀ x, r ≤ ‖x‖ → l x = 0) ∧
      ∀ x w, |fderiv ℝ l x w| * ‖x‖ ≤ η * ‖w‖ := by
  obtain ⟨ℓ, hℓ, χ, hχ, hχ01, hχ0, hχ1, hχ'⟩ := exists_slow_transition (half_pos hη)
  set κ : ℝ := r ^ 2 * Real.exp (-ℓ) / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  let u : E → ℝ := fun x ↦ Real.log (‖x‖ ^ 2 + κ) - (Real.log (r ^ 2) - ℓ)
  have hpos : ∀ x : E, 0 < ‖x‖ ^ 2 + κ := fun x ↦ by positivity
  have hu : ContDiff ℝ ∞ u :=
    (((contDiff_norm_sq ℝ).add contDiff_const).log fun x ↦ (hpos x).ne').sub contDiff_const
  refine ⟨fun x ↦ 1 - χ (u x), contDiff_const.sub (hχ.comp hu),
    fun x ↦ ⟨by linarith [(hχ01 (u x)).2], by linarith [(hχ01 (u x)).1]⟩,
    ⟨√κ, by positivity, fun x hx ↦ ?_⟩, fun x hx ↦ ?_, fun x w ↦ ?_⟩
  · have h1 : ‖x‖ ^ 2 + κ ≤ r ^ 2 * Real.exp (-ℓ) := by
      have := (Real.le_sqrt (norm_nonneg x) hκ0.le).mp hx
      rw [hκ] at this ⊢
      linarith
    have h2 := Real.log_le_log (hpos x) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h2
    simp [hχ0 (u x) (by simp only [u]; linarith)]
  · have h1 : r ^ 2 ≤ ‖x‖ ^ 2 + κ := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    simp [hχ1 (u x) (by simp only [u]; linarith)]
  · have h1 : HasFDerivAt u ((‖x‖ ^ 2 + κ)⁻¹ • (2 • innerSL ℝ x)) x :=
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const κ).log (hpos x).ne').sub_const _
    have h2 := ((hχ.differentiable (by simp) (u x)).hasDerivAt.comp_hasFDerivAt x h1).const_sub 1
    have h3 : HasFDerivAt (fun x ↦ 1 - χ (u x)) _ x := h2
    rw [h3.fderiv]
    simp only [_root_.neg_apply, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul, abs_neg,
      abs_mul, nsmul_eq_mul, Nat.cast_ofNat, abs_inv, abs_of_pos (hpos x), Nat.abs_ofNat]
    calc |deriv χ (u x)| * ((‖x‖ ^ 2 + κ)⁻¹ * (2 * |⟪x, w⟫_ℝ|)) * ‖x‖
        ≤ η / 2 * ((‖x‖ ^ 2 + κ)⁻¹ * (2 * (‖x‖ * ‖w‖))) * ‖x‖ := by
          gcongr
          · exact hχ' _
          · exact abs_real_inner_le_norm x w
      _ = η * ‖w‖ * (‖x‖ ^ 2 / (‖x‖ ^ 2 + κ)) := by ring
      _ ≤ η * ‖w‖ * 1 := by
          gcongr
          exact (div_le_one (hpos x)).mpr (by linarith)
      _ = η * ‖w‖ := mul_one _

variable [FiniteDimensional ℝ E]

/-- Let the derivative of `g` at `x` be within `m / 4` of a linear map `A` such that the maps on the
segment from the identity to `A` are bounded below by `m > 0`, and let `g` move `x` by at most
`L ‖x‖`, where `L > 0`. If the weights `σ` and `l(x)` lie in `[0, 1]` and the derivative of `l` at
`x` satisfies `|D l(x) w| ‖x‖ ≤ m / (4 L) ‖w‖` for all `w`, then the interpolation
`y ↦ y + σ l(y) (g(y) - y)` between the identity and `g` has an invertible derivative at `x`. -/
private lemma isInvertible_interpolation {g : E → E} {x : E} {A B : E →L[ℝ] E}
    (hg : HasFDerivAt g B x) {m L : ℝ} (hm : 0 < m) (hBA : ‖B - A‖ ≤ m / 4) (hL : 0 < L)
    (hgL : ‖g x - x‖ ≤ L * ‖x‖) {l : E → ℝ} {l' : E →L[ℝ] ℝ} (hl : HasFDerivAt l l' x)
    (hl01 : 0 ≤ l x ∧ l x ≤ 1) (hl' : ∀ w, |l' w| * ‖x‖ ≤ m / (4 * L) * ‖w‖) {σ : ℝ}
    (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, m * ‖w‖ ≤ ‖(1 - s) • w + s • A w‖) :
    (fderiv ℝ (fun y ↦ y + (σ * l y) • (g y - y)) x).IsInvertible := by
  have hd : HasFDerivAt (fun y ↦ y + (σ * l y) • (g y - y))
      (ContinuousLinearMap.id ℝ E + ((σ * l x) • (B - ContinuousLinearMap.id ℝ E) +
        (σ • l').smulRight (g x - x))) x :=
    (hasFDerivAt_id x).add ((hl.const_mul σ).smul (hg.sub (hasFDerivAt_id x)))
  rw [hd.fderiv]
  refine isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr fun w hw ↦ ?_)
  set s : ℝ := σ * l x with hs
  have hs0 : 0 ≤ s := mul_nonneg hσ.1 hl01.1
  have hs1 : s ≤ 1 := (mul_le_of_le_one_left hl01.1 hσ.2).trans hl01.2
  have h1 : (1 - s) • w + s • A w = -(s • (B - A) w + (σ * l' w) • (g x - x)) := by
    simp only [_root_.add_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
      _root_.sub_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul] at hw ⊢
    rw [eq_neg_iff_add_eq_zero, ← hw]
    module
  have h2 : ‖s • (B - A) w‖ ≤ m / 4 * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs0]
    calc s * ‖(B - A) w‖ ≤ 1 * (m / 4 * ‖w‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ = _ := one_mul _
  have h3 : ‖(σ * l' w) • (g x - x)‖ ≤ m / 4 * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hσ.1]
    calc σ * |l' w| * ‖g x - x‖ ≤ 1 * |l' w| * (L * ‖x‖) := by
          gcongr
          exact hσ.2
      _ = L * (|l' w| * ‖x‖) := by ring
      _ ≤ L * (m / (4 * L) * ‖w‖) := mul_le_mul_of_nonneg_left (hl' w) hL.le
      _ = m / 4 * ‖w‖ := by field_simp
  have h4 := hA s ⟨hs0, hs1⟩ w
  rw [h1, norm_neg] at h4
  have h5 := norm_add_le (s • (B - A) w) ((σ * l' w) • (g x - x))
  have h6 : m * ‖w‖ ≤ 0 := by linarith
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h6 hm)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Let `q` be a smooth family of maps, defined near the origin, that fix the origin and are the
identity for large parameters. If the segments from the identity to their derivatives at the origin
consist of injective maps, then `q` agrees near the origin with the end of an isotopy from the
identity whose maps are the identity outside the unit ball and for large parameters. -/
theorem exists_deformation_near_zero {q : P × E → E} {U : Set (P × E)} (hU : IsOpen U)
    (h0U : ∀ p, (p, (0 : E)) ∈ U) (hq : ContDiffOn ℝ ∞ q U) (hq0 : ∀ p, q (p, 0) = 0)
    (hinj : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w,
      (1 - s) • w + s • fderiv ℝ (fun y ↦ q (p, y)) 0 w = 0 → w = 0)
    {R : ℝ} (hRU : ∀ p x, R ≤ ‖p‖ → (p, x) ∈ U) (hqR : ∀ p x, R ≤ ‖p‖ → q (p, x) = x) :
    ∃ H H' : (ℝ × P) × E → E, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H' ∧
      (∀ r x, H (r, H' (r, x)) = x) ∧ (∀ r x, H' (r, H (r, x)) = x) ∧
      (∀ r x, 1 ≤ ‖x‖ → H (r, x) = x) ∧ (∀ t p x, R ≤ ‖p‖ → H ((t, p), x) = x) ∧
      (∀ p x, H ((0, p), x) = x) ∧
      ∃ δ > 0, ∀ p x, ‖x‖ ≤ δ → (p, x) ∈ U ∧ H ((1, p), x) = q (p, x) := by
  classical
  let D : P × E → E →L[ℝ] E := fun z ↦ (fderiv ℝ q z).comp (ContinuousLinearMap.inr ℝ P E)
  have hD : ∀ p x, (p, x) ∈ U → HasFDerivAt (fun y ↦ q (p, y)) (D (p, x)) x := fun p x hx ↦
    ((hq.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right p x)
  have hDc : ContinuousOn D U :=
    (hq.continuousOn_fderiv_of_isOpen hU (by simp)).clm_comp continuousOn_const
  have hD0 : Continuous fun p : P ↦ D (p, 0) := by
    rw [← continuousOn_univ]
    exact hDc.comp (by fun_prop) fun p _ ↦ h0U p
  have hK : IsCompact (closedBall (0 : P) R) := isCompact_closedBall _ _
  -- a common lower bound for the linear maps on the segments
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ closedBall (0 : P) R, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w,
      m * ‖w‖ ≤ ‖(1 - s) • w + s • D (p, 0) w‖ := by
    obtain ⟨m, hm, hmin⟩ := ((hK.prod isCompact_Icc).prod (isCompact_sphere (0 : E) 1)
      ).exists_forall_le' (a := 0)
      (f := fun z : (P × ℝ) × E ↦ ‖(1 - z.1.2) • z.2 + z.1.2 • D (z.1.1, 0) z.2‖)
      (by
        have h1 : Continuous fun z : (P × ℝ) × E ↦ z.1.2 := by fun_prop
        have h2 : Continuous fun z : (P × ℝ) × E ↦ D (z.1.1, 0) z.2 :=
          (hD0.comp (continuous_fst.comp continuous_fst)).clm_apply continuous_snd
        exact ((((continuous_const.sub h1).smul continuous_snd).add
          (h1.smul h2)).norm).continuousOn)
      (by
        rintro ⟨⟨p, s⟩, w⟩ ⟨⟨-, hs⟩, hw⟩
        refine norm_pos_iff.mpr fun h0 ↦ ?_
        have h1 := hinj p s hs w (by rwa [(hD p 0 (h0U p)).fderiv])
        simp [h1] at hw)
    refine ⟨m, hm, fun p hp s hs w ↦ ?_⟩
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have h1 := hmin ((p, s), ‖w‖⁻¹ • w) ⟨⟨hp, hs⟩, by simp [norm_smul, hw'.ne']⟩
      simp only [map_smul, smul_comm _ ‖w‖⁻¹, ← smul_add] at h1
      rwa [norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hw'] at h1
  -- a common radius
  obtain ⟨r, hr, hr1, hrU, hrD⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      (∀ p x, ‖p‖ ≤ R → ‖x‖ ≤ r → (p, x) ∈ U) ∧
      ∀ p x, ‖p‖ ≤ R → ‖x‖ ≤ r → ‖D (p, x) - D (p, 0)‖ ≤ m / 4 := by
    have hW : IsOpen (U ∩ (fun z ↦ D z - D (z.1, 0)) ⁻¹' ball 0 (m / 4)) :=
      (hDc.sub (hD0.comp continuous_fst).continuousOn).isOpen_inter_preimage hU isOpen_ball
    obtain ⟨u, v, -, hv, hKu, h0v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hW
      (t := {(0 : E)}) (by
        rintro ⟨p, x⟩ ⟨-, rfl⟩
        exact ⟨h0U p, by simp [hm]⟩)
    obtain ⟨δ, hδ, hδv⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (h0v rfl))
    have hz : ∀ p x, ‖p‖ ≤ R → ‖x‖ ≤ min 1 δ → (p, x) ∈ _ := fun p x hp hx ↦
      huv ⟨hKu (by simpa using hp), hδv (by simpa using hx.trans (min_le_right _ _))⟩
    exact ⟨min 1 δ, by positivity, min_le_left _ _, fun p x hp hx ↦ (hz p x hp hx).1,
      fun p x hp hx ↦ (mem_ball_zero_iff.mp (hz p x hp hx).2).le⟩
  -- a common bound for the displacement
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD0.continuousOn
  set L : ℝ := |C| + m / 4 + 1 with hL
  have hL0 : 0 < L := by positivity
  have hqL : ∀ p x, ‖p‖ ≤ R → ‖x‖ ≤ r → ‖q (p, x) - x‖ ≤ L * ‖x‖ := by
    intro p x hp hx
    have hb : ∀ y ∈ closedBall (0 : E) r, ‖D (p, y)‖ ≤ |C| + m / 4 := by
      intro y hy
      have h1 := norm_add_le (D (p, 0)) (D (p, y) - D (p, 0))
      rw [add_sub_cancel] at h1
      linarith [hC p (by simpa using hp), hrD p y hp (by simpa using hy), le_abs_self C]
    have h2 := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hD p y (hrU p y hp (by simpa using hy))).hasFDerivWithinAt) hb
      (mem_closedBall_self hr.le) (show x ∈ closedBall (0 : E) r by simpa using hx)
    rw [hq0, sub_zero, sub_zero] at h2
    calc ‖q (p, x) - x‖ ≤ ‖q (p, x)‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ (|C| + m / 4) * ‖x‖ + ‖x‖ := by gcongr
      _ = L * ‖x‖ := by rw [hL]; ring
  -- the interpolation between the identity and `q`
  obtain ⟨l, hl, hl01, ⟨δ, hδ, hl1⟩, hl0, hlD⟩ :=
    exists_log_cutoff (E := E) (η := m / (4 * L)) (by positivity) hr
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hσ01 : ∀ t, 0 ≤ σ t ∧ σ t ≤ 1 := fun t ↦
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let H : (ℝ × P) × E → E := fun z ↦
    if (z.1.2, z.2) ∈ U then z.2 + (σ z.1.1 * l z.2) • (q (z.1.2, z.2) - z.2) else z.2
  have hHin : ∀ t p x, (p, x) ∈ U → H ((t, p), x) = x + (σ t * l x) • (q (p, x) - x) :=
    fun t p x hx ↦ ite_eq_left hx
  have hHid : ∀ t p x, r ≤ ‖x‖ ∨ R ≤ ‖p‖ → H ((t, p), x) = x := by
    intro t p x hx
    by_cases hxU : (p, x) ∈ U
    · rw [hHin t p x hxU]
      rcases hx with hx | hx
      · simp [hl0 x hx]
      · simp [hqR p x hx]
    · exact ite_eq_right hxU
  have hHs : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨⟨t, p⟩, x⟩
    by_cases h : r < ‖x‖ ∨ R < ‖p‖
    · have hopen : IsOpen {z : (ℝ × P) × E | r < ‖z.2‖ ∨ R < ‖z.1.2‖} :=
        (isOpen_lt continuous_const continuous_snd.norm).union
          (isOpen_lt continuous_const continuous_fst.snd.norm)
      refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds h] with z hz
      exact hHid z.1.1 z.1.2 z.2 (hz.imp le_of_lt le_of_lt)
    · rw [not_or, not_lt, not_lt] at h
      have hpr : ContDiff ℝ ∞ fun z : (ℝ × P) × E ↦ (z.1.2, z.2) := by fun_prop
      have hx := hrU p x h.2 h.1
      have h1 : ContDiffAt ℝ ∞ (fun z : (ℝ × P) × E ↦ q (z.1.2, z.2)) ((t, p), x) :=
        (hq.contDiffAt (hU.mem_nhds hx)).comp ((t, p), x) hpr.contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun z : (ℝ × P) × E ↦ σ z.1.1 * l z.2) ((t, p), x) :=
        ((hσ.comp (by fun_prop)).mul (hl.comp contDiff_snd)).contDiffAt
      refine (contDiffAt_snd.add (h2.smul (h1.sub contDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [(hU.preimage hpr.continuous).mem_nhds hx] with z hz
      exact hHin z.1.1 z.1.2 z.2 hz
  have hHD : ∀ s x, (fderiv ℝ (fun y ↦ H (s, y)) x).IsInvertible := by
    rintro ⟨t, p⟩ x
    by_cases h : r < ‖x‖ ∨ R < ‖p‖
    · have heq : (fun y ↦ H ((t, p), y)) =ᶠ[𝓝 x] id := by
        have hopen : IsOpen {y : E | r < ‖y‖ ∨ R < ‖p‖} :=
          (isOpen_lt continuous_const continuous_norm).union isOpen_const
        filter_upwards [hopen.mem_nhds h] with y hy
        exact hHid t p y (hy.imp le_of_lt le_of_lt)
      rw [heq.fderiv_eq, fderiv_id]
      exact ⟨.refl ℝ E, rfl⟩
    · rw [not_or, not_lt, not_lt] at h
      have hx := hrU p x h.2 h.1
      have heq : (fun y ↦ H ((t, p), y)) =ᶠ[𝓝 x] fun y ↦ y + (σ t * l y) • (q (p, y) - y) := by
        have h1 : IsOpen ((fun y ↦ (p, y)) ⁻¹' U) := hU.preimage (by fun_prop)
        filter_upwards [h1.mem_nhds hx] with y hy using hHin t p y hy
      rw [heq.fderiv_eq]
      exact isInvertible_interpolation (hD p x hx) hm (hrD p x h.2 h.1) hL0 (hqL p x h.2 h.1)
        (hl.differentiable (by simp) x).hasFDerivAt (hl01 x) (hlD x) (hσ01 t)
        (hmin p (by simpa using h.2))
  obtain ⟨H', hH', hHH', hH'H⟩ := exists_contDiff_inverse_family hHs
    (isCompact_closedBall (0 : E) 1) (fun s x hx ↦ hHid s.1 s.2 x
      (Or.inl (hr1.trans (by simpa using (not_le.mp (by simpa using hx)).le)))) hHD
  refine ⟨H, H', hHs, hH', hHH', hH'H, fun s x hx ↦ hHid s.1 s.2 x (Or.inl (hr1.trans hx)),
    fun t p x hp ↦ hHid t p x (Or.inr hp), fun p x ↦ ?_, min r δ, by positivity,
    fun p x hx ↦ ?_⟩
  · by_cases hx : (p, x) ∈ U
    · simp [hHin 0 p x hx, σ]
    · exact ite_eq_right hx
  · have hxU : (p, x) ∈ U := by
      rcases le_total ‖p‖ R with hp | hp
      · exact hrU p x hp (hx.trans (min_le_left _ _))
      · exact hRU p x hp
    refine ⟨hxU, ?_⟩
    rw [hHin 1 p x hxU, hl1 x (hx.trans (min_le_right _ _)),
      show σ 1 = 1 from Real.smoothTransition.one, mul_one, one_smul, add_sub_cancel]

end Diffeomorph.Internal
