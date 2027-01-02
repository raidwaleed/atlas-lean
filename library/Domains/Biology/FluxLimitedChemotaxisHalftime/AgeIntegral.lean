/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.GaussianConvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integrating the drift inequality over space and age

On a compact parameter set the planar Laplacian and a fixed directional
derivative commute with integration of a jointly twice continuously
differentiable function. Integrate the kernel inequality first against the
stationary density, then over a compact interval of positive ages.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

section Parameter

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {K : Set Y} {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]

private lemma planar_formula (f : E → ℝ) (x V : E) :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    Δ f x + inner ℝ (gradient f x) V =
      fderiv ℝ (fderiv ℝ f) x (e 0) (e 0) + fderiv ℝ (fderiv ℝ f) x (e 1) (e 1) +
      fderiv ℝ f x V := by
  intro e
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e, inner_gradient_left]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

omit [NormedSpace ℝ Y] in
private lemma compact_integral_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (hK : IsCompact K) {g : Y → E →L[ℝ] Z} (hg : ContinuousOn g K) (v : E) :
    (∫ y in K, g y ∂μ) v = ∫ y in K, g y v ∂μ :=
  ContinuousLinearMap.integral_apply (hg.integrableOn_compact hK) v

private lemma integrate_drift (hK : IsCompact K) {F : E → Y → ℝ}
    (hF : ContDiffOn ℝ 2 (Function.uncurry F) (univ ×ˢ K)) (x V : E) :
    let G := fun y ↦ Δ (fun t ↦ F t y) x + inner ℝ (gradient (fun t ↦ F t y) x) V
    let U := fun t ↦ ∫ y in K, F t y ∂μ
    ContinuousOn G K ∧ (∫ y in K, G y ∂μ) = Δ U x + inner ℝ (gradient U x) V := by
  intro G U
  let A t y := fderiv ℝ (fun s ↦ F s y) t
  let B t y := fderiv ℝ (fun s ↦ A s y) t
  have hA : ContDiffOn ℝ 1 (Function.uncurry A) (univ ×ˢ K) :=
    ContDiffOn.fderiv_left isOpen_univ (f := F) (n := 1) (hF.of_le (by norm_num))
  have hB : ContDiffOn ℝ 0 (Function.uncurry B) (univ ×ˢ K) :=
    ContDiffOn.fderiv_left isOpen_univ (f := A) (n := 0) (by simpa using hA)
  have ca : ContinuousOn (A x) K :=
    hA.continuousOn.comp (f := fun y ↦ (x, y)) (by fun_prop) (fun _ hy ↦ ⟨trivial, hy⟩)
  have cb : ContinuousOn (B x) K :=
    hB.continuousOn.comp (f := fun y ↦ (x, y)) (by fun_prop) (fun _ hy ↦ ⟨trivial, hy⟩)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let H (i : Fin 2) (y : Y) := B x y (e i) (e i)
  let J (y : Y) := A x y V
  have h1 (i) : ContinuousOn (H i) K :=
    (cb.clm_apply continuousOn_const).clm_apply continuousOn_const
  have h2 : ContinuousOn J K := ca.clm_apply continuousOn_const
  have hG : G = fun y ↦ H 0 y + H 1 y + J y := funext fun y ↦ planar_formula _ _ _
  rw [hG]
  refine ⟨((h1 0).add (h1 1)).add h2, ?_⟩
  have hμ := hK.measure_lt_top (μ := μ)
  have hu : fderiv ℝ U = fun t ↦ ∫ y in K, A t y ∂μ :=
    funext fun t ↦ (hasFDerivAt_integral_of_contDiffOn (f := F) univ_mem hK hμ.ne
      Subset.rfl (hF.of_le (by norm_num))).fderiv
  have hd : fderiv ℝ (fderiv ℝ U) x = ∫ y in K, B x y ∂μ := by
    rw [hu]
    exact (hasFDerivAt_integral_of_contDiffOn (f := A) univ_mem hK hμ.ne Subset.rfl hA).fderiv
  have hi (i) := (h1 i).integrableOn_compact (μ := μ) hK
  have hj (i) : (∫ y in K, H i y ∂μ) = (∫ y in K, B x y ∂μ) (e i) (e i) := by
    erw [compact_integral_apply hK cb, compact_integral_apply hK (cb.clm_apply continuousOn_const)]
  erw [integral_add ((hi 0).add (hi 1)) (h2.integrableOn_compact hK),
    integral_add (hi 0) (hi 1), hj 0, hj 1, planar_formula U, hd, hu,
    ContinuousLinearMap.integral_apply (ca.integrableOn_compact hK)]

end Parameter

variable {a b v θ : ℝ} {f : E → ℝ}

/-- The mixed density is jointly twice continuously differentiable at positive ages
for positive speed and a twice continuously differentiable source on the plane.
This uses `ContDiffOn.parametric_integral` on the closed unit disk. -/
public lemma mixed_smooth (hv : 0 < v) (hf : ContDiff ℝ 2 f) :
    ContDiffOn ℝ 2 (Function.uncurry (mixed v f)) (Ioi 0 ×ˢ univ) := by
  let F (z : ℝ × E) (y : E) := f y * mixingKernel v z.1 (z.2 - y)
  have hK := isCompact_closedBall (0 : E) 1
  apply ContDiffOn.parametric_integral (f := F) (n := 2) (isOpen_Ioi.prod isOpen_univ)
    hK Subset.rfl _ hK.measure_lt_top.ne
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  exact (hf.contDiffAt.comp z contDiffAt_snd).mul
    ((mixingKernel_smooth hv (z.1.1, z.1.2 - z.2) hz.1.1).comp z
      (f := fun p : (ℝ × E) × E ↦ (p.1.1, p.1.2 - p.2)) (by fun_prop))

private lemma translated_drift {g : E → ℝ} (hg : ContDiff ℝ 2 g) (x y V : E) (c : ℝ) :
    Δ (fun z ↦ c * g (z - y)) x +
      inner ℝ (gradient (fun z ↦ c * g (z - y)) x) V =
    c * (Δ g (x - y) + inner ℝ (gradient g (x - y)) V) := by
  have ht : ContDiff ℝ 2 (fun z ↦ g (z - y)) := hg.comp (contDiff_id.sub contDiff_const)
  have hl : Δ (fun z ↦ c * g (z - y)) x = c * Δ (fun z ↦ g (z - y)) x :=
    InnerProductSpace.laplacian_smul c ht.contDiffAt
  rw [hl, gradient_const_mul c (ht.differentiable (by norm_num) x), real_inner_smul_left,
    ← mul_add, planar_formula, planar_formula]
  simp only [show fderiv ℝ (fun z ↦ g (z - y)) = fun z ↦ fderiv ℝ g (z - y) from
    funext fun _ ↦ fderiv_comp_sub y, fderiv_comp_sub]

private lemma kernel_slice (hv : 0 < v) (ha : 0 < a) :
    ContDiff ℝ 2 (mixingKernel v a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (mixingKernel_smooth hv (a, x) ha).comp x (f := fun z ↦ (a, z)) (by fun_prop)

private lemma mixed_age (hv : 0 < v) (hf : ContDiff ℝ 2 f) (x : E) :
    ContDiffOn ℝ 2 (fun s ↦ mixed v f s x) (Ioi 0) :=
  (mixed_smooth hv hf).comp (f := fun s ↦ (s, x)) (by fun_prop) (fun _ h ↦ ⟨h, trivial⟩)

/-- For positive speed and positive ages up to twice the half age, a nonnegative
twice continuously differentiable source gives a convolution whose age derivative
is at most its Laplacian plus drift of norm at most `v`. -/
public lemma mixed_drift (hv : 0 < v) (ha : 0 < a) (ht : a ≤ 2 * halfAge v)
    (hf : ContDiff ℝ 2 f) (hp : ∀ y, 0 ≤ f y) (x V : E) (hV : ‖V‖ ≤ v) :
    deriv (fun s ↦ mixed v f s x) a ≤
      Δ (mixed v f a) x + inner ℝ (gradient (mixed v f a) x) V := by
  let K := Metric.closedBall (0 : E) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  let F z y := f y * mixingKernel v a (z - y)
  let G s y := f y * mixingKernel v s (x - y)
  have hF : ContDiffOn ℝ 2 (Function.uncurry F) (univ ×ˢ K) :=
    ((hf.comp contDiff_snd).mul ((kernel_slice hv ha).comp
      (contDiff_fst.sub contDiff_snd))).contDiffOn
  have hG : ContDiffOn ℝ 1 (Function.uncurry G) (Ioi 0 ×ˢ K) := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.of_le _ (show (1 : ℕ∞ω) ≤ 2 by norm_num)
    exact (hf.contDiffAt.comp z contDiffAt_snd).mul
      ((mixingKernel_smooth hv (z.1, x - z.2) hz.1).comp z
        (f := fun p : ℝ × E ↦ (p.1, x - p.2)) (by fun_prop))
  have h1 := hasFDerivAt_integral_of_contDiffOn (f := G) (Ioi_mem_nhds ha) hK
    (hK.measure_lt_top (μ := volume)).ne Subset.rfl hG
  have h2 : ContinuousOn (fun y ↦ fderiv ℝ (fun t ↦ G t y) a) K :=
    (ContDiffOn.fderiv_left isOpen_Ioi (f := G) (n := 0) (by simpa using hG)).continuousOn.comp
      (f := fun y ↦ (a, y)) (by fun_prop) (fun _ hy ↦ ⟨ha, hy⟩)
  obtain ⟨h3, h4⟩ := integrate_drift (μ := volume) hK hF x V
  change deriv (fun t ↦ ∫ y in K, G t y) a ≤ _
  rw [h1.hasDerivAt.deriv, ContinuousLinearMap.integral_apply (h2.integrableOn_compact hK)]
  apply le_trans _ h4.le
  apply setIntegral_mono_on ((h2.clm_apply continuousOn_const).integrableOn_compact hK)
    (h3.integrableOn_compact hK) hK.measurableSet
  intro y _
  have hd : DifferentiableAt ℝ (fun t ↦ mixingKernel v t (x - y)) a :=
    ((mixingKernel_smooth hv (a, x - y) ha).comp a
      (f := fun t ↦ (t, x - y)) (by fun_prop)).differentiableAt (by norm_num)
  change deriv (fun t ↦ f y * mixingKernel v t (x - y)) a ≤ _
  rw [(hd.hasDerivAt.const_mul (f y)).deriv]
  unfold F
  rw [translated_drift (kernel_slice hv ha)]
  exact mul_le_mul_of_nonneg_left (mixingKernel_drift hv ha ht _ _ hV) (hp y)

/-- Integral of the mixed density over the closed age interval from `a` to `b`. -/
@[expose] public noncomputable def ageIntegral (v : ℝ) (f : E → ℝ) (a b : ℝ) (x : E) : ℝ :=
  ∫ s in Icc a b, mixed v f s x

private lemma age_joint (hv : 0 < v) (hf : ContDiff ℝ 2 f) (ha : 0 < a) (b : ℝ) :
    ContDiffOn ℝ 2 (Function.uncurry fun x s ↦ mixed v f s x) (univ ×ˢ Icc a b) :=
  (mixed_smooth hv hf).comp (f := fun p : E × ℝ ↦ (p.2, p.1)) (by fun_prop)
    (fun _ h ↦ ⟨ha.trans_le h.2.1, trivial⟩)

/-- At positive speed and positive lower age the age integral with twice continuously
differentiable source has two continuous spatial derivatives for every upper age,
by `ContDiffOn.parametric_integral`. -/
public lemma ageIntegral_smooth (hv : 0 < v) (hf : ContDiff ℝ 2 f) (ha : 0 < a) (b : ℝ) :
    ContDiff ℝ 2 (ageIntegral v f a b) := by
  have hk : IsCompact (Icc a b) := isCompact_Icc
  exact contDiffOn_univ.mp (ContDiffOn.parametric_integral (n := 2)
    (f := fun x s ↦ mixed v f s x) isOpen_univ hk Subset.rfl
    (age_joint hv hf ha b) hk.measure_lt_top.ne)

/-- With a nonnegative twice continuously differentiable source and positive
speed, the Laplacian plus drift of the age integral dominates the difference
of endpoint convolutions for ordered positive ages through twice the half age
and drift of norm at most the speed. -/
public theorem ageIntegral_drift (hv : 0 < v) (hf : ContDiff ℝ 2 f) (hp : ∀ x, 0 ≤ f x)
    (ha : 0 < a) (hab : a ≤ b) (ht : b ≤ 2 * halfAge v) (x V : E) (hV : ‖V‖ ≤ v) :
    mixed v f b x - mixed v f a x ≤
      Δ (ageIntegral v f a b) x + inner ℝ (gradient (ageIntegral v f a b) x) V := by
  have hk : IsCompact (Icc a b) := isCompact_Icc
  obtain ⟨hc, he⟩ := integrate_drift (μ := volume) hk (age_joint hv hf ha b) x V
  have h := (mixed_age hv hf x).of_le (m := 1) (by norm_num)
  have hd : ContinuousOn (deriv (fun t ↦ mixed v f t x)) (Icc a b) := by
    apply (h.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono
    exact fun _ hs ↦ ha.trans_le hs.1
  have hi := intervalIntegral.integral_deriv_eq_sub
    (f := fun s ↦ mixed v f s x) (a := a) (b := b)
    (fun t ht ↦ (h.contDiffAt (Ioi_mem_nhds
      (ha.trans_le (show t ∈ Icc a b by rwa [← uIcc_of_le hab]).1))).differentiableAt one_ne_zero)
    (hd.intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hi
  apply le_trans hi.ge
  apply le_trans _ he.le
  exact setIntegral_mono_on hd.integrableOn_Icc hc.integrableOn_Icc measurableSet_Icc
    (fun t h ↦ mixed_drift hv (ha.trans_le h.1) (h.2.trans ht) hf hp x V hV)

/-- At fixed positive speed and age the mixed density from a twice continuously
differentiable source is continuous on the plane. -/
public lemma mixed_continuous (hv : 0 < v) (hf : ContDiff ℝ 2 f) (ha : 0 < a) :
    Continuous (mixed v f a) :=
  continuousOn_univ.mp ((mixed_smooth hv hf).continuousOn.comp
    (f := fun x ↦ (a, x)) (by fun_prop) fun _ _ ↦ ⟨ha, trivial⟩)

/-- For positive speed and a twice continuously differentiable source, the age
integral is continuous in its upper endpoint on any closed interval starting
at the fixed positive lower age. -/
public lemma ageIntegral_continuous (hv : 0 < v) (hf : ContDiff ℝ 2 f) (ha : 0 < a)
    (hab : a ≤ b) (x : E) :
    ContinuousOn (fun t ↦ ageIntegral v f a t x) (Icc a b) := by
  have hi := ((mixed_age hv hf x).continuousOn.mono
    (show Icc a b ⊆ Ioi 0 from fun _ ht ↦ ha.trans_le ht.1)).integrableOn_Icc (μ := volume)
  rw [← uIcc_of_le hab] at hi
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hab] at hc
  apply hc.congr
  intro t ht
  simp only [ageIntegral, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]

/-- For positive speed and a twice continuously differentiable source, the upper
age derivative is the convolution at that age when it exceeds the positive lower age. -/
public lemma ageIntegral_deriv (hv : 0 < v) (hf : ContDiff ℝ 2 f) (ha : 0 < a) (hab : a < b)
    (x : E) : HasDerivAt (fun t ↦ ageIntegral v f a t x) (mixed v f b x) b := by
  have hc := (mixed_age hv hf x).continuousOn
  have hb := ha.trans hab
  have hi := (hc.mono (show Icc a b ⊆ Ioi 0 from fun _ ht ↦ ha.trans_le ht.1))
    |>.intervalIntegrable_of_Icc (μ := volume) hab.le
  apply (intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi b hb)
    (hc.continuousAt (Ioi_mem_nhds hb))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hab] with t ht
  rw [ageIntegral, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.le]

/-- For positive speed, positive ordered ages and a continuous source supported
in the closed unit disk with values in `[0,2θ]`, the age integral lies between zero and
`2θ` times the interval length. -/
public lemma ageIntegral_bounds (hv : 0 < v) (hf : Continuous f)
    (hb : ∀ y, f y ∈ Icc (0 : ℝ) (2 * θ))
    (hs : ∀ y ∉ Metric.closedBall (0 : E) 1, f y = 0) (ha : 0 < a) (hab : a ≤ b) (x : E) :
    ageIntegral v f a b x ∈ Icc (0 : ℝ) (2 * θ * (b - a)) := by
  have h (s) (ht : s ∈ Icc a b) := mixed_bounds hv (ha.trans_le ht.1) hf hb hs x
  refine ⟨setIntegral_nonneg measurableSet_Icc (fun t ht ↦ (h t ht).1), ?_⟩
  apply (le_abs_self _).trans
  have hi := norm_setIntegral_le_of_norm_le_const
    (f := fun t ↦ mixed v f t x) (C := 2 * θ)
    (isCompact_Icc.measure_lt_top (μ := volume) (K := Icc a b))
    (fun s ht ↦ (Real.norm_of_nonneg (h s ht).1).le.trans (h s ht).2)
  rwa [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab)] at hi

/-- For positive speed and positive lower age the age integral is zero on and
outside the fixed support radius of the mixed density. -/
public lemma ageIntegral_zero (hv : 0 < v) (ha : 0 < a) (b : ℝ) (f : E → ℝ)
    {x : E} (hx : mixingRadius v ≤ ‖x‖) : ageIntegral v f a b x = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ ht ↦ mixed_zero hv (ha.trans_le ht.1) f hx

/-- For positive speed and a twice continuously differentiable source, the gradient
norm of the age integral is bounded uniformly for spatial points in a given compact
set and upper age in a compact interval starting at the fixed positive lower age. -/
public lemma ageIntegral_gradient_bound (hv : 0 < v) (hf : ContDiff ℝ 2 f)
    (ha : 0 < a) (b : ℝ) {D : Set E} (hD : IsCompact D) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ D, ‖gradient (ageIntegral v f a t) x‖ ≤ C := by
  have hd := ContDiffOn.fderiv_right isOpen_univ (n := 0)
    (f := mixed v f) ((mixed_smooth hv hf).of_le (by norm_num))
  obtain ⟨M, hm⟩ := (isCompact_Icc.prod hD).exists_bound_of_continuousOn
    (hd.continuousOn.mono (show Icc a b ×ˢ D ⊆ Ioi 0 ×ˢ univ from
      fun _ h ↦ ⟨ha.trans_le h.1.1, trivial⟩))
  refine ⟨max M 0 * volume.real (Icc a b), ?_⟩
  intro t ht x hx
  have hk : IsCompact (Icc a t) := isCompact_Icc
  have he := hasFDerivAt_integral_of_contDiffOn (x₀ := x) (f := fun x s ↦ mixed v f s x)
    univ_mem hk (hk.measure_lt_top (μ := volume)).ne Subset.rfl
    ((age_joint hv hf ha t).of_le (by norm_num))
  have hsub := Icc_subset_Icc (le_refl a) ht.2
  rw [gradient, LinearIsometryEquiv.norm_map]
  unfold ageIntegral
  rw [he.fderiv]
  apply (norm_setIntegral_le_of_norm_le_const hk.measure_lt_top
    (fun s hs ↦ (hm (s, x) ⟨hsub hs, hx⟩).trans (le_max_left M 0))).trans
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono hsub isCompact_Icc.measure_lt_top.ne) (le_max_right _ _)

end FluxLimitedChemotaxis
