/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.DiskWeight
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local energy estimate for the gradient field

On the plane, the integral of the squared derivative of a compactly supported
twice continuously differentiable field equals the sum of the integrals of its
squared divergence and squared scalar curl. Apply this to a cutoff times the
gradient. The curl of the gradient vanishes, leaving terms controlled by
the gradient, Laplacian and cutoff. In the chemotaxis application two derivatives
of the gradient come from convolving with the compactly supported density.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

private noncomputable def axis (i : Fin 2) : E := EuclideanSpace.single i 1

private noncomputable def coord (g : E → E) (i : Fin 2) (x : E) : ℝ := g x i

private lemma coord_smooth {g : E → E} (hg : ContDiff ℝ 2 g) (i : Fin 2) :
    ContDiff ℝ 2 (coord g i) :=
  (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i).contDiff.comp hg

private lemma coord_deriv {g : E → E} (hg : ContDiff ℝ 2 g) (i j : Fin 2) (x : E) :
    fderiv ℝ (coord g i) x (axis j) = (fderiv ℝ g x (axis j)) i :=
  DFunLike.congr_fun (((EuclideanSpace.proj i).hasFDerivAt.comp x
    (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv) _

private lemma partial_twice {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v w x : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

private lemma swap_partial {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v w x : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w = fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v := by
  rw [partial_twice hf, partial_twice hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) w v

private noncomputable def rotGrad (f : E → ℝ) (x : E) : E :=
  fderiv ℝ f x (axis 1) • axis 0 - fderiv ℝ f x (axis 0) • axis 1

private lemma rotGrad_properties {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (rotGrad f) ∧ ∀ x, divergence ℝ (rotGrad f) x = 0 := by
  have h (i) : ContDiff ℝ 1 (fun x ↦ fderiv ℝ f x (axis i)) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  refine ⟨((h 1).smul contDiff_const).sub ((h 0).smul contDiff_const), ?_⟩
  intro x
  have h0 := (h 0).differentiable one_ne_zero x
  have h1 := (h 1).differentiable one_ne_zero x
  have c (i) : DifferentiableAt ℝ (fun _ : E ↦ axis i) x := differentiableAt_const _
  unfold rotGrad
  erw [divergence_sub (h1.smul (c 0)) (h0.smul (c 1)), plane_div_smul h1 (c 0),
    plane_div_smul h0 (c 1), inner_gradient_left, inner_gradient_left,
    swap_partial hf (axis 1) (axis 0)]
  simp [plane_divergence]

/-- Scalar curl of a planar field, computed from its Fréchet derivative. -/
@[expose] public noncomputable def planeCurl (g : E → E) (x : E) : ℝ :=
  (fderiv ℝ g x (EuclideanSpace.single 0 1)) 1 -
  (fderiv ℝ g x (EuclideanSpace.single 1 1)) 0

/-- Sum of squared norms of the two columns of the planar derivative,
in the sense of the squared Frobenius norm. -/
@[expose] public noncomputable def planeEnergy (g : E → E) (x : E) : ℝ :=
  ‖fderiv ℝ g x (EuclideanSpace.single 0 1)‖ ^ 2 +
  ‖fderiv ℝ g x (EuclideanSpace.single 1 1)‖ ^ 2

private lemma continuous_energy {g : E → E} (hg : ContDiff ℝ 1 g) :
    Continuous (planeEnergy g) := by
  have h (i) : Continuous (fun x ↦ fderiv ℝ g x (axis i)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact ((h 0).norm.pow 2).add ((h 1).norm.pow 2)

private lemma continuous_curl {g : E → E} (hg : ContDiff ℝ 1 g) : Continuous (planeCurl g) := by
  have h (i j) : Continuous (fun x ↦ fderiv ℝ g x (axis i) j) :=
    (EuclideanSpace.proj j).continuous.comp
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  exact (h 0 1).sub (h 1 0)

variable {g : E → E} {D K : Set E} {c ζ : E → ℝ}

private lemma determinant_identity (hg : ContDiff ℝ 2 g) (x : E) :
    divergence ℝ g x ^ 2 + planeCurl g x ^ 2 - planeEnergy g x =
      2 * divergence ℝ (fun y ↦ coord g 0 y • rotGrad (coord g 1) y) x := by
  obtain ⟨hr, hz⟩ := rotGrad_properties (coord_smooth hg 1)
  rw [plane_div_smul ((coord_smooth hg 0).differentiable (by norm_num) x)
    (hr.differentiable one_ne_zero x), hz, inner_gradient_left, plane_divergence]
  unfold rotGrad planeCurl planeEnergy
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    coord_deriv hg, coord_deriv hg, coord_deriv hg, coord_deriv hg]
  simp only [axis, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  ring

/-- The integral of the squared Frobenius norm of the derivative of a twice
continuously differentiable planar field vanishing off a compact set equals the
integral there of the squared divergence plus the squared scalar curl. -/
public theorem integral_plane_energy (hD : IsCompact D) (hg : ContDiff ℝ 2 g)
    (hs : ∀ x ∉ D, g x = 0) :
    (∫ x in D, planeEnergy g x) = ∫ x in D, divergence ℝ g x ^ 2 + planeCurl g x ^ 2 := by
  let V := fun y ↦ coord g 0 y • rotGrad (coord g 1) y
  have hv : ContDiff ℝ 1 V := ((coord_smooth hg 0).of_le (by norm_num)).smul
    (rotGrad_properties (coord_smooth hg 1)).1
  have hi := integral_plane_divergence hD hv (fun x hx ↦ by simp [V, coord, hs x hx])
  have h : (∫ x in D, (divergence ℝ g x ^ 2 + planeCurl g x ^ 2) - planeEnergy g x) = 0 := by
    simp_rw [determinant_identity hg]
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ hi
  have hg' := hg.of_le (m := 1) (by norm_num)
  erw [integral_sub ((((continuous_divergence hg').pow 2).add
    ((continuous_curl hg').pow 2)).continuousOn.integrableOn_compact hD)
    ((continuous_energy hg').continuousOn.integrableOn_compact hD), sub_eq_zero] at h
  exact h.symm

private lemma curl_gradient (hc : ContDiff ℝ 2 c) (hg : ContDiff ℝ 2 (gradient c)) (x : E) :
    planeCurl (gradient c) x = 0 := by
  have he (i) : coord (gradient c) i = fun y ↦ fderiv ℝ c y (axis i) := by
    ext y
    rw [← inner_gradient_left]
    simp [coord, axis, -inner_gradient_left, EuclideanSpace.inner_single_right]
  change (fderiv ℝ (gradient c) x (axis 0)) 1 - (fderiv ℝ (gradient c) x (axis 1)) 0 = 0
  rw [← coord_deriv hg, ← coord_deriv hg, he, he, swap_partial hc (axis 1), sub_self]

private lemma curl_smul (hζ : ContDiff ℝ 2 ζ) (hg : ContDiff ℝ 2 g) (x : E)
    (hz : planeCurl g x = 0) :
    |planeCurl (fun y ↦ ζ y • g y) x| ≤
      ‖gradient ζ x‖ * ‖g x‖ + ‖gradient ζ x‖ * ‖g x‖ := by
  have h (i j : Fin 2) : |fderiv ℝ ζ x (axis i) * (g x) j| ≤ ‖gradient ζ x‖ * ‖g x‖ := by
    rw [abs_mul, ← inner_gradient_left]
    have hn : ‖axis i‖ = 1 := by
      simp [axis]
    apply mul_le_mul _ (PiLp.norm_apply_le (g x) j) (abs_nonneg _) (norm_nonneg _)
    simpa [hn] using abs_real_inner_le_norm (gradient ζ x) (axis i)
  have he : planeCurl (fun y ↦ ζ y • g y) x = ζ x * planeCurl g x +
      (fderiv ℝ ζ x (axis 0) * g x 1 - fderiv ℝ ζ x (axis 1) * g x 0) := by
    simp [planeCurl, axis, fderiv_fun_smul (hζ.differentiable (by norm_num) x)
      (hg.differentiable (by norm_num) x)]
    ring
  rw [he, hz, mul_zero, zero_add]
  exact (abs_sub _ _).trans (add_le_add (h 0 1) (h 1 0))

variable {P R : ℝ}

private lemma localized_energy (hK : IsCompact K) (hc : ContDiff ℝ 2 c)
    (hg : ContDiff ℝ 2 (gradient c)) (hP : 0 ≤ P)
    (h₁ : ∀ x, ‖gradient c x‖ ≤ R) (h₂ : ∀ x, |Δ c x| ≤ R)
    (hζ : Profile K P ζ) (hs : ∀ x ∉ K, ζ x = 0) :
    (∫ x in K, planeEnergy (fun y ↦ ζ y • gradient c y) x) ≤
      volume.real K * ((P * R + P * R) ^ 2 + (P * R + P * R) ^ 2) := by
  let F y := ζ y • gradient c y
  have hf : ContDiff ℝ 2 F := hζ.smooth.smul hg
  have hf' := hf.of_le (m := 1) (by norm_num)
  rw [integral_plane_energy hK hf (fun y hy ↦ by simp [F, hs y hy]), ← smul_eq_mul,
    ← setIntegral_const]
  apply setIntegral_mono_on ((((continuous_divergence hf').pow 2).add
    ((continuous_curl hf').pow 2)).continuousOn.integrableOn_compact hK)
    (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet
  intro x hx
  obtain ⟨ha, hb, _⟩ := hζ.bound x hx
  have hi := mul_le_mul hb (h₁ x) (norm_nonneg _) hP
  have hcurl := (curl_smul hζ.smooth hg x (curl_gradient hc hg x)).trans (add_le_add hi hi)
  have hd : |divergence ℝ F x| ≤ P * R + P * R := by
    unfold F
    rw [plane_div_smul (hζ.smooth.differentiable (by norm_num) x)
      (hg.differentiable (by norm_num) x), plane_div_gradient hc]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (hζ.nonneg x)]
    exact add_le_add (mul_le_mul ha (h₂ x) (abs_nonneg _) hP)
      ((abs_real_inner_le_norm _ _).trans hi)
  exact add_le_add (sq_le_sq.mpr (hd.trans (le_abs_self _)))
    (sq_le_sq.mpr (hcurl.trans (le_abs_self _)))

/-- On any closed disk of positive radius, the integral of the squared Frobenius
norm of the Hessian is bounded uniformly over twice continuously differentiable
potentials with twice continuously differentiable gradient and a common global
bound on the gradient norm and absolute Laplacian. -/
public theorem gradient_energy_bound {d : ℝ} (hd : 0 < d) (R : ℝ) :
    ∃ B : ℝ, ∀ c : E → ℝ, ContDiff ℝ 2 c → ContDiff ℝ 2 (gradient c) →
      (∀ x, ‖gradient c x‖ ≤ R) → (∀ x, |Δ c x| ≤ R) →
      (∫ x in Metric.closedBall (0 : E) d, planeEnergy (gradient c) x) ≤ B := by
  let φ : ContDiffBump (0 : E) := ⟨d + 1, d + 2, by positivity, by linarith⟩
  let K := Metric.closedBall (0 : E) φ.rOut
  have hk : IsCompact K := isCompact_closedBall _ _
  have hφ : ContDiff ℝ 2 (φ : E → ℝ) := φ.contDiff (n := 2)
  obtain ⟨P, hp, _, hpr⟩ := exists_profile hk hφ (fun x ↦ φ.nonneg) 0
  have hs (x) (hx : x ∉ K) : φ x = 0 := φ.zero_of_le_dist (le_of_not_ge hx)
  refine ⟨volume.real K * ((P * R + P * R) ^ 2 + (P * R + P * R) ^ 2), ?_⟩
  intro c hc hg h₁ h₂
  let F := fun y ↦ φ y • gradient c y
  have hf : ContDiff ℝ 2 F := hφ.smul hg
  have hi := (continuous_energy (hf.of_le (m := 1) (by norm_num))).continuousOn
    |>.integrableOn_compact (μ := volume) hk
  have hn : 0 ≤ᵐ[volume.restrict K] planeEnergy F := Eventually.of_forall fun x ↦
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsub : Metric.closedBall (0 : E) d ⊆ K := Metric.closedBall_subset_closedBall
    (show d ≤ d + 2 by linarith)
  apply le_trans _ (localized_energy hk hc hg hp h₁ h₂ hpr hs)
  apply le_trans _ (setIntegral_mono_set hi hn (Eventually.of_forall fun _ h ↦ hsub h))
  apply le_of_eq
  apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
  intro x hx
  have hm : Metric.ball (0 : E) φ.rIn ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds
    (Metric.closedBall_subset_ball (show d < d + 1 by linarith) hx)
  have he : F =ᶠ[𝓝 x] gradient c := by
    filter_upwards [hm] with y hy
    simp [F, φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
  simp only [planeEnergy, he.fderiv_eq]

private lemma div_comp_le {A : E → E} (hA : ContDiff ℝ 1 A) (hg : ContDiff ℝ 1 g)
    (hP : 0 ≤ P) (x : E) (hx : ‖fderiv ℝ A (g x)‖ ≤ P) :
    |divergence ℝ (A ∘ g) x| ≤ P * (2 + planeEnergy g x) := by
  have h (i : Fin 2) : |fderiv ℝ (A ∘ g) x (axis i) i| ≤
      P * (1 + ‖fderiv ℝ g x (axis i)‖ ^ 2) := by
    rw [← Real.norm_eq_abs]
    apply (PiLp.norm_apply_le (fderiv ℝ (A ∘ g) x (axis i)) i).trans
    rw [fderiv_comp x (hA.differentiable one_ne_zero _) (hg.differentiable one_ne_zero _),
      ContinuousLinearMap.comp_apply]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_mul hx _ (norm_nonneg _) hP
    linarith only [sq_nonneg (‖fderiv ℝ g x (axis i)‖ - 1),
      sq_nonneg ‖fderiv ℝ g x (axis i)‖]
  rw [plane_divergence, Fin.sum_univ_two]
  apply (abs_add_le _ _).trans
  apply (add_le_add (h 0) (h 1)).trans
  unfold axis planeEnergy
  exact le_of_eq (by ring)

/-- For any continuously differentiable velocity map and fixed positive disk
radius, the integral of the absolute divergence of the map composed with a
gradient has a uniform upper bound. The potentials and their gradients must be
twice continuously differentiable, with common global bound `R` on the gradient
norm and absolute Laplacian. -/
public theorem velocity_trace_bound {d : ℝ} (hd : 0 < d) (R : ℝ) {A : E → E}
    (hA : ContDiff ℝ 1 A) :
    ∃ B : ℝ, ∀ c : E → ℝ, ContDiff ℝ 2 c → ContDiff ℝ 2 (gradient c) →
      (∀ x, ‖gradient c x‖ ≤ R) → (∀ x, |Δ c x| ≤ R) →
      (∫ x in Metric.closedBall (0 : E) d, |divergence ℝ (A ∘ gradient c) x|) ≤ B := by
  let D := Metric.closedBall (0 : E) d
  have hD : IsCompact D := isCompact_closedBall _ _
  obtain ⟨B, hb⟩ := gradient_energy_bound hd R
  obtain ⟨P, hp⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hA.continuous_fderiv one_ne_zero).continuousOn
  have hn : 0 ≤ max P 0 := le_max_right _ _
  refine ⟨max P 0 * (volume.real D * 2 + B), ?_⟩
  intro c hc hg h₁ h₂
  have hg' := hg.of_le (m := 1) (by norm_num)
  have hf := (continuous_divergence (hA.comp hg')).abs
  have hi : IntegrableOn (fun _ ↦ (2 : ℝ)) D := integrableOn_const hD.measure_lt_top.ne
  have hj := (continuous_energy hg').continuousOn.integrableOn_compact (μ := volume) hD
  apply (setIntegral_mono_on (hf.continuousOn.integrableOn_compact hD)
    ((hi.add hj).const_mul (max P 0)) hD.measurableSet (fun x _ ↦
      div_comp_le hA hg' hn x ((hp _ (by simpa [Metric.mem_closedBall] using h₁ x)).trans
        (le_max_left _ _)))).trans
  erw [integral_const_mul, integral_add hi hj, setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hb c hc hg h₁ h₂)) hn

end FluxLimitedChemotaxis
