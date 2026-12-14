/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Finite propagation speed and domain of dependence for the wave equation

This module proves `finite_speed_domain_of_dependence` (Evans, *Partial Differential Equations*,
2nd ed., §2.4.3, Theorem 6): for a $C^2$ solution $u$ of the wave equation $u_{tt} - c^2 \Delta u
= 0$ on $\mathbb{R}^n \times [0, \infty)$ ($n \ge 1$, $c > 0$) and apex $(x_0, t_0)$ ($t_0 > 0$),
the local wave energy
$$E(t) = \frac{1}{2} \int_{B(x_0, c(t_0 - t))} \bigl(u_t(x, t)^2 + c^2 \|\nabla_x u(x, t)\|^2
  \bigr)\,dx$$
satisfies $E'(t) \le 0$ on $(0, t_0)$, $E(t) \le E(0)$ on $[0, t_0)$, and vanishing of $u(\cdot, 0)$
and $u_t(\cdot, 0)$ on $B(x_0, c t_0)$ implies $u = 0$ on the entire closed backward cone
$\{(x, t) : t \in [0, t_0],\, \|x - x_0\| \le c(t_0 - t)\}$.

## Proof overview

1. **Polar coordinates on balls and annuli**: Using
   `Measure.measurePreserving_homeomorphUnitSphereProd`, integrals over balls $B(x_0, r)$ and
   annuli $a < \|x - x_0\| < r$ reduce to iterated integrals
   $\int_a^r \rho^{n-1} \int_{S^{n-1}} f(x_0 + \rho \omega)\,d\sigma(\omega)\,d\rho$.
2. **Gauss divergence theorem on balls**: Applying Rademacher's integration by parts
   (`LipschitzWith.integral_lineDeriv_mul_eq`) against the Lipschitz radial cutoff
   $\chi_\varepsilon$ and letting $\varepsilon \to 0^+$ yields
   $\int_{B(x_0, r)} \operatorname{div} F = r^{n-1} \int_{S^{n-1}} \langle F(x_0 + r \omega),
   \omega \rangle\,d\sigma(\omega)$.
3. **Energy dissipation**: Differentiating $E(t)$ via Leibniz's rule on the polar
   representation, substituting $u_{tt} = c^2 \Delta u$ and symmetry of mixed partials
   $D_t \nabla_x u = \nabla_x u_t$, applying the ball divergence theorem to $u_t \nabla_x u$, and
   bounding the sphere integrand by Cauchy–Schwarz and AM–GM yields $E'(t) \le 0$.
4. **Domain of dependence**: Continuity of $E$ on $[0, t_0)$ yields $E(t) \le E(0)$; when
   $E(0) = 0$, $u_t = 0$ on the open backward cone, whence $u = 0$ on the open cone by MVT and on
   the closed cone (including boundary and apex) by continuity.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.PDE.WaveFiniteSpeedWanted

open Set Metric MeasureTheory Filter
open scoped Laplacian RealInnerProductSpace Topology

/-- For a real scalar field $u$ on $\mathbb R^n\times\mathbb R$, the local wave energy at $t$ is
$\tfrac12\int_{B(x_0,c(t_0-t))}(u_t(x,t)^2+c^2\lVert\nabla_x u(x,t)\rVert^2)\,dx$. Here $u_t$ is the
time derivative taken within $[0,\infty)$, in particular the right derivative at zero. -/
noncomputable def waveEnergy {n : ℕ} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in ball x₀ (c * (t₀ - t)),
    (derivWithin (fun s => u (x, s)) (Ici 0) t) ^ 2 +
      c ^ 2 * ‖gradient (fun y => u (y, t)) x‖ ^ 2

/-! ### Section 1: Polar coordinate integration on balls and annuli -/

section Polar

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma nontrivial_euc {n : ℕ} (hn : 1 ≤ n) : Nontrivial (Euc n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  infer_instance

private lemma finrank_euc (n : ℕ) : Module.finrank ℝ (Euc n) = n :=
  finrank_euclideanSpace_fin

private lemma integral_polar_of_integrable {n : ℕ} (hn : 1 ≤ n)
    {g : Euc n → ℝ} (hg : Integrable g volume) :
    ∫ y : Euc n, g y =
      ∫ ρ in Ioi (0 : ℝ),
        ρ ^ (n - 1) * ∫ ω : sphere (0 : Euc n) 1, g (ρ • ω.1) ∂volume.toSphere := by
  have : Nontrivial (Euc n) := nontrivial_euc hn
  have hmp := (volume : Measure (Euc n)).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ (Euc n) = n := finrank_euc n
  have h1 : ∫ y : Euc n, g y =
      ∫ y : ({(0 : Euc n)}ᶜ : Set (Euc n)), g y.1
        ∂(volume.comap (Subtype.val : ({(0 : Euc n)}ᶜ : Set (Euc n)) → Euc n)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
  have hcomp_eq : (fun p : sphere (0 : Euc n) 1 × Ioi (0 : ℝ) => g (p.2.1 • p.1.1)) ∘
      homeomorphUnitSphereProd (Euc n) = fun y : ({(0 : Euc n)}ᶜ : Set (Euc n)) => g y.1 := by
    funext y
    simp only [Function.comp_apply, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    have hy0 : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr y.2
    rw [smul_smul, mul_inv_cancel₀ hy0, one_smul]
  have h2 : ∫ y : ({(0 : Euc n)}ᶜ : Set (Euc n)), g y.1
        ∂(volume.comap (Subtype.val : ({(0 : Euc n)}ᶜ : Set (Euc n)) → Euc n)) =
      ∫ p : sphere (0 : Euc n) 1 × Ioi (0 : ℝ), g (p.2.1 • p.1.1)
        ∂(volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Euc n) - 1))) := by
    have h := hmp.integral_comp (Homeomorph.measurableEmbedding _)
      (fun p : sphere (0 : Euc n) 1 × Ioi (0 : ℝ) => g (p.2.1 • p.1.1))
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact (congrFun hcomp_eq y).symm
  have hint_prod : Integrable (fun p : sphere (0 : Euc n) 1 × Ioi (0 : ℝ) => g (p.2.1 • p.1.1))
      (volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Euc n) - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _), hcomp_eq]
    change Integrable (g ∘ Subtype.val) _
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hg.integrableOn
  have h3 : ∫ p : sphere (0 : Euc n) 1 × Ioi (0 : ℝ), g (p.2.1 • p.1.1)
        ∂(volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Euc n) - 1))) =
      ∫ ρ : Ioi (0 : ℝ), ∫ ω : sphere (0 : Euc n) 1, g (ρ.1 • ω.1) ∂volume.toSphere
        ∂(Measure.volumeIoiPow (Module.finrank ℝ (Euc n) - 1)) :=
    integral_prod_symm _ hint_prod
  rw [h1, h2, h3]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun a : ℝ => Real.toNNReal (a ^ (Module.finrank ℝ (Euc n) - 1)) •
        ∫ ω : sphere (0 : Euc n) 1, g (a • ω.1) ∂volume.toSphere)]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  simp only [hdim, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (pow_nonneg hρ.out.le _)]

private lemma integral_annulus_eq_intervalIntegral {n : ℕ} (hn : 1 ≤ n)
    (x₀ : Euc n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f : Euc n → ℝ}
    (hf : IntegrableOn f {x : Euc n | a < dist x x₀ ∧ dist x x₀ < b} volume) :
    ∫ x in {x : Euc n | a < dist x x₀ ∧ dist x x₀ < b}, f x =
      ∫ ρ in a..b,
        ρ ^ (n - 1) * ∫ ω : sphere (0 : Euc n) 1, f (x₀ + ρ • ω.1) ∂volume.toSphere := by
  let A : Set (Euc n) := {x | a < dist x x₀ ∧ dist x x₀ < b}
  let A₀ : Set (Euc n) := {y | a < ‖y‖ ∧ ‖y‖ < b}
  have hA₀_meas : MeasurableSet A₀ :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hpre : (fun y : Euc n => x₀ + y) ⁻¹' A = A₀ := by
    ext y; simp [A, A₀, dist_eq_norm]
  have hshift : ∫ x in A, f x = ∫ y in A₀, f (x₀ + y) := by
    rw [← hpre]
    exact ((measurePreserving_add_left volume x₀).setIntegral_preimage_emb
      (measurableEmbedding_addLeft x₀) f A).symm
  have hint_A₀ : IntegrableOn (fun y => f (x₀ + y)) A₀ volume := by
    rw [← hpre]
    exact ((measurePreserving_add_left volume x₀).integrableOn_comp_preimage
      (measurableEmbedding_addLeft x₀)).mpr hf
  have hint_ind : Integrable (A₀.indicator fun y => f (x₀ + y)) volume :=
    (integrable_indicator_iff hA₀_meas).mpr hint_A₀
  rw [hshift, ← integral_indicator hA₀_meas, integral_polar_of_integrable hn hint_ind]
  have hcongr : ∫ ρ in Ioi (0 : ℝ),
        ρ ^ (n - 1) * ∫ ω : sphere (0 : Euc n) 1,
          (A₀.indicator fun y => f (x₀ + y)) (ρ • ω.1) ∂volume.toSphere =
      ∫ ρ in Ioo a b,
        ρ ^ (n - 1) * ∫ ω : sphere (0 : Euc n) 1, f (x₀ + ρ • ω.1) ∂volume.toSphere := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    by_cases hρ0 : 0 < ρ
    · rw [indicator_of_mem hρ0]
      by_cases hρab : a < ρ ∧ ρ < b
      · rw [indicator_of_mem hρab]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        have hmem : ρ • ω.1 ∈ A₀ := by
          simp only [A₀, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hρ0.le,
            mem_sphere_zero_iff_norm.mp ω.2, mul_one]
          exact hρab
        exact Set.indicator_of_mem hmem _
      · rw [indicator_of_notMem hρab]
        have h0 : ∀ ω : sphere (0 : Euc n) 1,
            (A₀.indicator fun y => f (x₀ + y)) (ρ • ω.1) = 0 := by
          intro ω
          have hnot : ρ • ω.1 ∉ A₀ := by
            simp only [A₀, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hρ0.le,
              mem_sphere_zero_iff_norm.mp ω.2, mul_one]
            exact hρab
          exact Set.indicator_of_notMem hnot _
        simp [h0]
    · rw [indicator_of_notMem hρ0, indicator_of_notMem]
      intro h
      exact hρ0 (lt_of_le_of_lt ha h.1)
  rw [hcongr, intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma integral_ball_eq_intervalIntegral {n : ℕ} (hn : 1 ≤ n)
    (x₀ : Euc n) {r : ℝ} (hr : 0 ≤ r)
    {f : Euc n → ℝ} (hf : ContinuousOn f (closedBall x₀ r)) :
    ∫ x in ball x₀ r, f x =
      ∫ ρ in (0 : ℝ)..r,
        ρ ^ (n - 1) * ∫ ω : sphere (0 : Euc n) 1, f (x₀ + ρ • ω.1) ∂volume.toSphere := by
  have : Nontrivial (Euc n) := nontrivial_euc hn
  have hae : ball x₀ r =ᵐ[volume] {x : Euc n | 0 < dist x x₀ ∧ dist x x₀ < r} := by
    have hdiff : ball x₀ r \ {x₀} = {x : Euc n | 0 < dist x x₀ ∧ dist x x₀ < r} := by
      ext x
      simp only [Set.mem_sdiff, mem_ball, mem_singleton_iff, mem_ofPred_eq, dist_pos]
      exact and_comm
    rw [← hdiff]
    exact (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right
      (measure_singleton x₀))).symm
  rw [setIntegral_congr_set hae]
  have hint : IntegrableOn f {x : Euc n | 0 < dist x x₀ ∧ dist x x₀ < r} volume :=
    (hf.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      (fun x hx => mem_closedBall.mpr hx.2.le)
  exact integral_annulus_eq_intervalIntegral hn x₀ le_rfl hr hint

end Polar

/-! ### Section 2: Divergence theorem on balls via Rademacher integration by parts -/

section Divergence

private noncomputable def radCutoff {n : ℕ} (x₀ : Euc n) (r ε : ℝ) (x : Euc n) : ℝ :=
  min 1 (max 0 ((r - dist x x₀) / ε))

private lemma radCutoff_nonneg {n : ℕ} (x₀ : Euc n) (r ε : ℝ) (x : Euc n) :
    0 ≤ radCutoff x₀ r ε x :=
  le_min zero_le_one (le_max_left 0 _)

private lemma radCutoff_le_one {n : ℕ} (x₀ : Euc n) (r ε : ℝ) (x : Euc n) :
    radCutoff x₀ r ε x ≤ 1 :=
  min_le_left 1 _

private lemma radCutoff_eq_one {n : ℕ} {x₀ : Euc n} {r ε : ℝ} (hε : 0 < ε)
    {x : Euc n} (hx : dist x x₀ ≤ r - ε) : radCutoff x₀ r ε x = 1 := by
  have h1 : 1 ≤ (r - dist x x₀) / ε := (one_le_div hε).mpr (by linarith)
  simp only [radCutoff, max_eq_right (le_trans zero_le_one h1), min_eq_left h1]

private lemma radCutoff_eq_zero {n : ℕ} {x₀ : Euc n} {r ε : ℝ} (hε : 0 < ε)
    {x : Euc n} (hx : r ≤ dist x x₀) : radCutoff x₀ r ε x = 0 := by
  have h0 : (r - dist x x₀) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  simp only [radCutoff, max_eq_left h0, min_eq_right zero_le_one]

private lemma radCutoff_lipschitz {n : ℕ} (x₀ : Euc n) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal ε⁻¹) (radCutoff x₀ r ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hε.le), Real.dist_eq]
  have hclamp : ∀ a b : ℝ, |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := fun a b => by
    have h1 : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |max 0 a - max 0 b| := by
      rw [min_comm 1 (max 0 a), min_comm 1 (max 0 b)]
      exact abs_min_sub_min_le_max (max 0 a) 1 (max 0 b) 1 |>.trans_eq (by simp)
    have h2 : |max 0 a - max 0 b| ≤ |a - b| := by
      rw [max_comm 0 a, max_comm 0 b]
      exact abs_max_sub_max_le_max a 0 b 0 |>.trans_eq (by simp)
    exact h1.trans h2
  have h1 := hclamp ((r - dist x x₀) / ε) ((r - dist y x₀) / ε)
  have h2 : |(r - dist x x₀) / ε - (r - dist y x₀) / ε| = ε⁻¹ * |dist y x₀ - dist x x₀| := by
    rw [← sub_div, show r - dist x x₀ - (r - dist y x₀) = dist y x₀ - dist x x₀ by ring,
      abs_div, abs_of_pos hε, div_eq_inv_mul]
  calc
    |radCutoff x₀ r ε x - radCutoff x₀ r ε y|
        ≤ ε⁻¹ * |dist y x₀ - dist x x₀| := h2 ▸ h1
    _ ≤ ε⁻¹ * dist x y := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le)
        rw [dist_comm x y]
        exact abs_dist_sub_le y x x₀

private lemma radCutoff_lineDeriv_annulus {n : ℕ} {x₀ : Euc n} {r ε : ℝ} (hε : 0 < ε)
    (hεr : ε < r) {x : Euc n} (hlo : r - ε < dist x x₀) (hhi : dist x x₀ < r) (v : Euc n) :
    lineDeriv ℝ (radCutoff x₀ r ε) x (-v) =
      ε⁻¹ * inner ℝ v ((dist x x₀)⁻¹ • (x - x₀)) := by
  have hxpos : 0 < dist x x₀ := lt_trans (sub_pos.mpr hεr) hlo
  have hxne : x - x₀ ≠ 0 := by
    intro h
    have : dist x x₀ = 0 := by simpa [dist_eq_norm] using congrArg norm h
    linarith
  have hev : radCutoff x₀ r ε =ᶠ[𝓝 x] (fun y => (r - ‖y - x₀‖) / ε) := by
    have hopen : IsOpen {y : Euc n | r - ε < dist y x₀ ∧ dist y x₀ < r} :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hlo, hhi⟩] with y hy
    have h0 : 0 < (r - dist y x₀) / ε := div_pos (sub_pos.mpr hy.2) hε
    have h1 : (r - dist y x₀) / ε < 1 := (div_lt_one hε).mpr (by linarith [hy.1])
    simp only [radCutoff, max_eq_right h0.le, min_eq_right h1.le]
    rw [dist_eq_norm]
  have hd_sq : HasFDerivAt (fun y : Euc n => ‖y - x₀‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
    have h := (hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const x₀)
    simpa [Function.comp_def, ContinuousLinearMap.comp_id, two_smul] using h
  have hd_norm : HasFDerivAt (fun y : Euc n => ‖y - x₀‖)
      ((‖x - x₀‖⁻¹ : ℝ) • innerSL ℝ (x - x₀)) x := by
    have hsq_pos : ‖x - x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hxne)
    have hsqrt : HasFDerivAt (fun y : Euc n => Real.sqrt (‖y - x₀‖ ^ 2))
        ((1 / (2 * Real.sqrt (‖x - x₀‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ (x - x₀))) x :=
      (Real.hasDerivAt_sqrt hsq_pos).comp_hasFDerivAt x hd_sq
    have hfun : (fun y : Euc n => Real.sqrt (‖y - x₀‖ ^ 2)) = (fun y : Euc n => ‖y - x₀‖) := by
      funext y; exact Real.sqrt_sq (norm_nonneg _)
    rw [hfun] at hsqrt
    convert hsqrt using 1
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      Real.sqrt_sq (norm_nonneg _)]
    field_simp
  have hd : HasFDerivAt (fun y : Euc n => (r - ‖y - x₀‖) / ε)
      ((ε⁻¹ : ℝ) • (-((‖x - x₀‖⁻¹ : ℝ) • innerSL ℝ (x - x₀)))) x := by
    have hsub := hd_norm.const_sub r
    have hmul := hsub.const_mul ε⁻¹
    simpa only [div_eq_inv_mul] using hmul
  rw [hev.lineDeriv_eq, (hd.hasLineDerivAt (-v)).lineDeriv]
  simp only [FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply,
    innerSL_apply_apply, inner_neg_right, smul_eq_mul, dist_eq_norm,
    real_inner_smul_right, real_inner_comm v (x - x₀)]
  ring

private lemma continuousOn_sphere_integral_general {n : ℕ} {r : ℝ}
    {g : ℝ → sphere (0 : Euc n) 1 → ℝ}
    (hg : ContinuousOn (fun p : ℝ × sphere (0 : Euc n) 1 => g p.1 p.2) (Icc 0 r ×ˢ univ)) :
    ContinuousOn (fun ρ : ℝ => ρ ^ (n - 1) *
      ∫ ω : sphere (0 : Euc n) 1, g ρ ω ∂volume.toSphere) (Icc 0 r) := by
  refine (continuous_pow (n - 1)).continuousOn.mul ?_
  have : CompactSpace (sphere (0 : Euc n) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc n) 1)
  have hcomp_prod : IsCompact (Icc (0 : ℝ) r ×ˢ (univ : Set (sphere (0 : Euc n) 1))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M, hM⟩ := hcomp_prod.exists_bound_of_continuousOn hg
  intro ρ₀ hρ₀
  refine continuousWithinAt_of_dominated (bound := fun _ : sphere (0 : Euc n) 1 => M) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hc : Continuous (fun ω : sphere (0 : Euc n) 1 => g ρ ω) := by
      rw [← continuousOn_univ]
      exact hg.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun ω _ => ⟨hρ, mem_univ ω⟩)
    exact hc.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact Eventually.of_forall fun ω => hM (ρ, ω) ⟨hρ, mem_univ ω⟩
  · exact integrable_const M
  · refine Eventually.of_forall fun ω => ?_
    have hc : ContinuousOn (fun ρ : ℝ => g ρ ω) (Icc 0 r) :=
      hg.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun ρ hρ => ⟨hρ, mem_univ ω⟩)
    exact hc ρ₀ hρ₀

private lemma divergence_theorem_ball {n : ℕ} (hn : 1 ≤ n) (x₀ : Euc n) {r : ℝ} (hr : 0 < r)
    {F : Euc n → Euc n} (hF : ContDiff ℝ 1 F) :
    ∫ x in ball x₀ r,
      (∑ i : Fin n, fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)) =
    r ^ (n - 1) *
      ∫ ω : sphere (0 : Euc n) 1, inner ℝ (F (x₀ + r • ω.1)) ω.1 ∂volume.toSphere := by
  have : Nontrivial (Euc n) := nontrivial_euc hn
  let divF : Euc n → ℝ := fun x =>
    ∑ i : Fin n, fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)
  have hq_cont : ∀ i : Fin n, ContDiff ℝ 1 (fun y => F y i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF
  have hdiv_cont : Continuous divF :=
    continuous_finsetSum _ fun i _ =>
      ((hq_cont i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdiv_int : IntegrableOn divF (ball x₀ r) volume :=
    (hdiv_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      ball_subset_closedBall
  have hibp : ∀ (ε : ℝ), 0 < ε → ε < r →
      ∫ x in ball x₀ r, radCutoff x₀ r ε x * divF x =
      ε⁻¹ * ∫ ρ in (r - ε)..r, ρ ^ (n - 1) *
        ∫ ω : sphere (0 : Euc n) 1, inner ℝ (F (x₀ + ρ • ω.1)) ω.1 ∂volume.toSphere := by
    intro ε hε hεr
    have hA_meas : MeasurableSet {x : Euc n | r - ε < dist x x₀ ∧ dist x x₀ < r} :=
      (measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable).inter
        (measurableSet_lt (continuous_id.dist continuous_const).measurable measurable_const)
    have hcomp_ibp : ∀ i : Fin n,
        ∫ x in ball x₀ r, radCutoff x₀ r ε x *
          fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1) =
        ε⁻¹ * ∫ x in {x : Euc n | r - ε < dist x x₀ ∧ dist x x₀ < r},
          inner ℝ (EuclideanSpace.single i (1 : ℝ)) ((dist x x₀)⁻¹ • (x - x₀)) * F x i := by
      intro i
      let q : Euc n → ℝ := fun y => F y i
      have hq : ContDiff ℝ 1 q := hq_cont i
      obtain ⟨K, hK⟩ := hq.contDiffOn.exists_lipschitzOnWith one_ne_zero
        (convex_closedBall x₀ r) (isCompact_closedBall x₀ r)
      obtain ⟨g, hg, he⟩ := hK.extend_real
      have hcs : HasCompactSupport (radCutoff x₀ r ε) :=
        HasCompactSupport.intro (isCompact_closedBall x₀ r) fun x hx =>
          radCutoff_eq_zero hε (le_of_lt (by simpa [mem_closedBall] using hx))
      have hs1 : ∀ᵐ x : Euc n, x ∉ sphere x₀ r :=
        measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere_of_ne_zero volume x₀ hr.ne')
      have hs2 : ∀ᵐ x : Euc n, x ∉ sphere x₀ (r - ε) :=
        measure_eq_zero_iff_ae_notMem.mp
          (Measure.addHaar_sphere_of_ne_zero volume x₀ (sub_pos.mpr hεr).ne')
      rw [← integral_indicator measurableSet_ball, ← integral_indicator hA_meas,
        ← integral_const_mul]
      calc
        ∫ x, (ball x₀ r).indicator
              (fun x => radCutoff x₀ r ε x * fderiv ℝ q x (EuclideanSpace.single i 1)) x
            = ∫ x, lineDeriv ℝ g x (EuclideanSpace.single i 1) * radCutoff x₀ r ε x := by
              refine integral_congr_ae ?_
              filter_upwards [hs1] with x hx
              by_cases hmem : x ∈ ball x₀ r
              · have hnhds : closedBall x₀ r ∈ 𝓝 x :=
                  mem_of_superset (isOpen_ball.mem_nhds hmem) ball_subset_closedBall
                have hd : DifferentiableAt ℝ q x := (hq.differentiable one_ne_zero) x
                have heq : q =ᶠ[𝓝 x] g := Filter.eventually_of_mem hnhds fun _ hz => he hz
                rw [indicator_of_mem hmem, ← heq.lineDeriv_eq,
                  (hd.hasFDerivAt.hasLineDerivAt _).lineDeriv, mul_comm]
              · have hgt : r < dist x x₀ := by
                  have hge : r ≤ dist x x₀ := not_lt.mp (by simpa [mem_ball] using hmem)
                  have hne : dist x x₀ ≠ r := fun h => hx (mem_sphere.mpr h)
                  exact lt_of_le_of_ne hge hne.symm
                rw [indicator_of_notMem hmem, radCutoff_eq_zero hε hgt.le, mul_zero]
        _ = ∫ x, lineDeriv ℝ (radCutoff x₀ r ε) x (-(EuclideanSpace.single i 1)) * g x :=
              hg.integral_lineDeriv_mul_eq (radCutoff_lipschitz x₀ r hε) hcs _
        _ = ∫ x, ε⁻¹ * {x : Euc n | r - ε < dist x x₀ ∧ dist x x₀ < r}.indicator
              (fun x => inner ℝ (EuclideanSpace.single i (1 : ℝ))
                ((dist x x₀)⁻¹ • (x - x₀)) * q x) x := by
              refine integral_congr_ae ?_
              filter_upwards [hs1, hs2] with x hx1 hx2
              by_cases hhi : dist x x₀ < r
              · by_cases hlo : r - ε < dist x x₀
                · have hmemA : x ∈ {x : Euc n | r - ε < dist x x₀ ∧ dist x x₀ < r} := ⟨hlo, hhi⟩
                  rw [indicator_of_mem hmemA, radCutoff_lineDeriv_annulus hε hεr hlo hhi,
                    he (mem_closedBall.mpr hhi.le), mul_assoc]
                · have hlt : dist x x₀ < r - ε := by
                    have hne : dist x x₀ ≠ r - ε := fun h => hx2 (mem_sphere.mpr h)
                    exact lt_of_le_of_ne (not_lt.mp hlo) hne
                  have hnotA : x ∉ {x : Euc n | r - ε < dist x x₀ ∧ dist x x₀ < r} := fun h =>
                    hlo h.1
                  have hev1 : radCutoff x₀ r ε =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
                    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hlt)] with y hy
                    exact radCutoff_eq_one hε (mem_ball.mp hy).le
                  rw [indicator_of_notMem hnotA, hev1.lineDeriv_eq,
                    ((hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt _).lineDeriv]
                  simp
              · have hgt : r < dist x x₀ := by
                  have hne : dist x x₀ ≠ r := fun h => hx1 (mem_sphere.mpr h)
                  exact lt_of_le_of_ne (not_lt.mp hhi) hne.symm
                have hnotA : x ∉ {x : Euc n | r - ε < dist x x₀ ∧ dist x x₀ < r} := fun h =>
                  hhi h.2
                have hev0 : radCutoff x₀ r ε =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
                  filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds
                    (by simpa [mem_closedBall] using hgt)] with y hy
                  exact radCutoff_eq_zero hε (le_of_lt (by simpa [mem_closedBall] using hy))
                rw [indicator_of_notMem hnotA, hev0.lineDeriv_eq,
                  ((hasFDerivAt_const (0 : ℝ) x).hasLineDerivAt _).lineDeriv]
                simp
    have hsum_lhs :
        ∫ x in ball x₀ r, radCutoff x₀ r ε x * divF x =
        ∑ i : Fin n, ∫ x in ball x₀ r, radCutoff x₀ r ε x *
          fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1) := by
      simp_rw [divF, Finset.mul_sum]
      refine integral_finsetSum _ fun i _ => ?_
      have hc : Continuous (fun x => radCutoff x₀ r ε x *
          fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)) :=
        (radCutoff_lipschitz x₀ r hε).continuous.mul
          (((hq_cont i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
        ball_subset_closedBall
    rw [hsum_lhs]
    simp_rw [hcomp_ibp, ← Finset.mul_sum]
    congr 1
    have hcomp_ann : IsCompact {x : Euc n | r - ε ≤ dist x x₀ ∧ dist x x₀ ≤ r} := by
      refine (isCompact_closedBall x₀ r).of_isClosed_subset ?_ (fun x hx => mem_closedBall.mpr hx.2)
      exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const)
    have hcont_unit : ContinuousOn (fun x : Euc n => (dist x x₀)⁻¹ • (x - x₀))
        {x : Euc n | r - ε ≤ dist x x₀ ∧ dist x x₀ ≤ r} :=
      ((continuous_id.dist continuous_const).continuousOn.inv₀
        (fun x hx => ne_of_gt (by dsimp only [id]; linarith [hx.1, hεr]))).smul
        (continuous_id.sub continuous_const).continuousOn
    have hsum_rhs :
        ∑ i : Fin n, ∫ x in {x : Euc n | r - ε < dist x x₀ ∧ dist x x₀ < r},
          inner ℝ (EuclideanSpace.single i (1 : ℝ)) ((dist x x₀)⁻¹ • (x - x₀)) * F x i =
        ∫ x in {x : Euc n | r - ε < dist x x₀ ∧ dist x x₀ < r},
          inner ℝ (F x) ((dist x x₀)⁻¹ • (x - x₀)) := by
      rw [← integral_finsetSum]
      · refine setIntegral_congr_fun hA_meas fun x _ => ?_
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [EuclideanSpace.inner_single_left, one_mul, PiLp.smul_apply, smul_eq_mul,
          RCLike.inner_apply, conj_trivial]
      · intro i _
        have hcont_i : ContinuousOn
            (fun x : Euc n =>
              inner ℝ (EuclideanSpace.single i (1 : ℝ)) ((dist x x₀)⁻¹ • (x - x₀)) * F x i)
            {x : Euc n | r - ε ≤ dist x x₀ ∧ dist x x₀ ≤ r} :=
          (continuousOn_const.inner hcont_unit).mul (hq_cont i).continuous.continuousOn
        exact (hcont_i.integrableOn_compact hcomp_ann).mono_set (fun x hx => ⟨hx.1.le, hx.2.le⟩)
    rw [hsum_rhs]
    have hint_inner : IntegrableOn (fun x : Euc n => inner ℝ (F x) ((dist x x₀)⁻¹ • (x - x₀)))
        {x : Euc n | r - ε < dist x x₀ ∧ dist x x₀ < r} volume := by
      have hc : ContinuousOn (fun x : Euc n => inner ℝ (F x) ((dist x x₀)⁻¹ • (x - x₀)))
          {x : Euc n | r - ε ≤ dist x x₀ ∧ dist x x₀ ≤ r} :=
        hF.continuous.continuousOn.inner hcont_unit
      exact (hc.integrableOn_compact hcomp_ann).mono_set (fun x hx => ⟨hx.1.le, hx.2.le⟩)
    rw [integral_annulus_eq_intervalIntegral hn x₀ (sub_pos.mpr hεr).le (by linarith) hint_inner]
    refine intervalIntegral.integral_congr fun ρ hρ => ?_
    rw [Set.uIcc_of_le (by linarith)] at hρ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (sub_pos.mpr hεr) hρ.1
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hdist : dist (x₀ + ρ • ω.1) x₀ = ρ := by
      simp [dist_eq_norm, norm_smul, Real.norm_of_nonneg hρ_pos.le,
        mem_sphere_zero_iff_norm.mp ω.2]
    simp only [hdist, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
  -- Let ε → 0⁺ along `ε_k = r / (k + 2)`
  let ε : ℕ → ℝ := fun k => r / (k + 2 : ℝ)
  have hε_pos : ∀ k, 0 < ε k := fun k => div_pos hr (by positivity)
  have hε_lt : ∀ k, ε k < r := fun k => by
    dsimp only [ε]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ε, div_eq_mul_inv] using tendsto_const_nhds.mul h1
  -- LHS tends to `∫ x in ball x₀ r, divF x` by DCT
  have hLHS : Tendsto (fun k => ∫ x in ball x₀ r, radCutoff x₀ r (ε k) x * divF x)
      atTop (𝓝 (∫ x in ball x₀ r, divF x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖divF x‖) ?_ hdiv_int.norm ?_ ?_
    · intro k
      exact ((radCutoff_lipschitz x₀ r (hε_pos k)).continuous.aestronglyMeasurable.mul
        hdiv_int.aestronglyMeasurable)
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radCutoff_nonneg _ _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (radCutoff_le_one _ _ _ _)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hdist : dist x x₀ < r := mem_ball.mp hx
      have hev : ∀ᶠ k in atTop, radCutoff x₀ r (ε k) x * divF x = divF x := by
        have hlt : ∀ᶠ k in atTop, ε k < r - dist x x₀ :=
          hε_tendsto.eventually (gt_mem_nhds (sub_pos.mpr hdist))
        filter_upwards [hlt] with k hk
        rw [radCutoff_eq_one (hε_pos k) (by linarith), one_mul]
      exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
  -- RHS tends to `r ^ (n - 1) * ∫ ω, ⟪F (x₀ + r • ω.1), ω.1⟫_ℝ` by continuity at `r`
  let Φ : ℝ → ℝ := fun ρ => ρ ^ (n - 1) *
    ∫ ω : sphere (0 : Euc n) 1, inner ℝ (F (x₀ + ρ • ω.1)) ω.1 ∂volume.toSphere
  have hΦ_cont : ContinuousOn Φ (Icc 0 r) := by
    refine continuousOn_sphere_integral_general ?_
    have hmaps : MapsTo (fun p : ℝ × sphere (0 : Euc n) 1 => x₀ + p.1 • p.2.1)
        (Icc 0 r ×ˢ univ) (closedBall x₀ r) := by
      rintro ⟨ρ, ω⟩ ⟨hρ, _⟩
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hρ.1, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
      exact hρ.2
    exact (hF.continuous.comp
      (continuous_const.add
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))).continuousOn.inner
      (continuous_subtype_val.comp continuous_snd).continuousOn
  have hRHS : Tendsto (fun k => (ε k)⁻¹ * ∫ ρ in (r - ε k)..r, Φ ρ) atTop (𝓝 (Φ r)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hcont_r : ContinuousWithinAt Φ (Icc 0 r) r := hΦ_cont r ⟨hr.le, le_rfl⟩
    obtain ⟨η, hη, hball⟩ := Metric.continuousWithinAt_iff.mp hcont_r (δ / 2) (half_pos hδ)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) η hη
    refine ⟨N, fun k hk => ?_⟩
    have hεk_pos : 0 < ε k := hε_pos k
    have hεk_lt_r : ε k < r := hε_lt k
    have hεk_lt_η : ε k < η := by
      have := hN k hk
      simpa [Real.dist_eq, abs_of_pos hεk_pos] using this
    have hsub : (ε k)⁻¹ * (∫ ρ in (r - ε k)..r, Φ ρ) - Φ r =
        (ε k)⁻¹ * ∫ ρ in (r - ε k)..r, (Φ ρ - Φ r) := by
      have hconst : ∫ _ in (r - ε k)..r, Φ r = ε k * Φ r := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      have hint1 : IntervalIntegrable Φ volume (r - ε k) r :=
        (hΦ_cont.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          intro ρ hρ
          exact ⟨by linarith [hρ.1], hρ.2⟩)).intervalIntegrable
      rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const, hconst, mul_sub,
        inv_mul_cancel_left₀ hεk_pos.ne']
    rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (inv_pos.mpr hεk_pos)]
    have hbd : |∫ ρ in (r - ε k)..r, (Φ ρ - Φ r)| ≤ (δ / 2) * |r - (r - ε k)| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const (C := δ / 2) (f := fun ρ => Φ ρ - Φ r)
          fun ρ hρ => by
            rw [Set.uIoc_of_le (by linarith)] at hρ
            have hmem : ρ ∈ Icc 0 r := ⟨by linarith [hρ.1], hρ.2⟩
            have hdist : dist ρ r < η := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith [hρ.2])]
              linarith [hρ.1]
            exact le_of_lt (by simpa [Real.dist_eq] using hball hmem hdist)
    have hlen : |r - (r - ε k)| = ε k := by
      rw [show r - (r - ε k) = ε k by ring, abs_of_pos hεk_pos]
    rw [hlen] at hbd
    calc
      (ε k)⁻¹ * |∫ ρ in (r - ε k)..r, (Φ ρ - Φ r)|
          ≤ (ε k)⁻¹ * ((δ / 2) * ε k) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hεk_pos.le)
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have heq : (fun k => ∫ x in ball x₀ r, radCutoff x₀ r (ε k) x * divF x) =
      (fun k => (ε k)⁻¹ * ∫ ρ in (r - ε k)..r, Φ ρ) :=
    funext fun k => hibp (ε k) (hε_pos k) (hε_lt k)
  rw [heq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

end Divergence

/-! ### Section 3: Regularity, partial derivatives, and energy dissipation -/

section EnergyDissipation

private noncomputable def uTime {n : ℕ} (u : Euc n × ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  derivWithin (fun s => u (x, s)) (Ici 0) t

private noncomputable def energyDensity {n : ℕ} (c : ℝ) (u : Euc n × ℝ → ℝ)
    (x : Euc n) (t : ℝ) : ℝ :=
  (uTime u x t) ^ 2 + c ^ 2 * ‖gradient (fun y => u (y, t)) x‖ ^ 2

private lemma uniqueDiffOn_halfSpace (n : ℕ) :
    UniqueDiffOn ℝ (univ ×ˢ Ici (0 : ℝ) : Set (Euc n × ℝ)) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

private lemma uTime_eq_fderivWithin {n : ℕ} {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0)) {x : Euc n} {t : ℝ} (ht : 0 ≤ t) :
    uTime u x t = fderivWithin ℝ u (univ ×ˢ Ici 0) (x, t) (0, 1) := by
  have hd : HasFDerivWithinAt u (fderivWithin ℝ u (univ ×ˢ Ici 0) (x, t))
      (univ ×ˢ Ici 0) (x, t) :=
    (hu.differentiableOn (by norm_num) (x, t) ⟨mem_univ x, ht⟩).hasFDerivWithinAt
  have hslice : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hcomp : HasDerivWithinAt (fun s : ℝ => u (x, s))
      (fderivWithin ℝ u (univ ×ˢ Ici 0) (x, t) (0, 1)) (Ici 0) t :=
    hd.comp_hasDerivWithinAt t hslice.hasDerivWithinAt (fun s hs => ⟨mem_univ x, hs⟩)
  exact hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma gradient_eq_fderivWithin {n : ℕ} {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0)) {x : Euc n} {t : ℝ} (ht : 0 ≤ t) :
    gradient (fun y => u (y, t)) x =
      (InnerProductSpace.toDual ℝ (Euc n)).symm
        ((fderivWithin ℝ u (univ ×ˢ Ici 0) (x, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ)) := by
  have hd : HasFDerivWithinAt u (fderivWithin ℝ u (univ ×ˢ Ici 0) (x, t))
      (univ ×ˢ Ici 0) (x, t) :=
    (hu.differentiableOn (by norm_num) (x, t) ⟨mem_univ x, ht⟩).hasFDerivWithinAt
  have hslice : HasFDerivAt (fun y : Euc n => (y, t))
      (ContinuousLinearMap.inl ℝ (Euc n) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hcomp : HasFDerivWithinAt (fun y : Euc n => u (y, t))
      ((fderivWithin ℝ u (univ ×ˢ Ici 0) (x, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ))
      univ x :=
    HasFDerivWithinAt.comp x hd (hslice.hasFDerivWithinAt (s := univ))
      (fun y _ => ⟨mem_univ y, ht⟩)
  rw [gradient, (hasFDerivWithinAt_univ.mp hcomp).fderiv]

private lemma continuousOn_uTime {n : ℕ} {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0)) :
    ContinuousOn (fun p : Euc n × ℝ => uTime u p.1 p.2) (univ ×ˢ Ici 0) := by
  have hf : ContinuousOn (fun p : Euc n × ℝ => fderivWithin ℝ u (univ ×ˢ Ici 0) p (0, 1))
      (univ ×ˢ Ici 0) :=
    (hu.continuousOn_fderivWithin (uniqueDiffOn_halfSpace n) (by norm_num)).clm_apply
      continuousOn_const
  exact hf.congr fun p hp => uTime_eq_fderivWithin hu hp.2

private lemma continuousOn_gradient_u {n : ℕ} {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0)) :
    ContinuousOn (fun p : Euc n × ℝ => gradient (fun y => u (y, p.2)) p.1) (univ ×ˢ Ici 0) := by
  have hfd : ContinuousOn (fderivWithin ℝ u (univ ×ˢ Ici 0)) (univ ×ˢ Ici 0) :=
    hu.continuousOn_fderivWithin (uniqueDiffOn_halfSpace n) (by norm_num)
  have hcomp : ContinuousOn (fun p : Euc n × ℝ =>
      (fderivWithin ℝ u (univ ×ˢ Ici 0) p).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ))
      (univ ×ˢ Ici 0) :=
    (ContinuousLinearMap.compL ℝ (Euc n) (Euc n × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ (Euc n) ℝ) |>.continuous.comp_continuousOn hfd
  have hdual : ContinuousOn (fun p : Euc n × ℝ =>
      (InnerProductSpace.toDual ℝ (Euc n)).symm
        ((fderivWithin ℝ u (univ ×ˢ Ici 0) p).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ)))
      (univ ×ˢ Ici 0) :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.comp_continuousOn hcomp
  exact hdual.congr fun p hp => gradient_eq_fderivWithin hu hp.2

private lemma continuousOn_energyDensity {n : ℕ} (c : ℝ) {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0)) :
    ContinuousOn (fun p : Euc n × ℝ => energyDensity c u p.1 p.2) (univ ×ˢ Ici 0) := by
  unfold energyDensity
  exact ((continuousOn_uTime hu).pow 2).add
    (continuousOn_const.mul ((continuousOn_gradient_u hu).norm.pow 2))

private lemma contDiffAt_u_of_pos {n : ℕ} {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0)) {x : Euc n} {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 u (x, t) := by
  have hopen : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set (Euc n × ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hsub : (univ ×ˢ Ioi (0 : ℝ) : Set (Euc n × ℝ)) ⊆ univ ×ˢ Ici 0 :=
    prod_mono Subset.rfl Ioi_subset_Ici_self
  exact (hu.mono hsub).contDiffAt (hopen.mem_nhds ⟨mem_univ x, ht⟩)

private lemma uTime_eq_fderiv_of_pos {n : ℕ} {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0)) {x : Euc n} {t : ℝ} (ht : 0 < t) :
    uTime u x t = fderiv ℝ u (x, t) (0, 1) := by
  have hopen : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set (Euc n × ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hmem : (univ ×ˢ Ici (0 : ℝ) : Set (Euc n × ℝ)) ∈ 𝓝 (x, t) :=
    mem_of_superset (hopen.mem_nhds ⟨mem_univ x, ht⟩) (prod_mono Subset.rfl Ioi_subset_Ici_self)
  rw [uTime_eq_fderivWithin hu ht.le, fderivWithin_of_mem_nhds hmem]

private lemma gradient_eq_fderiv_of_pos {n : ℕ} {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0)) {x : Euc n} {t : ℝ} (ht : 0 < t) :
    gradient (fun y => u (y, t)) x =
      (InnerProductSpace.toDual ℝ (Euc n)).symm
        ((fderiv ℝ u (x, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ)) := by
  have hopen : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set (Euc n × ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hmem : (univ ×ˢ Ici (0 : ℝ) : Set (Euc n × ℝ)) ∈ 𝓝 (x, t) :=
    mem_of_superset (hopen.mem_nhds ⟨mem_univ x, ht⟩) (prod_mono Subset.rfl Ioi_subset_Ici_self)
  rw [gradient_eq_fderivWithin hu ht.le, fderivWithin_of_mem_nhds hmem]

private lemma gradient_coord_eq_fderiv {n : ℕ} {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0)) {x : Euc n} {t : ℝ} (ht : 0 < t) (i : Fin n) :
    (gradient (fun y => u (y, t)) x) i = fderiv ℝ u (x, t) (EuclideanSpace.single i 1, 0) := by
  rw [gradient_eq_fderiv_of_pos hu ht]
  have h1 : ((InnerProductSpace.toDual ℝ (Euc n)).symm
      ((fderiv ℝ u (x, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ))) i =
      inner ℝ (EuclideanSpace.single i (1 : ℝ))
        ((InnerProductSpace.toDual ℝ (Euc n)).symm
          ((fderiv ℝ u (x, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ))) := by
    simp [EuclideanSpace.inner_single_left]
  rw [h1, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rfl

private lemma contDiff_flux {n : ℕ} {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0)) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (fun x : Euc n => uTime u x t • gradient (fun y => u (y, t)) x) := by
  have hfd : ContDiff ℝ 1 (fun x : Euc n => fderiv ℝ u (x, t)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hu_at : ContDiffAt ℝ 2 u (x, t) := contDiffAt_u_of_pos hu ht
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) (x, t) := hu_at.fderiv_right (by norm_num)
    exact h1.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hut : ContDiff ℝ 1 (fun x : Euc n => uTime u x t) := by
    have heq : (fun x : Euc n => uTime u x t) = fun x => fderiv ℝ u (x, t) (0, 1) :=
      funext fun x => uTime_eq_fderiv_of_pos hu ht
    rw [heq]
    exact hfd.clm_apply contDiff_const
  have hgrad : ContDiff ℝ 1 (fun x : Euc n => gradient (fun y => u (y, t)) x) := by
    have heq : (fun x : Euc n => gradient (fun y => u (y, t)) x) = fun x =>
        (InnerProductSpace.toDual ℝ (Euc n)).symm
          ((fderiv ℝ u (x, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ)) :=
      funext fun x => gradient_eq_fderiv_of_pos hu ht
    rw [heq]
    have hcomp : ContDiff ℝ 1 (fun x : Euc n =>
        (fderiv ℝ u (x, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ)) :=
      ((ContinuousLinearMap.compL ℝ (Euc n) (Euc n × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ (Euc n) ℝ)).contDiff.comp hfd
    exact (InnerProductSpace.toDual ℝ (Euc n)).symm.contDiff.comp hcomp
  exact hut.smul hgrad

private lemma laplacian_eq_sum_fderiv_grad {n : ℕ} {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0)) {x : Euc n} {t : ℝ} (ht : 0 < t) :
    (Δ (fun y => u (y, t))) x =
      ∑ i : Fin n, fderiv ℝ (fun y => gradient (fun z => u (z, t)) y i) x
        (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hbasis : (EuclideanSpace.basisFun (Fin n) ℝ) i = EuclideanSpace.single i 1 := by
    ext j
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [hbasis, iteratedFDeriv_two_apply]
  have hslice_c2 : ContDiff ℝ 2 (fun y : Euc n => u (y, t)) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact (contDiffAt_u_of_pos hu ht).comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hgrad_eq : (fun y : Euc n => gradient (fun z => u (z, t)) y i) =
      fun y => fderiv ℝ (fun z => u (z, t)) y (EuclideanSpace.single i 1) := by
    funext y
    rw [gradient_coord_eq_fderiv hu ht i]
    have hslice : HasFDerivAt (fun z : Euc n => (z, t))
        (ContinuousLinearMap.inl ℝ (Euc n) ℝ) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    have hcomp : HasFDerivAt (fun z : Euc n => u (z, t))
        ((fderiv ℝ u (y, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ)) y :=
      ((contDiffAt_u_of_pos hu ht).differentiableAt (by norm_num)).hasFDerivAt.comp y hslice
    rw [hcomp.fderiv]
    rfl
  rw [hgrad_eq]
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun z => u (z, t))) x :=
    ((hslice_c2.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
  have heval : HasFDerivAt (fun y : Euc n => fderiv ℝ (fun z => u (z, t)) y
      (EuclideanSpace.single i (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (fun z => u (z, t))) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
      hfd_diff.hasFDerivAt
  rw [heval.fderiv]
  rfl

private lemma hasDerivAt_energyDensity_time {n : ℕ} (c : ℝ) {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0))
    (hwave : ∀ x : Euc n, ∀ t : ℝ, 0 < t →
      iteratedDeriv 2 (fun s => u (x, s)) t = c ^ 2 * (Δ (fun y => u (y, t))) x)
    (x : Euc n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => energyDensity c u x s)
      (2 * c ^ 2 * ∑ i : Fin n,
        fderiv ℝ (fun y => (uTime u y t • gradient (fun z => u (z, t)) y) i) x
          (EuclideanSpace.single i 1)) t := by
  have hu_at : ContDiffAt ℝ 2 u (x, t) := contDiffAt_u_of_pos hu ht
  -- Part 1: time derivative of `(uTime u x s) ^ 2`
  have hslice_t : ContDiffAt ℝ 2 (fun s : ℝ => u (x, s)) t :=
    hu_at.comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hut_ev : (fun s => uTime u x s) =ᶠ[𝓝 t] deriv (fun s => u (x, s)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hmem : Ici (0 : ℝ) ∈ 𝓝 s := mem_of_superset (isOpen_Ioi.mem_nhds hs) Ioi_subset_Ici_self
    exact derivWithin_of_mem_nhds hmem
  have hd_ut_raw : HasDerivAt (deriv (fun s => u (x, s)))
      (iteratedDeriv 2 (fun s => u (x, s)) t) t := by
    have h1 : DifferentiableAt ℝ (deriv (fun s => u (x, s))) t :=
      (hslice_t.derivWithin (by norm_num)).differentiableAt one_ne_zero
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h1.hasDerivAt
  have hd_ut : HasDerivAt (fun s => uTime u x s) (iteratedDeriv 2 (fun s => u (x, s)) t) t :=
    hd_ut_raw.congr_of_eventuallyEq hut_ev
  have hd_ut_sq : HasDerivAt (fun s => (uTime u x s) ^ 2)
      (2 * uTime u x t * iteratedDeriv 2 (fun s => u (x, s)) t) t := by
    convert hd_ut.pow 2 using 1
    ring
  -- Part 2: time derivative of `‖gradient (fun y => u (y, s)) x‖ ^ 2`
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) (x, t) :=
    (hu_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ u (x, t) :=
    hu_at.isSymmSndFDerivAt (by norm_num)
  have hd_coord : ∀ i : Fin n,
      HasDerivAt (fun s => (gradient (fun y => u (y, s)) x) i)
        (fderiv ℝ (fun y => uTime u y t) x (EuclideanSpace.single i 1)) t := by
    intro i
    have hev : (fun s => (gradient (fun y => u (y, s)) x) i) =ᶠ[𝓝 t]
        fun s => fderiv ℝ u (x, s) (EuclideanSpace.single i 1, 0) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact gradient_coord_eq_fderiv hu hs i
    have hslice : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ u (x, s))
        (fderiv ℝ (fderiv ℝ u) (x, t) (0, 1)) t :=
      hfd_diff.hasFDerivAt.comp_hasDerivAt t hslice
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ u (x, s) (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)))
        (fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) t :=
      (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t h1
    have heq_symm :
        fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) =
        fderiv ℝ (fun y => uTime u y t) x (EuclideanSpace.single i 1) := by
      rw [hsymm.eq (0, 1) (EuclideanSpace.single i 1, 0)]
      have hut_x : (fun y : Euc n => uTime u y t) = fun y => fderiv ℝ u (y, t) (0, 1) :=
        funext fun y => uTime_eq_fderiv_of_pos hu ht
      rw [hut_x]
      have hfd_x : HasFDerivAt (fun y : Euc n => fderiv ℝ u (y, t))
          ((fderiv ℝ (fderiv ℝ u) (x, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ)) x :=
        hfd_diff.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
      have heval : HasFDerivAt (fun y : Euc n => fderiv ℝ u (y, t) (0, 1))
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : Euc n), (1 : ℝ))).comp
            ((fderiv ℝ (fderiv ℝ u) (x, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ))) x :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : Euc n), (1 : ℝ))).hasFDerivAt.comp x hfd_x
      rw [heval.fderiv]
      rfl
    rw [heq_symm] at h2
    exact h2.congr_of_eventuallyEq hev
  have hnorm_sq : (fun s => ‖gradient (fun y => u (y, s)) x‖ ^ 2) =
      fun s => ∑ i : Fin n, ((gradient (fun y => u (y, s)) x) i) ^ 2 := by
    funext s
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hd_norm_sq : HasDerivAt (fun s => ‖gradient (fun y => u (y, s)) x‖ ^ 2)
      (∑ i : Fin n, 2 * (gradient (fun y => u (y, t)) x) i *
        fderiv ℝ (fun y => uTime u y t) x (EuclideanSpace.single i 1)) t := by
    rw [hnorm_sq]
    refine HasDerivAt.fun_sum fun i _ => ?_
    convert (hd_coord i).pow 2 using 1
    ring
  -- Combine with wave equation and product rule for divergence
  have hcomb : HasDerivAt (fun s => energyDensity c u x s)
      (2 * uTime u x t * iteratedDeriv 2 (fun s => u (x, s)) t +
        c ^ 2 * ∑ i : Fin n, 2 * (gradient (fun y => u (y, t)) x) i *
          fderiv ℝ (fun y => uTime u y t) x (EuclideanSpace.single i 1)) t :=
    hd_ut_sq.add (hd_norm_sq.const_mul (c ^ 2))
  convert hcomb using 1
  rw [hwave x t ht, laplacian_eq_sum_fderiv_grad hu ht]
  have hprod : ∀ i : Fin n,
      fderiv ℝ (fun y => (uTime u y t • gradient (fun z => u (z, t)) y) i) x
        (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y => uTime u y t) x (EuclideanSpace.single i 1) *
          (gradient (fun z => u (z, t)) x) i +
        uTime u x t * fderiv ℝ (fun y => (gradient (fun z => u (z, t)) y) i) x
          (EuclideanSpace.single i 1) := by
    intro i
    have hut_c1 : DifferentiableAt ℝ (fun y => uTime u y t) x := by
      have heq : (fun y => uTime u y t) = fun y => fderiv ℝ u (y, t) (0, 1) :=
        funext fun y => uTime_eq_fderiv_of_pos hu ht
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : Euc n), (1 : ℝ))).differentiableAt.comp x
        (hfd_diff.comp x (differentiableAt_id.prodMk (differentiableAt_const t)))
    have hgi_c1 : DifferentiableAt ℝ (fun y => (gradient (fun z => u (z, t)) y) i) x := by
      have heq : (fun y => (gradient (fun z => u (z, t)) y) i) =
          fun y => fderiv ℝ u (y, t) (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) :=
        funext fun y => gradient_coord_eq_fderiv hu ht i
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))).differentiableAt.comp x
        (hfd_diff.comp x (differentiableAt_id.prodMk (differentiableAt_const t)))
    have hfun : (fun y => (uTime u y t • gradient (fun z => u (z, t)) y) i) =
        fun y => uTime u y t * (gradient (fun z => u (z, t)) y) i := by
      funext y; simp [PiLp.smul_apply, smul_eq_mul]
    rw [hfun, (hut_c1.hasFDerivAt.fun_mul hgi_c1.hasFDerivAt).fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hprod, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

private noncomputable def energyDensityDt {n : ℕ} (c : ℝ) (u : Euc n × ℝ → ℝ)
    (x : Euc n) (s : ℝ) : ℝ :=
  2 * c ^ 2 * ∑ i : Fin n,
    fderiv ℝ (fun y => (uTime u y s • gradient (fun z => u (z, s)) y) i) x
      (EuclideanSpace.single i 1)

private lemma continuousOn_energyDensity_dt {n : ℕ} (c : ℝ) {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0))
    (hwave : ∀ x : Euc n, ∀ t : ℝ, 0 < t →
      iteratedDeriv 2 (fun s => u (x, s)) t = c ^ 2 * (Δ (fun y => u (y, t))) x) :
    ContinuousOn (fun p : Euc n × ℝ => energyDensityDt c u p.1 p.2) (univ ×ˢ Ioi 0) := by
  have hopen : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set (Euc n × ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hsub : (univ ×ˢ Ioi (0 : ℝ) : Set (Euc n × ℝ)) ⊆ univ ×ˢ Ici 0 :=
    prod_mono Subset.rfl Ioi_subset_Ici_self
  have hu_open : ContDiffOn ℝ 2 u (univ ×ˢ Ioi 0) := hu.mono hsub
  have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ u) (univ ×ˢ Ioi 0) := by
    have h1 := hu_open.fderivWithin hopen.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact h1.congr fun p hp => (fderivWithin_of_isOpen hopen hp).symm
  have hfd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (univ ×ˢ Ioi 0) := by
    have h1 := hfd_c1.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl
    exact h1.congr fun p hp => (fderivWithin_of_isOpen hopen hp).symm
  have hfd_cont : ContinuousOn (fderiv ℝ u) (univ ×ˢ Ioi 0) :=
    hfd_c1.continuousOn
  have heq : EqOn
      (fun p : Euc n × ℝ => energyDensityDt c u p.1 p.2)
      (fun p : Euc n × ℝ =>
        2 * c ^ 2 * ∑ i : Fin n,
          (fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single i 1, 0) (0, 1) *
              fderiv ℝ u p (EuclideanSpace.single i 1, 0) +
            fderiv ℝ u p (0, 1) *
              fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single i 1, 0)
                (EuclideanSpace.single i 1, 0)))
      (univ ×ˢ Ioi 0) := by
    intro ⟨x, t⟩ ⟨_, ht⟩
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) (x, t) :=
      ((contDiffAt_u_of_pos hu ht).fderiv_right (by norm_num)).differentiableAt one_ne_zero
    dsimp only [energyDensityDt]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfun : (fun y => (uTime u y t • gradient (fun z => u (z, t)) y) i) =
        fun y => fderiv ℝ u (y, t) (0, 1) *
          fderiv ℝ u (y, t) (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) := by
      funext y
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [← uTime_eq_fderiv_of_pos hu ht, ← gradient_coord_eq_fderiv hu ht i]
    have hfd_x : HasFDerivAt (fun y : Euc n => fderiv ℝ u (y, t))
        ((fderiv ℝ (fderiv ℝ u) (x, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ)) x :=
      hfd_diff.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
    have h1 : HasFDerivAt (fun y : Euc n => fderiv ℝ u (y, t) (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : Euc n), (1 : ℝ))).comp
          ((fderiv ℝ (fderiv ℝ u) (x, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ))) x :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : Euc n), (1 : ℝ))).hasFDerivAt.comp x hfd_x
    have h2 : HasFDerivAt (fun y : Euc n => fderiv ℝ u (y, t)
          (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))).comp
          ((fderiv ℝ (fderiv ℝ u) (x, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ))) x :=
      (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))).hasFDerivAt.comp x hfd_x
    rw [hfun, (h1.fun_mul h2).fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    ring
  have _ := hwave
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_)
  have h1 : ContinuousOn (fun p : Euc n × ℝ =>
      fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single i 1, 0) (0, 1)) (univ ×ˢ Ioi 0) :=
    (hfd2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
  have h2 : ContinuousOn (fun p : Euc n × ℝ =>
      fderiv ℝ u p (EuclideanSpace.single i 1, 0)) (univ ×ˢ Ioi 0) :=
    hfd_cont.clm_apply continuousOn_const
  have h3 : ContinuousOn (fun p : Euc n × ℝ => fderiv ℝ u p (0, 1)) (univ ×ˢ Ioi 0) :=
    hfd_cont.clm_apply continuousOn_const
  have h4 : ContinuousOn (fun p : Euc n × ℝ =>
      fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single i 1, 0)
        (EuclideanSpace.single i 1, 0)) (univ ×ˢ Ioi 0) :=
    (hfd2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
  exact (h1.mul h2).add (h3.mul h4)

private lemma continuousOn_sphere_energy {n : ℕ} (c : ℝ) {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0)) (x₀ : Euc n) :
    ContinuousOn (fun p : ℝ × ℝ => p.1 ^ (n - 1) *
      ∫ ω : sphere (0 : Euc n) 1,
        energyDensity c u (x₀ + p.1 • ω.1) p.2 ∂volume.toSphere)
      (Ici 0 ×ˢ Ici 0) := by
  refine ((continuous_pow (n - 1)).comp continuous_fst).continuousOn.mul ?_
  have : CompactSpace (sphere (0 : Euc n) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc n) 1)
  intro ⟨ρ₀, t₀⟩ ⟨hρ₀, ht₀⟩
  let S : Set (ℝ × ℝ) := Icc 0 (ρ₀ + 1) ×ˢ Icc 0 (t₀ + 1)
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_nhds : S ∈ 𝓝[Ici 0 ×ˢ Ici 0] (ρ₀, t₀) := by
    have hmem : (Iio (ρ₀ + 1) ×ˢ Iio (t₀ + 1)) ∈ 𝓝 (ρ₀, t₀) :=
      (isOpen_Iio.prod isOpen_Iio).mem_nhds ⟨lt_add_one ρ₀, lt_add_one t₀⟩
    refine mem_of_superset (inter_mem_nhdsWithin (Ici 0 ×ˢ Ici 0) hmem) ?_
    rintro ⟨ρ, t⟩ ⟨⟨hρ1, ht1⟩, ⟨hρ2, ht2⟩⟩
    exact ⟨⟨hρ1, le_of_lt hρ2⟩, ⟨ht1, le_of_lt ht2⟩⟩
  let mapG : (ℝ × ℝ) × sphere (0 : Euc n) 1 → Euc n × ℝ :=
    fun q => (x₀ + q.1.1 • q.2.1, q.1.2)
  have hmapG_cont : Continuous mapG :=
    (continuous_const.add ((continuous_fst.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_fst)
  let G : (ℝ × ℝ) × sphere (0 : Euc n) 1 → ℝ :=
    fun q => energyDensity c u (mapG q).1 (mapG q).2
  have hG_cont : ContinuousOn G (S ×ˢ univ) :=
    (continuousOn_energyDensity c hu).comp hmapG_cont.continuousOn
      (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, ht⟩, _⟩ => ⟨mem_univ _, ht.1⟩)
  obtain ⟨M, hM⟩ := (hS_comp.prod isCompact_univ).exists_bound_of_continuousOn hG_cont
  refine continuousWithinAt_of_dominated (bound := fun _ : sphere (0 : Euc n) 1 => M) ?_ ?_ ?_ ?_
  · filter_upwards [hS_nhds] with p hp
    have hc : Continuous (fun ω : sphere (0 : Euc n) 1 => G (p, ω)) := by
      rw [← continuousOn_univ]
      exact hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun ω _ => ⟨hp, mem_univ ω⟩)
    exact hc.aestronglyMeasurable
  · filter_upwards [hS_nhds] with p hp
    exact Eventually.of_forall fun ω => hM (p, ω) ⟨hp, mem_univ ω⟩
  · exact integrable_const M
  · refine Eventually.of_forall fun ω => ?_
    have hc : ContinuousOn (fun p : ℝ × ℝ => G (p, ω)) S :=
      hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp, mem_univ ω⟩)
    exact (hc (ρ₀, t₀) ⟨⟨hρ₀, by linarith⟩, ⟨ht₀, by linarith⟩⟩).mono_of_mem_nhdsWithin hS_nhds

private lemma waveEnergy_eq_polar {n : ℕ} (hn : 1 ≤ n) (c : ℝ) {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0)) (x₀ : Euc n) {t₀ t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ t₀)
    (hc : 0 < c) :
    waveEnergy c u x₀ t₀ t =
      (1 / 2 : ℝ) * ∫ ρ in (0 : ℝ)..(c * (t₀ - t)), ρ ^ (n - 1) *
        ∫ ω : sphere (0 : Euc n) 1,
          energyDensity c u (x₀ + ρ • ω.1) t ∂volume.toSphere := by
  have hr : 0 ≤ c * (t₀ - t) := mul_nonneg hc.le (sub_nonneg.mpr ht)
  have hcont : ContinuousOn (fun x => energyDensity c u x t) (closedBall x₀ (c * (t₀ - t))) :=
    (continuousOn_energyDensity c hu).comp
      ((continuous_id : Continuous (fun x : Euc n => x)).prodMk
        (continuous_const : Continuous (fun _ : Euc n => t))).continuousOn
      (fun x _ => ⟨mem_univ x, ht0⟩)
  unfold waveEnergy
  congr 1
  change ∫ x in ball x₀ (c * (t₀ - t)), energyDensity c u x t = _
  exact integral_ball_eq_intervalIntegral hn x₀ hr hcont

private lemma continuousOn_fst_slice {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α × β → γ} {s : Set α} {t : Set (α × β)} {b : β}
    (hf : ContinuousOn f t) (h : ∀ a ∈ s, (a, b) ∈ t) :
    ContinuousOn (fun a => f (a, b)) s :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn h

private lemma continuous_comp_continuousOn {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : β → γ} {g : α → β} {t : Set β}
    (hf : ContinuousOn f t) (hg : Continuous g) (h : ∀ a, g a ∈ t) :
    Continuous (fun a => f (g a)) :=
  continuousOn_univ.mp (hf.comp hg.continuousOn (fun a _ => h a))

private lemma hasDerivAt_integral_ball_energyDensity {n : ℕ} (c : ℝ) {u : Euc n × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0))
    (hwave : ∀ x : Euc n, ∀ t : ℝ, 0 < t →
      iteratedDeriv 2 (fun s => u (x, s)) t = c ^ 2 * (Δ (fun y => u (y, t))) x)
    (x₀ : Euc n) (R : ℝ) {t δ : ℝ} (hδ : 0 < δ) (hδ_lo : 0 < t - δ) :
    HasDerivAt (fun s => ∫ x in ball x₀ R, energyDensity c u x s)
      (∫ x in ball x₀ R, energyDensityDt c u x t) t := by
  have hcomp : IsCompact (closedBall x₀ R ×ˢ Icc (t - δ) (t + δ)) :=
    (isCompact_closedBall x₀ R).prod isCompact_Icc
  have hdE_cont : ContinuousOn (fun p : Euc n × ℝ => energyDensityDt c u p.1 p.2)
      (closedBall x₀ R ×ˢ Icc (t - δ) (t + δ)) :=
    (continuousOn_energyDensity_dt c hu hwave).mono fun ⟨x, s⟩ ⟨_, hs⟩ =>
      ⟨mem_univ x, lt_of_lt_of_le hδ_lo hs.1⟩
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hdE_cont
  have hIoo_mem : Ioo (t - δ) (t + δ) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hmeas_s : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun x => energyDensity c u x s) (volume.restrict (ball x₀ R)) := by
    filter_upwards [hIoo_mem] with s hs
    have hs0 : 0 ≤ s := le_of_lt (lt_trans hδ_lo hs.1)
    have hc_s : ContinuousOn (fun x => energyDensity c u x s) (closedBall x₀ R) :=
      (continuousOn_energyDensity c hu).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨mem_univ x, hs0⟩)
    exact ((hc_s.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall).aestronglyMeasurable
  have hint_t : Integrable (fun x => energyDensity c u x t) (volume.restrict (ball x₀ R)) := by
    have ht0 : 0 ≤ t := le_of_lt (by linarith)
    have hc_t : ContinuousOn (fun x => energyDensity c u x t) (closedBall x₀ R) :=
      (continuousOn_energyDensity c hu).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨mem_univ x, ht0⟩)
    exact (hc_t.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hmeas_dt : AEStronglyMeasurable (fun x => energyDensityDt c u x t)
      (volume.restrict (ball x₀ R)) := by
    have ht_pos : 0 < t := by linarith
    have hc_dt : ContinuousOn (fun x => energyDensityDt c u x t) (closedBall x₀ R) :=
      continuousOn_fst_slice (continuousOn_energyDensity_dt c hu hwave)
        (fun x _ => ⟨mem_univ x, ht_pos⟩)
    exact ((hc_dt.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict (ball x₀ R)),
      ∀ s ∈ Ioo (t - δ) (t + δ), ‖energyDensityDt c u x s‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx s hs
    exact hM (x, s) ⟨ball_subset_closedBall hx, ⟨hs.1.le, hs.2.le⟩⟩
  have hbound_int : Integrable (fun _ : Euc n => M) (volume.restrict (ball x₀ R)) :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hdiff : ∀ᵐ x ∂(volume.restrict (ball x₀ R)),
      ∀ s ∈ Ioo (t - δ) (t + δ),
        HasDerivAt (fun τ => energyDensity c u x τ) (energyDensityDt c u x s) s := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x _ s hs
    exact hasDerivAt_energyDensity_time c hu hwave x (lt_trans hδ_lo hs.1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hIoo_mem hmeas_s hint_t hmeas_dt hbound hbound_int hdiff).2

private lemma waveEnergy_boundary_flux_nonpos {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c)
    {u : Euc n × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0))
    (x₀ : Euc n) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (1 / 2 : ℝ) *
      ((∫ x in ball x₀ r, energyDensityDt c u x t) +
        (-c * (r ^ (n - 1) *
          ∫ ω : sphere (0 : Euc n) 1,
            energyDensity c u (x₀ + r • ω.1) t ∂volume.toSphere)) + 0) ≤ 0 := by
  let F : Euc n → Euc n := fun x => uTime u x t • gradient (fun y => u (y, t)) x
  have hdiv : ∫ x in ball x₀ r, energyDensityDt c u x t =
      2 * c ^ 2 * (r ^ (n - 1) *
        ∫ ω : sphere (0 : Euc n) 1, inner ℝ (F (x₀ + r • ω.1)) ω.1 ∂volume.toSphere) := by
    unfold energyDensityDt
    rw [integral_const_mul, divergence_theorem_ball hn x₀ hr (contDiff_flux hu ht)]
  rw [hdiv]
  have hval : (1 / 2 : ℝ) *
      (2 * c ^ 2 * (r ^ (n - 1) *
        ∫ ω : sphere (0 : Euc n) 1, inner ℝ (F (x₀ + r • ω.1)) ω.1 ∂volume.toSphere) +
      (-c * (r ^ (n - 1) *
        ∫ ω : sphere (0 : Euc n) 1,
          energyDensity c u (x₀ + r • ω.1) t ∂volume.toSphere)) + 0) =
      r ^ (n - 1) *
        ∫ ω : sphere (0 : Euc n) 1,
          (c ^ 2 * inner ℝ (F (x₀ + r • ω.1)) ω.1 -
            (c / 2) * energyDensity c u (x₀ + r • ω.1) t) ∂volume.toSphere := by
    have : CompactSpace (sphere (0 : Euc n) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc n) 1)
    have hmap : Continuous (fun ω : sphere (0 : Euc n) 1 => x₀ + r • ω.1) :=
      (continuous_const : Continuous (fun _ : sphere (0 : Euc n) 1 => x₀)).add
        ((continuous_const : Continuous (fun _ : sphere (0 : Euc n) 1 => r)).smul
          continuous_subtype_val)
    have hint1 : Integrable (fun ω : sphere (0 : Euc n) 1 =>
        c ^ 2 * inner ℝ (F (x₀ + r • ω.1)) ω.1) volume.toSphere := by
      have hc1 : Continuous (fun ω : sphere (0 : Euc n) 1 =>
          c ^ 2 * inner ℝ (F (x₀ + r • ω.1)) ω.1) :=
        continuous_const.mul
          (((contDiff_flux hu ht).continuous.comp hmap).inner continuous_subtype_val)
      exact hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ω : sphere (0 : Euc n) 1 =>
        (c / 2) * energyDensity c u (x₀ + r • ω.1) t) volume.toSphere := by
      have hmap2 : Continuous (fun ω : sphere (0 : Euc n) 1 => (x₀ + r • ω.1, t)) :=
        hmap.prodMk continuous_const
      have hc2_base : Continuous
          (fun ω : sphere (0 : Euc n) 1 => energyDensity c u (x₀ + r • ω.1) t) :=
        continuous_comp_continuousOn (continuousOn_energyDensity c hu) hmap2
          (fun _ => ⟨mem_univ _, ht.le⟩)
      have hc2 : Continuous (fun ω : sphere (0 : Euc n) 1 =>
          (c / 2) * energyDensity c u (x₀ + r • ω.1) t) :=
        continuous_const.mul hc2_base
      exact hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul]
    ring
  rw [hval]
  refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr.le _) ?_
  refine integral_nonpos fun ω => ?_
  change c ^ 2 * inner ℝ (F (x₀ + r • ω.1)) ω.1 -
    (c / 2) * energyDensity c u (x₀ + r • ω.1) t ≤ 0
  dsimp only [F, energyDensity]
  rw [real_inner_smul_left]
  have hω : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  set a : ℝ := uTime u (x₀ + r • ω.1) t
  set g : Euc n := gradient (fun y => u (y, t)) (x₀ + r • ω.1)
  have hcs : |inner ℝ g ω.1| ≤ ‖g‖ := by
    simpa [hω] using abs_real_inner_le_norm g ω.1
  have hab : a * inner ℝ g ω.1 ≤ |a| * ‖g‖ := by
    calc
      a * inner ℝ g ω.1 ≤ |a * inner ℝ g ω.1| := le_abs_self _
      _ = |a| * |inner ℝ g ω.1| := abs_mul _ _
      _ ≤ |a| * ‖g‖ := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
  have hc2_ab : c ^ 2 * (a * inner ℝ g ω.1) ≤ c ^ 2 * (|a| * ‖g‖) :=
    mul_le_mul_of_nonneg_left hab (sq_nonneg c)
  have hamgm : 0 ≤ (|a| - c * ‖g‖) ^ 2 := sq_nonneg _
  have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
  nlinarith [hc2_ab, hamgm, hsq, hc]

private lemma hasDerivAt_waveEnergy_and_nonpos {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c)
    {u : Euc n × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0))
    (hwave : ∀ x : Euc n, ∀ t : ℝ, 0 < t →
      iteratedDeriv 2 (fun s => u (x, s)) t = c ^ 2 * (Δ (fun y => u (y, t))) x)
    (x₀ : Euc n) (t₀ : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 t₀) :
    ∃ e' : ℝ, HasDerivAt (waveEnergy c u x₀ t₀) e' t ∧ e' ≤ 0 := by
  let r : ℝ → ℝ := fun s => c * (t₀ - s)
  have hrt_pos : 0 < r t := mul_pos hc (sub_pos.mpr ht.2)
  let Φ : ℝ → ℝ → ℝ := fun ρ s =>
    ρ ^ (n - 1) * ∫ ω : sphere (0 : Euc n) 1,
      energyDensity c u (x₀ + ρ • ω.1) s ∂volume.toSphere
  have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
    continuousOn_sphere_energy c hu x₀
  -- Pick a small interval `[t - δ, t + δ] ⊂ (0, t₀)` around `t`
  let δ : ℝ := min (t / 2) ((t₀ - t) / 2)
  have hδ : 0 < δ := lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2))
  have hδ_lo : 0 < t - δ := by
    have : δ ≤ t / 2 := min_le_left _ _
    linarith [ht.1]
  have hδ_hi : t + δ < t₀ := by
    have : δ ≤ (t₀ - t) / 2 := min_le_right _ _
    linarith [ht.2]
  -- 1. Differentiate `G(s) = ∫ x in ball x₀ (r t), energyDensity c u x s` at `t`
  let G : ℝ → ℝ := fun s => ∫ x in ball x₀ (r t), energyDensity c u x s
  have hG_deriv : HasDerivAt G (∫ x in ball x₀ (r t), energyDensityDt c u x t) t :=
    hasDerivAt_integral_ball_energyDensity c hu hwave x₀ (r t) hδ hδ_lo
  -- 2. Differentiate `H(s) = ∫ ρ in (0 : ℝ)..(r s), Φ ρ t` at `t`
  let H : ℝ → ℝ := fun s => ∫ ρ in (0 : ℝ)..(r s), Φ ρ t
  have hr_deriv : HasDerivAt r (-c) t := by
    have h1 : HasDerivAt (fun s => t₀ - s) (-1) t := by
      simpa using (hasDerivAt_const t t₀).fun_sub (hasDerivAt_id t)
    convert h1.const_mul c using 1
    ring
  have hH_deriv : HasDerivAt H (-c * Φ (r t) t) t := by
    have hΦt_cont : ContinuousOn (fun ρ => Φ ρ t) (Ici 0) :=
      hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun ρ hρ => ⟨hρ, ht.1.le⟩)
    have h_int : ∀ᶠ ρ in 𝓝 (r t), IntervalIntegrable (fun τ => Φ τ t) volume 0 ρ := by
      filter_upwards [isOpen_Ioi.mem_nhds hrt_pos] with ρ hρ
      exact (hΦt_cont.mono (by
        rw [Set.uIcc_of_le hρ.le]
        intro τ hτ
        exact hτ.1)).intervalIntegrable
    have h_sm : StronglyMeasurableAtFilter (fun τ => Φ τ t) (𝓝 (r t)) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hΦt_cont.mono Ioi_subset_Ici_self)
        (r t) hrt_pos
    have h_ca : ContinuousAt (fun τ => Φ τ t) (r t) :=
      hΦt_cont.continuousAt (mem_of_superset (isOpen_Ioi.mem_nhds hrt_pos) Ioi_subset_Ici_self)
    have hftc := intervalIntegral.integral_hasDerivAt_right (h_int.self_of_nhds) h_sm h_ca
    have hcomp : HasDerivAt H (Φ (r t) t * (-c)) t := hftc.comp t hr_deriv
    simpa [mul_comm] using hcomp
  -- 3. Remainder `R(s) = ∫ ρ in (r t)..(r s), (Φ ρ s - Φ ρ t)` has derivative `0` at `t`
  let R : ℝ → ℝ := fun s => ∫ ρ in (r t)..(r s), (Φ ρ s - Φ ρ t)
  have hR_deriv : HasDerivAt R 0 t := by
    rw [hasDerivAt_iff_isLittleO]
    have hRt : R t = 0 := intervalIntegral.integral_same
    simp only [hRt, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hca : ContinuousAt (fun p : ℝ × ℝ => Φ p.1 p.2) (r t, t) :=
      hΦ_cont.continuousAt (mem_of_superset ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
        ⟨hrt_pos, ht.1⟩) (prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self))
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hca (ε / (4 * c)) (by positivity)
    let η' : ℝ := min (min δ (η / (2 * c))) (η / 2)
    have hη' : 0 < η' := lt_min (lt_min hδ (by positivity)) (half_pos hη)
    filter_upwards [Metric.ball_mem_nhds t hη'] with s hs
    have hst : |s - t| < η' := by simpa [Real.dist_eq] using hs
    have hst_η1 : c * |s - t| < η / 2 := by
      have : |s - t| < η / (2 * c) :=
        lt_of_lt_of_le hst ((min_le_left _ _).trans (min_le_right _ _))
      have := mul_lt_mul_of_pos_left this hc
      field_simp at this ⊢
      linarith
    have hst_η2 : |s - t| < η / 2 := lt_of_lt_of_le hst (min_le_right _ _)
    have hrs_dist : |r s - r t| = c * |s - t| := by
      rw [show r s - r t = -c * (s - t) by dsimp only [r]; ring, abs_mul, abs_neg,
        abs_of_pos hc]
    have hbd : ‖R s‖ ≤ (ε / (2 * c)) * |r s - r t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun ρ hρ => ?_
      have hρ_dist : |ρ - r t| ≤ |r s - r t| := by
        rw [Set.mem_uIoc] at hρ
        rcases hρ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hdist1 : dist (ρ, s) (r t, t) < η := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · rw [Real.dist_eq]; linarith [hρ_dist, hrs_dist, hst_η1, hη]
        · rw [Real.dist_eq]; linarith [hst_η2, hη]
      have hdist2 : dist (ρ, t) (r t, t) < η := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · rw [Real.dist_eq]; linarith [hρ_dist, hrs_dist, hst_η1, hη]
        · simp [hη]
      have h1 := hη_ball hdist1
      have h2 := hη_ball hdist2
      rw [Real.dist_eq] at h1 h2
      dsimp only at h1 h2
      have htri : |Φ ρ s - Φ ρ t| ≤ |Φ ρ s - Φ (r t) t| + |Φ ρ t - Φ (r t) t| := by
        have := abs_sub_le (Φ ρ s) (Φ (r t) t) (Φ ρ t)
        rw [abs_sub_comm (Φ (r t) t) (Φ ρ t)] at this
        exact this
      rw [Real.norm_eq_abs]
      have hhalf : ε / (4 * c) + ε / (4 * c) = ε / (2 * c) := by ring
      linarith
    calc
      ‖R s‖ ≤ (ε / (2 * c)) * |r s - r t| := hbd
      _ = (ε / (2 * c)) * (c * |s - t|) := by rw [hrs_dist]
      _ = (ε / 2) * |s - t| := by field_simp
      _ ≤ ε * ‖s - t‖ := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  -- 4. Combine `waveEnergy c u x₀ t₀ s = (1 / 2) * (G s + (H s - H t) + R s)` near `t`
  have hdecomp : waveEnergy c u x₀ t₀ =ᶠ[𝓝 t]
      fun s => (1 / 2 : ℝ) * (G s + (H s - H t) + R s) := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : t ∈ Ioo (t - δ) (t + δ))]
      with s hs
    have hs_pos : 0 < s := lt_trans hδ_lo hs.1
    have hs_lt : s < t₀ := lt_trans hs.2 hδ_hi
    have hrs_pos : 0 < r s := mul_pos hc (sub_pos.mpr hs_lt)
    rw [waveEnergy_eq_polar hn c hu x₀ hs_pos.le hs_lt.le hc]
    congr 1
    have hGs : G s = ∫ ρ in (0 : ℝ)..(r t), Φ ρ s := by
      have hc_s : ContinuousOn (fun x => energyDensity c u x s) (closedBall x₀ (r t)) :=
        (continuousOn_energyDensity c hu).comp
          ((continuous_id : Continuous (fun x : Euc n => x)).prodMk
            (continuous_const : Continuous (fun _ : Euc n => s))).continuousOn
          (fun x _ => ⟨mem_univ x, hs_pos.le⟩)
      exact integral_ball_eq_intervalIntegral hn x₀ hrt_pos.le hc_s
    have hΦ_int : ∀ (a b : ℝ) (τ : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ τ →
        IntervalIntegrable (fun ρ => Φ ρ τ) volume a b := by
      intro a b τ ha hb hτ
      have hcτ : ContinuousOn (fun ρ => Φ ρ τ) (Ici 0) :=
        hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun ρ hρ => ⟨hρ, hτ⟩)
      exact (hcτ.mono (fun ρ hρ => by
        rcases Set.mem_uIcc.mp hρ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact le_trans ha h1
        · exact le_trans hb h1)).intervalIntegrable
    have hsplit1 : ∫ ρ in (0 : ℝ)..(r s), Φ ρ s =
        (∫ ρ in (0 : ℝ)..(r t), Φ ρ s) + ∫ ρ in (r t)..(r s), Φ ρ s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hΦ_int 0 (r t) s le_rfl hrt_pos.le hs_pos.le)
        (hΦ_int (r t) (r s) s hrt_pos.le hrs_pos.le hs_pos.le)).symm
    have hsplit2 : H s - H t = ∫ ρ in (r t)..(r s), Φ ρ t := by
      dsimp only [H]
      have := intervalIntegral.integral_add_adjacent_intervals
        (hΦ_int 0 (r t) t le_rfl hrt_pos.le ht.1.le)
        (hΦ_int (r t) (r s) t hrt_pos.le hrs_pos.le ht.1.le)
      linarith
    have hsplit3 : (∫ ρ in (r t)..(r s), Φ ρ t) + R s = ∫ ρ in (r t)..(r s), Φ ρ s := by
      dsimp only [R]
      rw [← intervalIntegral.integral_add
        (hΦ_int (r t) (r s) t hrt_pos.le hrs_pos.le ht.1.le)
        ((hΦ_int (r t) (r s) s hrt_pos.le hrs_pos.le hs_pos.le).sub
          (hΦ_int (r t) (r s) t hrt_pos.le hrs_pos.le ht.1.le))]
      refine intervalIntegral.integral_congr fun ρ _ => by ring
    rw [hsplit1, hGs, hsplit2, add_assoc, hsplit3]
  have hE_deriv : HasDerivAt (waveEnergy c u x₀ t₀)
      ((1 / 2 : ℝ) * ((∫ x in ball x₀ (r t), energyDensityDt c u x t) + (-c * Φ (r t) t) + 0))
      t := by
    have hsum := ((hG_deriv.add (hH_deriv.sub_const (H t))).add hR_deriv).const_mul (1 / 2 : ℝ)
    exact hsum.congr_of_eventuallyEq hdecomp
  exact ⟨_, hE_deriv, waveEnergy_boundary_flux_nonpos hn c hc hu x₀ hrt_pos ht.1⟩

private lemma continuousOn_waveEnergy {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c)
    {u : Euc n × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0))
    (x₀ : Euc n) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (waveEnergy c u x₀ t₀) (Ico 0 t₀) := by
  let Φ : ℝ → ℝ → ℝ := fun ρ s =>
    ρ ^ (n - 1) * ∫ ω : sphere (0 : Euc n) 1,
      energyDensity c u (x₀ + ρ • ω.1) s ∂volume.toSphere
  have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
    continuousOn_sphere_energy c hu x₀
  intro t ht
  have heq : EqOn (waveEnergy c u x₀ t₀)
      (fun s => (1 / 2 : ℝ) * ∫ ρ in (0 : ℝ)..(c * (t₀ - s)), Φ ρ s) (Ico 0 t₀) :=
    fun s hs => waveEnergy_eq_polar hn c hu x₀ hs.1 hs.2.le hc
  refine ContinuousWithinAt.congr ?_ heq (heq ht)
  refine continuousWithinAt_const.mul ?_
  -- Prove `s ↦ ∫ ρ in (0 : ℝ)..(c * (t₀ - s)), Φ ρ s` is continuous within `Ico 0 t₀` at `t`
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let R₀ : ℝ := c * t₀
  have hR₀ : 0 < R₀ := mul_pos hc ht₀
  have hcomp : IsCompact (Icc 0 R₀ ×ˢ Icc 0 t₀) := isCompact_Icc.prod isCompact_Icc
  have hΦ_sub : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Icc 0 R₀ ×ˢ Icc 0 t₀) :=
    hΦ_cont.mono (prod_mono (fun _ h => h.1) (fun _ h => h.1))
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hΦ_sub
  have hM_nonneg : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM (0, 0) ⟨⟨le_rfl, hR₀.le⟩, ⟨le_rfl, ht₀.le⟩⟩)
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Icc 0 R₀ ×ˢ Icc 0 t₀) :=
    hcomp.uniformContinuousOn_of_continuous hΦ_sub
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * R₀)) (by positivity)
  let δ : ℝ := min δ₁ (ε / (2 * c * (M + 1)))
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  refine ⟨δ, hδ, fun s hs hdist => ?_⟩
  have hrt_mem : c * (t₀ - t) ∈ Icc 0 R₀ :=
    ⟨mul_nonneg hc.le (sub_nonneg.mpr ht.2.le), by dsimp only [R₀]; nlinarith [ht.1, hc]⟩
  have hrs_mem : c * (t₀ - s) ∈ Icc 0 R₀ :=
    ⟨mul_nonneg hc.le (sub_nonneg.mpr hs.2.le), by dsimp only [R₀]; nlinarith [hs.1, hc]⟩
  have hΦ_int : ∀ (a b τ : ℝ), a ∈ Icc 0 R₀ → b ∈ Icc 0 R₀ → τ ∈ Icc 0 t₀ →
      IntervalIntegrable (fun ρ => Φ ρ τ) volume a b := by
    intro a b τ ha hb hτ
    have hcτ : ContinuousOn (fun ρ => Φ ρ τ) (Icc 0 R₀) :=
      hΦ_sub.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun ρ hρ => ⟨hρ, hτ⟩)
    exact (hcτ.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hsplit : (∫ ρ in (0 : ℝ)..(c * (t₀ - s)), Φ ρ s) -
      (∫ ρ in (0 : ℝ)..(c * (t₀ - t)), Φ ρ t) =
      (∫ ρ in (0 : ℝ)..(c * (t₀ - t)), (Φ ρ s - Φ ρ t)) +
        (∫ ρ in (c * (t₀ - t))..(c * (t₀ - s)), Φ ρ s) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hΦ_int 0 (c * (t₀ - t)) s ⟨le_rfl, hR₀.le⟩ hrt_mem ⟨hs.1, hs.2.le⟩)
      (hΦ_int (c * (t₀ - t)) (c * (t₀ - s)) s hrt_mem hrs_mem ⟨hs.1, hs.2.le⟩)
    have h2 := intervalIntegral.integral_sub
      (hΦ_int 0 (c * (t₀ - t)) s ⟨le_rfl, hR₀.le⟩ hrt_mem ⟨hs.1, hs.2.le⟩)
      (hΦ_int 0 (c * (t₀ - t)) t ⟨le_rfl, hR₀.le⟩ hrt_mem ⟨ht.1, ht.2.le⟩)
    linarith
  rw [Real.dist_eq, hsplit]
  have hterm1 : |∫ ρ in (0 : ℝ)..(c * (t₀ - t)), (Φ ρ s - Φ ρ t)| ≤ (ε / (2 * R₀)) * R₀ := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * R₀))
      (f := fun ρ => Φ ρ s - Φ ρ t) fun ρ hρ => by
        rw [Set.uIoc_of_le hrt_mem.1] at hρ
        have hρ_mem : ρ ∈ Icc 0 R₀ := ⟨hρ.1.le, le_trans hρ.2 hrt_mem.2⟩
        have hpd : dist (ρ, s) (ρ, t) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact lt_of_lt_of_le hdist (min_le_left _ _)
        have := huc (ρ, s) ⟨hρ_mem, ⟨hs.1, hs.2.le⟩⟩ (ρ, t) ⟨hρ_mem, ⟨ht.1, ht.2.le⟩⟩ hpd
        exact le_of_lt (by simpa [Real.dist_eq] using this)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hrt_mem.1] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left hrt_mem.2 (by positivity))
  have hterm2 : |∫ ρ in (c * (t₀ - t))..(c * (t₀ - s)), Φ ρ s| < ε / 2 := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (f := fun ρ => Φ ρ s) fun ρ hρ => by
        have hρ_mem : ρ ∈ Icc 0 R₀ := Set.uIcc_subset_Icc hrt_mem hrs_mem (Set.uIoc_subset_uIcc hρ)
        exact hM (ρ, s) ⟨hρ_mem, ⟨hs.1, hs.2.le⟩⟩
    rw [Real.norm_eq_abs] at hbd
    have hlen : |c * (t₀ - s) - c * (t₀ - t)| = c * dist s t := by
      rw [show c * (t₀ - s) - c * (t₀ - t) = -c * (s - t) by ring, abs_mul, abs_neg,
        abs_of_pos hc, Real.dist_eq]
    rw [hlen] at hbd
    have hst : dist s t < ε / (2 * c * (M + 1)) := lt_of_lt_of_le hdist (min_le_right _ _)
    calc
      |∫ ρ in (c * (t₀ - t))..(c * (t₀ - s)), Φ ρ s|
          ≤ M * (c * dist s t) := hbd
      _ ≤ (M + 1) * (c * dist s t) := by
          nlinarith [dist_nonneg (x := s) (y := t), hc]
      _ < (M + 1) * (c * (ε / (2 * c * (M + 1)))) := by
          refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hst hc) (by linarith)
      _ = ε / 2 := by field_simp
  have hterm1' : |∫ ρ in (0 : ℝ)..(c * (t₀ - t)), (Φ ρ s - Φ ρ t)| ≤ ε / 2 := by
    have : (ε / (2 * R₀)) * R₀ = ε / 2 := by field_simp
    linarith
  calc
    |(∫ ρ in (0 : ℝ)..(c * (t₀ - t)), (Φ ρ s - Φ ρ t)) +
        ∫ ρ in (c * (t₀ - t))..(c * (t₀ - s)), Φ ρ s|
        ≤ |∫ ρ in (0 : ℝ)..(c * (t₀ - t)), (Φ ρ s - Φ ρ t)| +
            |∫ ρ in (c * (t₀ - t))..(c * (t₀ - s)), Φ ρ s| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

end EnergyDissipation

/-! ### Section 4: Main theorem -/

/-- **Finite propagation speed and domain of dependence.** For a real `C²` solution of
`u_tt - c² Δu = 0` on nonnegative times, with positive dimension, positive speed and
apex time `t₀ > 0`, the energy on each shrinking ball has a nonpositive derivative for
`0 < t < t₀` and is bounded by its initial value for `0 ≤ t < t₀`. Zero initial
displacement and velocity on `ball x₀ (c * t₀)` imply that the solution vanishes on the
entire closed backward characteristic cone, including its boundary and apex.

Initial velocity uses the right derivative `derivWithin` on `Ici 0`, consistent
with `C²` regularity on the closed time half-space. At positive times it agrees
with the ordinary derivative. Applying the cone conclusion to the difference of
two solutions shows that initial data in `closedBall x₀ (c * t₀)` determine the
solution at `(x₀, t₀)`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
§2.4.3, Theorem 6, pp. 83–84, and §7.2.4, Theorem 6, p. 414,
https://doi.org/10.1090/gsm/019. -/
theorem finite_speed_domain_of_dependence
    (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Ici 0))
    (hwave : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 < t →
      iteratedDeriv 2 (fun s => u (x, s)) t = c ^ 2 * (Δ (fun y => u (y, t))) x)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    (∀ t ∈ Ioo 0 t₀, ∃ e' : ℝ,
      HasDerivAt (waveEnergy c u x₀ t₀) e' t ∧ e' ≤ 0) ∧
    (∀ t ∈ Ico 0 t₀, waveEnergy c u x₀ t₀ t ≤ waveEnergy c u x₀ t₀ 0) ∧
    ((∀ x ∈ ball x₀ (c * t₀), u (x, 0) = 0 ∧
      derivWithin (fun s => u (x, s)) (Ici 0) 0 = 0) →
      ∀ t ∈ Icc 0 t₀, ∀ x ∈ closedBall x₀ (c * (t₀ - t)), u (x, t) = 0) := by
  have h1 : ∀ t ∈ Ioo 0 t₀, ∃ e' : ℝ, HasDerivAt (waveEnergy c u x₀ t₀) e' t ∧ e' ≤ 0 :=
    fun t ht => hasDerivAt_waveEnergy_and_nonpos hn c hc hu hwave x₀ t₀ ht
  have h2 : ∀ t ∈ Ico 0 t₀, waveEnergy c u x₀ t₀ t ≤ waveEnergy c u x₀ t₀ 0 := by
    intro t ht
    by_cases ht0 : t = 0
    · rw [ht0]
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hcont : ContinuousOn (waveEnergy c u x₀ t₀) (Icc 0 t) :=
      (continuousOn_waveEnergy hn c hc hu x₀ ht₀).mono
        (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
    have hderiv : ∀ s ∈ interior (Icc 0 t),
        DifferentiableWithinAt ℝ (waveEnergy c u x₀ t₀) (interior (Icc 0 t)) s ∧
        deriv (waveEnergy c u x₀ t₀) s ≤ 0 := by
      intro s hs
      rw [interior_Icc] at hs
      obtain ⟨e', he', hle⟩ := h1 s ⟨hs.1, lt_trans hs.2 ht.2⟩
      exact ⟨he'.differentiableAt.differentiableWithinAt, he'.deriv.symm ▸ hle⟩
    exact antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont
      (fun s hs => (hderiv s hs).1) (fun s hs => (hderiv s hs).2)
      ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
  refine ⟨h1, h2, ?_⟩
  intro hinit
  -- Step 1: Initial energy `waveEnergy c u x₀ t₀ 0 = 0`
  have hE0 : waveEnergy c u x₀ t₀ 0 = 0 := by
    unfold waveEnergy
    have hzero : ∫ x in ball x₀ (c * (t₀ - 0)),
        (derivWithin (fun s => u (x, s)) (Ici 0) 0) ^ 2 +
          c ^ 2 * ‖gradient (fun y => u (y, 0)) x‖ ^ 2 = 0 := by
      rw [sub_zero]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hgrad0 : gradient (fun y => u (y, 0)) x = 0 := by
        have hev : (fun y => u (y, 0)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy
          exact (hinit y hy).1
        simp [gradient, hev.fderiv_eq]
      rw [(hinit x hx).2, hgrad0]
      simp
    rw [hzero, mul_zero]
  -- Step 2: `u_t(x, t) = 0` on the open backward cone `0 ≤ t < t₀, x ∈ ball x₀ (c * (t₀ - t))`
  have hut_zero_open : ∀ t ∈ Ico 0 t₀, ∀ x ∈ ball x₀ (c * (t₀ - t)),
      derivWithin (fun s => u (x, s)) (Ici 0) t = 0 := by
    intro t ht x hx
    have hEt_le : waveEnergy c u x₀ t₀ t ≤ 0 := hE0 ▸ h2 t ht
    have hEt_nonneg : 0 ≤ waveEnergy c u x₀ t₀ t := by
      unfold waveEnergy
      refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_ball fun y _ => ?_)
      positivity
    have hEt_eq : ∫ y in ball x₀ (c * (t₀ - t)), energyDensity c u y t = 0 := by
      have : waveEnergy c u x₀ t₀ t = 0 := le_antisymm hEt_le hEt_nonneg
      unfold waveEnergy at this
      unfold energyDensity uTime
      linarith
    have hcont_t : ContinuousOn (fun y => energyDensity c u y t) (ball x₀ (c * (t₀ - t))) :=
      (continuousOn_energyDensity c hu).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun y _ => ⟨mem_univ y, ht.1⟩)
    have hint_t : IntegrableOn (fun y => energyDensity c u y t)
        (ball x₀ (c * (t₀ - t))) volume := by
      have hc_cl : ContinuousOn (fun y => energyDensity c u y t) (closedBall x₀ (c * (t₀ - t))) :=
        (continuousOn_energyDensity c hu).comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun y _ => ⟨mem_univ y, ht.1⟩)
      exact (hc_cl.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hdens0 : energyDensity c u x t = 0 := by
      by_contra hne
      have hpos : 0 < energyDensity c u x t :=
        lt_of_le_of_ne (by unfold energyDensity; positivity) (Ne.symm hne)
      have hpos_int : 0 < ∫ y in ball x₀ (c * (t₀ - t)), energyDensity c u y t := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          (Eventually.of_forall fun y => by unfold energyDensity; positivity) hint_t]
        have hopen_supp : IsOpen ({y | 0 < energyDensity c u y t} ∩ ball x₀ (c * (t₀ - t))) := by
          have hca : ∀ y ∈ ball x₀ (c * (t₀ - t)),
              ContinuousAt (fun z => energyDensity c u z t) y := fun y hy =>
            hcont_t.continuousAt (isOpen_ball.mem_nhds hy)
          rw [isOpen_iff_mem_nhds]
          rintro y ⟨hy_pos, hy_ball⟩
          exact Filter.inter_mem ((hca y hy_ball).eventually (isOpen_Ioi.mem_nhds hy_pos))
            (isOpen_ball.mem_nhds hy_ball)
        refine lt_of_lt_of_le (hopen_supp.measure_pos volume ⟨x, hpos, hx⟩) (measure_mono ?_)
        rintro y ⟨hy_pos, hy_ball⟩
        exact ⟨ne_of_gt hy_pos, hy_ball⟩
      linarith
    have hsq0 : (uTime u x t) ^ 2 = 0 := by
      unfold energyDensity at hdens0
      nlinarith [sq_nonneg (uTime u x t), sq_nonneg c, sq_nonneg ‖gradient (fun y => u (y, t)) x‖]
    exact sq_eq_zero_iff.mp hsq0
  -- Step 3: `u(x, t) = 0` on the open backward cone via MVT in time
  have hu_zero_open : ∀ t ∈ Ico 0 t₀, ∀ x ∈ ball x₀ (c * (t₀ - t)), u (x, t) = 0 := by
    intro t ht x hx
    by_cases ht0 : t = 0
    · rw [ht0]
      have hx0 : x ∈ ball x₀ (c * t₀) := by simpa [ht0] using hx
      exact (hinit x hx0).1
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hcont_s : ContinuousOn (fun s => u (x, s)) (Icc 0 t) :=
      hu.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs => ⟨mem_univ x, hs.1⟩)
    have hderiv_s : ∀ s ∈ Ioo 0 t, HasDerivAt (fun τ => u (x, τ)) 0 s := by
      intro s hs
      have hxs : x ∈ ball x₀ (c * (t₀ - s)) := by
        rw [mem_ball] at hx ⊢
        nlinarith [hs.2, hc]
      have h0 := hut_zero_open s ⟨hs.1.le, lt_trans hs.2 ht.2⟩ x hxs
      have hmem : Ici (0 : ℝ) ∈ 𝓝 s :=
        mem_of_superset (isOpen_Ioi.mem_nhds hs.1) Ioi_subset_Ici_self
      rw [derivWithin_of_mem_nhds hmem] at h0
      have hd : DifferentiableAt ℝ (fun τ => u (x, τ)) s :=
        ((contDiffAt_u_of_pos hu hs.1).comp s
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
      exact h0 ▸ hd.hasDerivAt
    have hle : u (x, t) ≤ u (x, 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont_s
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hderiv_s s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hderiv_s s hs).deriv.le)
        ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    have hge : u (x, 0) ≤ u (x, t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont_s
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hderiv_s s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hderiv_s s hs).deriv.ge)
        ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    have hconst : u (x, t) = u (x, 0) := le_antisymm hle hge
    have hx0 : x ∈ ball x₀ (c * t₀) := by
      rw [mem_ball] at hx ⊢
      nlinarith [ht_pos, hc]
    rw [hconst, (hinit x hx0).1]
  -- Step 4: Extend to the closed backward cone (including boundary and apex) by continuity
  intro t ht x hx
  let α : ℕ → ℝ := fun k => 1 - 1 / (k + 2 : ℝ)
  have hα_pos : ∀ k, 0 < α k := fun k => by
    dsimp only [α]
    have : (1 : ℝ) / (k + 2 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hα_lt : ∀ k, α k < 1 := fun k => by
    dsimp only [α]
    have : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
    linarith
  have hα_tendsto : Tendsto α atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [α] using tendsto_const_nhds.sub hinv
  let seq : ℕ → Euc n × ℝ := fun k => (x₀ + α k • (x - x₀), α k * t)
  have hseq_zero : ∀ k, u (seq k) = 0 := by
    intro k
    have htk_mem : α k * t ∈ Ico 0 t₀ := by
      refine ⟨mul_nonneg (hα_pos k).le ht.1, ?_⟩
      have h1 : α k * t ≤ α k * t₀ := mul_le_mul_of_nonneg_left ht.2 (hα_pos k).le
      nlinarith [hα_lt k, ht₀]
    have hxk_mem : x₀ + α k • (x - x₀) ∈ ball x₀ (c * (t₀ - α k * t)) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hα_pos k).le]
      have hx_le : ‖x - x₀‖ ≤ c * (t₀ - t) := by simpa [mem_closedBall, dist_eq_norm] using hx
      have h1 : α k * ‖x - x₀‖ ≤ α k * (c * (t₀ - t)) :=
        mul_le_mul_of_nonneg_left hx_le (hα_pos k).le
      have h2 : α k * (c * (t₀ - t)) < c * (t₀ - α k * t) := by
        have hdiff : c * (t₀ - α k * t) - α k * (c * (t₀ - t)) = c * t₀ * (1 - α k) := by ring
        have hpos : 0 < c * t₀ * (1 - α k) := mul_pos (mul_pos hc ht₀) (sub_pos.mpr (hα_lt k))
        linarith
      exact lt_of_le_of_lt h1 h2
    exact hu_zero_open (α k * t) htk_mem (x₀ + α k • (x - x₀)) hxk_mem
  have hseq_tendsto : Tendsto seq atTop (𝓝[univ ×ˢ Ici 0] (x, t)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k => ⟨mem_univ _, mul_nonneg (hα_pos k).le ht.1⟩⟩
    have hx_lim : Tendsto (fun k => x₀ + α k • (x - x₀)) atTop (𝓝 x) := by
      have h := (tendsto_const_nhds (x := x₀)).add
        (hα_tendsto.smul (tendsto_const_nhds (x := x - x₀)))
      simpa using h
    have ht_lim : Tendsto (fun k => α k * t) atTop (𝓝 t) := by
      simpa using hα_tendsto.mul (tendsto_const_nhds (x := t))
    exact hx_lim.prodMk_nhds ht_lim
  have hu_lim : Tendsto (fun k => u (seq k)) atTop (𝓝 (u (x, t))) :=
    (hu.continuousOn (x, t) ⟨mem_univ x, ht.1⟩).tendsto.comp hseq_tendsto
  have h0_lim : Tendsto (fun k => u (seq k)) atTop (𝓝 0) := by
    simp [hseq_zero]
  exact tendsto_nhds_unique hu_lim h0_lim

end MathlibExt.Analysis.PDE.WaveFiniteSpeedWanted
