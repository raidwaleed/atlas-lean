/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.TFAE

/-!
# Gauge invariance of the source coupling and charge conservation

`source_coupling_gauge_invariance_tfae` shows that the coupling `∫ (-ρ φ + J · A)` of potentials
`(φ, A)` to given continuously differentiable sources `(ρ, J)` is unchanged by all gauge
transformations `(φ - ∂ₜχ, A + ∇χ)` with a smooth compactly supported `χ` if and only if the sources
satisfy the continuity equation `∂ₜρ + ∇ · J = 0`.
-/

open MeasureTheory
open scoped ContDiff Gradient InnerProductSpace

namespace MathlibExt.Physics

/-- The space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The `i`-th unit vector of `ℝ³`. -/
private noncomputable abbrev unit (i : Fin 3) : ℝ³ := EuclideanSpace.single i 1

/-- The partial derivative in time, from the derivative on `ℝ × ℝ³`. -/
private theorem deriv_time {f : ℝ × ℝ³ → ℝ} {p : ℝ × ℝ³} (hf : DifferentiableAt ℝ f p) :
    deriv (fun t => f (t, p.2)) p.1 = fderiv ℝ f p (1, 0) :=
  (hf.hasFDerivAt.comp_hasDerivAt p.1
    (HasDerivAt.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2))).deriv

/-- The derivative in space, from the derivative on `ℝ × ℝ³`. -/
private theorem fderiv_space {f : ℝ × ℝ³ → ℝ} {p : ℝ × ℝ³} (hf : DifferentiableAt ℝ f p)
    (v : ℝ³) : fderiv ℝ (fun x => f (p.1, x)) p.2 v = fderiv ℝ f p (0, v) := by
  have h := (hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  exact (DFunLike.congr_fun h v).trans rfl

/-- The product of a vector with the gradient in space, in components. -/
private theorem inner_gradient_space {f : ℝ × ℝ³ → ℝ} {p : ℝ × ℝ³} (hf : DifferentiableAt ℝ f p)
    (v : ℝ³) :
    ⟪v, ∇ (fun x => f (p.1, x)) p.2⟫_ℝ = ∑ i, v i * fderiv ℝ f p (0, unit i) := by
  rw [real_inner_comm, inner_gradient_left, fderiv_space hf]
  have hv : ((0 : ℝ), v) = ∑ i, v i • ((0 : ℝ), unit i) := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simpa [Prod.snd_sum] using h.symm
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- **Gauge invariance of the source coupling is equivalent to charge conservation.** Let
`ρ : ℝ × ℝ³ → ℝ` and `J : ℝ × ℝ³ → ℝ³` be continuously differentiable. For a set `K` of space-time
and potentials `φ`, `A` let `S K φ A = ∫_K (-ρ φ + J · A)`. For a function `χ` on space-time write
`∂ₜχ` for its partial derivative in time and `∇χ` for its gradient in space. The following are
equivalent:

1. for every smooth `χ` with compact support, every compact `K` that contains the support of `χ` and
   all continuous `φ` and `A`, `S K (φ - ∂ₜχ) (A + ∇χ) = S K φ A`;
2. `∫ (ρ ∂ₜχ + J · ∇χ) = 0` over all of space-time for every smooth `χ` with compact support;
3. `∂ₜρ + ∑ i, ∂ᵢ Jᵢ = 0` at every point, the continuity equation.

The support of `χ` is the closure of the set where `χ` is not `0`. The statement is about the
coupling term alone and makes no claim about the action of the electromagnetic field.

Source: derived here. For the ingredients see D. Tong, *Lectures on Electromagnetism*, University of
Cambridge, https://www.damtp.cam.ac.uk/user/tong/em/em4.pdf, the continuity equation (5.10) and the
gauge transformations (5.12)–(5.13). -/
public theorem source_coupling_gauge_invariance_tfae {ρ : ℝ × ℝ³ → ℝ} {J : ℝ × ℝ³ → ℝ³}
    (hρ : ContDiff ℝ 1 ρ) (hJ : ContDiff ℝ 1 J) :
    let S : Set (ℝ × ℝ³) → (ℝ × ℝ³ → ℝ) → (ℝ × ℝ³ → ℝ³) → ℝ := fun K φ A =>
      ∫ p in K, (-(ρ p * φ p) + ⟪J p, A p⟫_ℝ)
    let dt : (ℝ × ℝ³ → ℝ) → ℝ × ℝ³ → ℝ := fun χ p => deriv (fun t => χ (t, p.2)) p.1
    let grad : (ℝ × ℝ³ → ℝ) → ℝ × ℝ³ → ℝ³ := fun χ p => ∇ (fun x => χ (p.1, x)) p.2
    List.TFAE [
      ∀ χ : ℝ × ℝ³ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
        ∀ K : Set (ℝ × ℝ³), IsCompact K → tsupport χ ⊆ K →
          ∀ (φ : ℝ × ℝ³ → ℝ) (A : ℝ × ℝ³ → ℝ³), Continuous φ → Continuous A →
            S K (fun p => φ p - dt χ p) (fun p => A p + grad χ p) = S K φ A,
      ∀ χ : ℝ × ℝ³ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
        ∫ p, (ρ p * dt χ p + ⟪J p, grad χ p⟫_ℝ) = 0,
      ∀ p : ℝ × ℝ³, dt ρ p +
        ∑ i, fderiv ℝ (fun x => J (p.1, x) i) p.2 (EuclideanSpace.single i 1) = 0] := by
  intro S dt grad
  have : (volume : Measure (ℝ × ℝ³)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ³)).IsAddHaarMeasure
  have hJi (i : Fin 3) : ContDiff ℝ 1 fun p => J p i := (contDiff_euclidean.mp hJ) i
  -- The first variation of the coupling, with derivatives on `ℝ × ℝ³`.
  have hvar {χ : ℝ × ℝ³ → ℝ} (hχ : ContDiff ℝ ∞ χ) (p : ℝ × ℝ³) :
      ρ p * dt χ p + ⟪J p, grad χ p⟫_ℝ =
        ρ p * fderiv ℝ χ p (1, 0) + ∑ i, J p i * fderiv ℝ χ p (0, unit i) := by
    have hd : DifferentiableAt ℝ χ p := hχ.differentiable (by simp) p
    rw [show dt χ p = _ from deriv_time hd,
      show ⟪J p, grad χ p⟫_ℝ = _ from inner_gradient_space hd _]
  have hcont {f : ℝ × ℝ³ → ℝ} (hf : ContDiff ℝ 1 f) (v : ℝ × ℝ³) :
      Continuous fun p => fderiv ℝ f p v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hvarCont {χ : ℝ × ℝ³ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
      Continuous fun p => ρ p * dt χ p + ⟪J p, grad χ p⟫_ℝ := by
    have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
    simp only [hvar hχ]
    exact (hρ.continuous.mul (hcont hχ1 _)).add
      (continuous_finsetSum _ fun i _ => (hJi i).continuous.mul (hcont hχ1 _))
  have hvarZero {χ : ℝ × ℝ³ → ℝ} (hχ : ContDiff ℝ ∞ χ) (p : ℝ × ℝ³) (hp : p ∉ tsupport χ) :
      ρ p * dt χ p + ⟪J p, grad χ p⟫_ℝ = 0 := by
    rw [hvar hχ, fderiv_of_notMem_tsupport ℝ hp]
    simp
  -- Integration by parts.
  have hparts {f χ : ℝ × ℝ³ → ℝ} (hf : ContDiff ℝ 1 f) (hχ : ContDiff ℝ ∞ χ)
      (hc : HasCompactSupport χ) (v : ℝ × ℝ³) :
      Integrable (fun p => f p * fderiv ℝ χ p v) ∧ Integrable (fun p => χ p * fderiv ℝ f p v) ∧
        ∫ p, f p * fderiv ℝ χ p v = -∫ p, χ p * fderiv ℝ f p v := by
    have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
    have h1 : Integrable fun p => f p * fderiv ℝ χ p v :=
      (hf.continuous.mul (hcont hχ1 v)).integrable_of_hasCompactSupport
        ((hc.fderiv_apply ℝ v).mul_left)
    have h2 : Integrable fun p => fderiv ℝ f p v * χ p :=
      ((hcont hf v).mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left
    have h3 : Integrable fun p => f p * χ p :=
      (hf.continuous.mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left
    refine ⟨h1, by simpa only [mul_comm] using h2, ?_⟩
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
      (fun p _ => hf.differentiable one_ne_zero p) (fun p _ => hχ1.differentiable one_ne_zero p)]
    simp only [mul_comm]
  let cont : ℝ × ℝ³ → ℝ := fun p =>
    fderiv ℝ ρ p (1, 0) + ∑ i, fderiv ℝ (fun q => J q i) p (0, unit i)
  have hcontEq (p : ℝ × ℝ³) : dt ρ p +
      ∑ i, fderiv ℝ (fun x => J (p.1, x) i) p.2 (EuclideanSpace.single i 1) = cont p := by
    rw [show dt ρ p = _ from deriv_time (hρ.differentiable one_ne_zero p)]
    exact congrArg _ (Finset.sum_congr rfl fun i _ =>
      fderiv_space (f := fun q => J q i) ((hJi i).differentiable one_ne_zero p) _)
  have hcontCont : Continuous cont :=
    (hcont hρ _).add (continuous_finsetSum _ fun i _ => hcont (hJi i) _)
  have hweak {χ : ℝ × ℝ³ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
      ∫ p, (ρ p * dt χ p + ⟪J p, grad χ p⟫_ℝ) = -∫ p, χ p * cont p := by
    simp only [hvar hχ, cont, mul_add, Finset.mul_sum]
    rw [integral_add (hparts hρ hχ hc _).1
        (integrable_finsetSum _ fun i _ => (hparts (hJi i) hχ hc _).1),
      integral_add (hparts hρ hχ hc _).2.1
        (integrable_finsetSum _ fun i _ => (hparts (hJi i) hχ hc _).2.1),
      integral_finsetSum _ fun i _ => (hparts (hJi i) hχ hc _).1,
      integral_finsetSum _ fun i _ => (hparts (hJi i) hχ hc _).2.1,
      (hparts hρ hχ hc _).2.2, Finset.sum_congr rfl fun i _ => (hparts (hJi i) hχ hc _).2.2,
      Finset.sum_neg_distrib, neg_add]
  have hset {χ : ℝ × ℝ³ → ℝ} (hχ : ContDiff ℝ ∞ χ) {K : Set (ℝ × ℝ³)} (hK : tsupport χ ⊆ K) :
      ∫ p in K, (ρ p * dt χ p + ⟪J p, grad χ p⟫_ℝ) = ∫ p, (ρ p * dt χ p + ⟪J p, grad χ p⟫_ℝ) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => hvarZero hχ p fun h => hp (hK h)
  tfae_have 1 → 2 := by
    intro h χ hχ hc
    have h0 := h χ hχ hc (tsupport χ) hc subset_rfl (fun _ => 0) (fun _ => 0) continuous_const
      continuous_const
    simp only [S, zero_sub, zero_add, mul_neg, neg_neg, mul_zero, neg_zero, inner_zero_right,
      add_zero, integral_zero] at h0
    rwa [hset hχ subset_rfl] at h0
  tfae_have 2 → 1 := by
    intro h χ hχ hc K hK hsub φ A hφ hA
    have h1 : IntegrableOn (fun p => -(ρ p * φ p) + ⟪J p, A p⟫_ℝ) K :=
      ((hρ.continuous.mul hφ).neg.add (hJ.continuous.inner hA)).continuousOn.integrableOn_compact hK
    have h2 : IntegrableOn (fun p => ρ p * dt χ p + ⟪J p, grad χ p⟫_ℝ) K :=
      (hvarCont hχ).continuousOn.integrableOn_compact hK
    have h3 := integral_add h1 h2
    rw [hset hχ hsub, h χ hχ hc, add_zero] at h3
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)) h3
    simp only [inner_add_right]
    ring
  tfae_have 3 → 2 := by
    intro h χ hχ hc
    rw [hweak hχ hc]
    simp only [← hcontEq, h, mul_zero, integral_zero, neg_zero]
  tfae_have 2 → 3 := by
    intro h p
    rw [hcontEq]
    have hae : cont =ᵐ[volume] fun _ => 0 :=
      ae_eq_zero_of_integral_contDiff_smul_eq_zero hcontCont.locallyIntegrable fun χ hχ hc => by
        simpa only [smul_eq_mul, hweak hχ hc, neg_eq_zero] using h χ hχ hc
    exact congrFun ((hcontCont.ae_eq_iff_eq volume continuous_const).mp hae) p
  tfae_finish

end MathlibExt.Physics
