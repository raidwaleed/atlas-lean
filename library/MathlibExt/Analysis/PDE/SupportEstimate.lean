/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
import MathlibExt.Probability.Distributions.GaussianL2Limit
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-!
# A small-support inequality on inward patches

For displacements `v` in a common set `V`, compare a test function at `x` and `x + v`
by integrating its derivative along the segment. Integrate over `x` on a measurable
subset `A` of the patch and over `v` in `V`, in opposite orders for the two terms.
The resulting inequality passes to graph limits on the original domain: the approximating
functions need not be supported in `A`.
-/

namespace MathlibExt.Analysis.PDE.SupportEstimate

open Set Filter MeasureTheory Topology
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

variable {d : ℕ} {Ω A V : Set (E d)} {R : ℝ}

private theorem along_segment {φ : E d → ℝ} (hφ : IsTestFunctionOn univ φ)
    (x v : E d) (hv : ‖v‖ ≤ R) :
    (φ x - φ (x + v)) ^ 2 ≤ R ^ 2 *
      ∫ s in Ioc (0 : ℝ) 1, ∑ i, partialDeriv i φ (x + s • v) ^ 2 := by
  let F (s : ℝ) := x + s • v
  let D (s : ℝ) := fderiv ℝ φ (F s) v
  let G (s : ℝ) := ∑ i, partialDeriv i φ (F s) ^ 2
  have hF : Continuous F := continuous_const.add (continuous_id.smul continuous_const)
  have hd := (hφ.1.continuous_fderiv (by simp)).comp hF
  have hD : Continuous D := hd.clm_apply continuous_const
  have hG : Continuous G := continuous_finsetSum _ fun i _ =>
    (hd.clm_apply (continuous_const (y := EuclideanSpace.single i 1))).pow 2
  have he (s : ℝ) : HasDerivAt (φ ∘ F) (D s) s := by
    have h := ((hasDerivAt_id' s).smul_const v).const_add x
    rw [one_smul] at h
    exact (hφ.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => he s) (hD.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at hFTC
  simp only [Function.comp_apply, F, one_smul, zero_smul, add_zero] at hFTC
  have hp (s) : D s ^ 2 ≤ R ^ 2 * G s := by
    have heq : D s = ∑ i, v i * partialDeriv i φ (F s) := by
      have h := congrArg (fderiv ℝ φ (F s)) ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v)
      simpa only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply, D, partialDeriv] using h.symm
    rw [heq]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
      (pow_le_pow_left₀ (norm_nonneg _) hv 2)
  let a := φ (x + v) - φ x
  have hi := hD.intervalIntegrable (μ := volume) 0 1
  have hj := hG.intervalIntegrable (μ := volume) 0 1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi hj
  have h := integral_mono (hi.const_mul (2*a))
    ((integrable_const (a^2)).add (hj.const_mul (R^2))) (fun s => by
      change 2*a*D s ≤ a^2 + R^2*G s
      nlinarith [hp s, sq_nonneg (a - D s)])
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (hj.const_mul _), integral_const_mul,
    integral_const_mul, setIntegral_const, Real.volume_real_Ioc, hFTC] at h
  norm_num [a, G] at h
  nlinarith

private theorem translate_le {F : E d → ℝ} (hF : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (ho : MeasurableSet Ω) (hΩ : Bornology.IsBounded Ω) (hA : MeasurableSet A)
    (v : E d) (hv : ∀ x ∈ A, x + v ∈ Ω) :
    (∫ x in A, F (x + v)) ≤ ∫ x in Ω, F x := by
  have hi : IntegrableOn F Ω := (hF.continuousOn.integrableOn_compact
    hΩ.isCompact_closure).mono_set subset_closure
  have hi' := (measurePreserving_add_right volume v).integrable_comp_of_integrable
    (hi.integrable_indicator ho)
  calc
    _ = ∫ x in A, Ω.indicator F (x + v) :=
      setIntegral_congr_fun hA fun x hx => (indicator_of_mem (hv x hx) F).symm
    _ ≤ ∫ x, Ω.indicator F (x + v) := setIntegral_le_integral hi'
      (Eventually.of_forall fun x => indicator_nonneg (fun y _ => hn y) _)
    _ = _ := by rw [integral_add_right_eq_self, integral_indicator ho]

private theorem smooth_patch (ho : MeasurableSet Ω) (hΩ : Bornology.IsBounded Ω)
    (hA : MeasurableSet A) (hsub : A ⊆ Ω) (hV : MeasurableSet V) (hR : ∀ v ∈ V, ‖v‖ ≤ R)
    (hin : ∀ x ∈ A, ∀ v ∈ V, ∀ s ∈ Ioc (0 : ℝ) 1, x + s • v ∈ Ω)
    {φ : E d → ℝ} (hφ : IsTestFunctionOn univ φ) :
    volume.real V * (∫ x in A, φ x ^ 2) ≤
      2 * volume.real V * R ^ 2 * (∑ i, ∫ x in Ω, partialDeriv i φ x ^ 2) +
      2 * volume.real A * (∫ x in Ω, φ x ^ 2) := by
  have hAb := hΩ.subset hsub
  have hVb := isBounded_iff_forall_norm_le.mpr ⟨R, hR⟩
  let : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr (hAb.measure_lt_top).ne
  let : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.mpr (hVb.measure_lt_top).ne
  let F x := φ x ^ 2
  let G x := ∑ i, partialDeriv i φ x ^ 2
  have hF : Continuous F := hφ.1.continuous.pow 2
  have hd (i) : Continuous (partialDeriv i φ) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hG : Continuous G := continuous_finsetSum _ fun i _ => (hd i).pow 2
  have he (i) : IntegrableOn (fun x => partialDeriv i φ x ^ 2) Ω :=
    (((hd i).pow 2).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have h₁ : Integrable (fun p : E d × E d => F (p.1 + p.2))
      ((volume.restrict A).prod (volume.restrict V)) := by
    rw [Measure.prod_restrict]
    exact ((hF.comp (continuous_fst.add continuous_snd)).continuousOn.integrableOn_compact
      (hAb.isCompact_closure.prod hVb.isCompact_closure)).mono_set
        (prod_mono subset_closure subset_closure)
  have h₂ : (∫ v in V, ∫ x in A, F (x + v)) ≤ volume.real A * (∫ x in Ω, F x) := by
    rw [← integral_integral_swap (f := fun x v => F (x + v)) h₁,
      ← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on h₁.integral_prod_left (integrable_const _) hA
    intro x hx
    simp_rw [add_comm x]
    apply translate_le hF (fun _ => sq_nonneg _) ho hΩ hV
    intro v hv
    simpa only [one_smul, add_comm] using hin x hx v hv 1 ⟨zero_lt_one, le_rfl⟩
  have h₃ (v) (hv : v ∈ V) : (∫ x in A, F x) ≤
      2 * R ^ 2 * (∫ x in Ω, G x) + 2 * ∫ x in A, F (x + v) := by
    let W (x : E d) (s : ℝ) := G (x + s • v)
    have hi : Integrable (Function.uncurry W)
        ((volume.restrict A).prod (volume.restrict (Ioc 0 1))) := by
      rw [Measure.prod_restrict]
      have hw : Continuous (Function.uncurry W) := hG.comp
        (continuous_fst.add (continuous_snd.smul continuous_const))
      exact (hw.continuousOn.integrableOn_compact
        (hAb.isCompact_closure.prod isCompact_Icc)).mono_set
        (prod_mono subset_closure Ioc_subset_Icc_self)
    have hm : (∫ x in A, ∫ s in Ioc (0 : ℝ) 1, W x s) ≤ ∫ x in Ω, G x := by
      rw [integral_integral_swap (f := W) hi]
      refine (setIntegral_mono_on hi.integral_prod_right (integrable_const (∫ x in Ω, G x))
        measurableSet_Ioc (fun s hs => translate_le hG (fun _ => Finset.sum_nonneg
          fun _ _ => sq_nonneg _) ho hΩ hA (s • v) (fun x hx => hin x hx v hv s hs))).trans ?_
      simp [Real.volume_real_Ioc]
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 2 * R ^ 2 by positivity)) _)
    rw [← integral_const_mul, ← integral_const_mul]
    have hs : Continuous (fun x => F (x + v)) := hF.comp (continuous_id.add continuous_const)
    have hshift : Integrable (fun x => F (x + v)) (volume.restrict A) :=
      (hs.continuousOn.integrableOn_compact hAb.isCompact_closure).mono_set subset_closure
    have hw : Integrable (fun x => ∫ s in Ioc (0 : ℝ) 1, W x s) (volume.restrict A) :=
      hi.integral_prod_left
    rw [← integral_add (hw.const_mul (2 * R ^ 2)) (hshift.const_mul 2)]
    refine integral_mono ((hF.continuousOn.integrableOn_compact hAb.isCompact_closure).mono_set
      subset_closure) ((hw.const_mul (2 * R ^ 2)).add (hshift.const_mul 2)) ?_
    intro x
    change φ x ^ 2 ≤ 2 * R ^ 2 * (∫ s in Ioc (0 : ℝ) 1, W x s) + 2 * φ (x + v) ^ 2
    have h := along_segment hφ x v (hR v hv)
    change _ ≤ R ^ 2 * ∫ s in Ioc (0 : ℝ) 1, W x s at h
    nlinarith [sq_nonneg (φ x - 2 * φ (x + v))]
  have h₄ := setIntegral_mono_on (integrable_const (∫ x in A, F x))
    ((integrable_const (2 * R ^ 2 * (∫ x in Ω, G x))).add
      (h₁.integral_prod_right.const_mul 2)) hV h₃
  simp only [Pi.add_apply] at h₄
  rw [integral_add (integrable_const _) (h₁.integral_prod_right.const_mul 2),
    integral_const_mul (2 : ℝ), setIntegral_const, setIntegral_const, smul_eq_mul,
    smul_eq_mul] at h₄
  have hg : (∫ x in Ω, G x) = ∑ i, ∫ x in Ω, partialDeriv i φ x ^ 2 :=
    integral_finsetSum _ fun i _ => he i
  rw [hg] at h₄
  unfold F at h₄ h₂
  linarith

/-- Let `A` be a measurable subset of a bounded measurable domain `Ω`. Suppose all segments
from `x ∈ A` with displacement in a measurable set `V` of vectors of norm at most `R` stay in
`Ω`. For simultaneous `L²(Ω)` limits `u, D` of compact smooth tests and their partials, the
squared `L²` norm on `A`, times the volume of `V`, is bounded by the global gradient and value
energies with factors `2 |V| R²` and `2 |A|` respectively. -/
public theorem patch_bound (ho : MeasurableSet Ω) (hΩ : Bornology.IsBounded Ω)
    (hA : MeasurableSet A) (hsub : A ⊆ Ω) (hV : MeasurableSet V) (hR : ∀ v ∈ V, ‖v‖ ≤ R)
    (hin : ∀ x ∈ A, ∀ v ∈ V, ∀ s ∈ Ioc (0 : ℝ) 1, x + s • v ∈ Ω)
    {u : E d → ℝ} {D : Fin d → E d → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω)) {φ : ℕ → E d → ℝ}
    (hφ : ∀ k, IsTestFunctionOn univ (φ k))
    (ha : Tendsto (fun k => eLpNorm (φ k - u) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (φ k) - D i) 2
      (volume.restrict Ω)) atTop (𝓝 0)) :
    volume.real V * (∫ x in A, u x ^ 2) ≤
      2 * volume.real V * R ^ 2 * (∑ i, ∫ x in Ω, D i x ^ 2) +
      2 * volume.real A * (∫ x in Ω, u x ^ 2) := by
  have hsq {S : Set (E d)} {a : ℕ → E d → ℝ} {b : E d → ℝ}
      (hs : S ⊆ Ω) (hm : ∀ k, MemLp (a k) 2 (volume.restrict Ω))
      (hb : MemLp b 2 (volume.restrict Ω))
      (ht : Tendsto (fun k => eLpNorm (a k - b) 2 (volume.restrict Ω)) atTop (𝓝 0)) :
      Tendsto (fun k => ∫ x in S, a k x ^ 2) atTop (𝓝 (∫ x in S, b x ^ 2)) := by
    have hl := Measure.restrict_mono_set volume hs
    have hlm := fun k => (hm k).mono_measure hl
    have ht' : Tendsto (fun k => eLpNorm (a k - b) 2 (volume.restrict S)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => bot_le) (fun k => eLpNorm_mono_measure _ hl)
    simp_rw [sq]
    exact ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm hlm hlm
      (hb.mono_measure hl) (hb.mono_measure hl) ht' ht'
  have hm (k) : MemLp (φ k) 2 (volume.restrict Ω) :=
    (hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2.1
  have hdφ (i k) : MemLp (partialDeriv i (φ k)) 2 (volume.restrict Ω) :=
    (((hφ k).1.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport ((hφ k).2.1.fderiv_apply ℝ _)
  have hG := tendsto_finsetSum Finset.univ fun i _ => hsq Subset.rfl (hdφ i) (hD i) (hd i)
  exact le_of_tendsto_of_tendsto' ((hsq hsub hm hu ha).const_mul _)
    ((hG.const_mul _).add ((hsq Subset.rfl hm hu ha).const_mul _))
    (fun k => smooth_patch ho hΩ hA hsub hV hR hin (hφ k))

end MathlibExt.Analysis.PDE.SupportEstimate
