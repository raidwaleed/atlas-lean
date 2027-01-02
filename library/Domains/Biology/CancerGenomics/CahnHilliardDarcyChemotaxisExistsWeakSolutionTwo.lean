/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
import Domains.Biology.CancerGenomics.LactateDamageControl
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.UniformSpace.Ascoli
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity
import MathlibExt.Analysis.InnerProductSpace.WeakSequentialCompactness
import MathlibExt.Analysis.LocallyConvex.SchauderTychonoff
import MathlibExt.Analysis.PDE.DivergenceFormUniqueness
import MathlibExt.Analysis.PDE.InteriorH2Regularity
import MathlibExt.Analysis.PDE.WeakMollification

/-!
# Weak solutions of the Cahn–Hilliard–Darcy tumour model in two dimensions

This module proves the existence theorem of H. Garcke and K. F. Lam for the Cahn–Hilliard–Darcy
tumour model of `Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis` on a bounded domain of
`ℝ²` with `C³` boundary, with bounds that are uniform in the boundary constant `b ∈ (0, 1]` and
the chemotaxis coefficient `χ ∈ (0, χ₁]` (for admissible `χ₁ ≤ 1`), and also in the permeability
`K ∈ (0, 1]` when the mass source `Γ_v` vanishes.

## Main results

* `WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted.exists_weakSolution_two`:
  global weak solutions with the regularity (2.13) for all admissible exponents, and the bounds of
  the quantity (2.14).

## Structure of the proof

All other declarations are private.

* A defining function of the domain is glued from the local graphs, and the trace inequality is
  proved in the local graphs. The space `H¹(Ω)` is a Hilbert space with a trace, a compact embedding
  into `L²(Ω)` and a basis of Neumann eigenfunctions.
* `H²` regularity of the Neumann problem extends to right-hand sides in divergence form by the
  div-curl estimate for tangential fields. Applied to the tangential derivative of a solution it
  gives `H³` regularity.
* Sobolev inequalities follow from the Gagliardo–Nirenberg–Sobolev inequality for products with
  cutoff functions of the defining function, and the supremum bound from the cone condition.
* The Galerkin equations in the span of finitely many eigenfunctions are a Carathéodory system. A
  coercive energy estimate and Grönwall's inequality give global solutions and bounds that do not
  depend on the span.
* The coefficients of the Galerkin solutions are equicontinuous in time. With the bounds of the
  second derivatives of `φ` and of the gradient of `σ` this gives strong convergence of a
  subsequence, and the equations pass to the limit.
* Elliptic regularity at a fixed time bounds the norms of the limit by powers of a function in
  `L²(0, T)`, which gives the integrability in time for all admissible exponents.

## References

* H. Garcke and K. F. Lam, *Global weak solutions and asymptotic limits of a Cahn–Hilliard–Darcy
  system modelling tumour growth*, arXiv:1608.08758v2 (2016), https://arxiv.org/abs/1608.08758:
  Definition 2.1, Theorems 2.1–2.4, Sections 6 and 7.
-/

namespace WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted.NeumannToolkit

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl

/-! ### Function spaces and time slices -/

section Base

open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (apply4 contract)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)

variable {d : ℕ}

/-- The space `L²(Ω)`. -/
private noncomputable abbrev HO (D : C2Domain d) := Lp ℝ 2 (volume.restrict D.carrier)

/-- A smooth nondecreasing function, negative on `(-∞, 0)` and zero on `[0, ∞)`. -/
private noncomputable def negStep (r : ℝ) : ℝ := -Real.smoothTransition (-r)

/-- The Hilbert space `H¹(Ω)` with the inner product `∫ v w + ∇v · ∇w + ∫ tr v tr w dS` of a
boundary measure `S`: values `J`, weak derivatives `G`, traces `Tr`. -/
private structure VS (D : C2Domain d) (S : Measure (E d)) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] where
  J : V →L[ℝ] HO D
  G : Fin d → V →L[ℝ] HO D
  Tr : V →L[ℝ] Lp ℝ 2 S
  inner_eq : ∀ v w, ⟪v, w⟫ = ⟪J v, J w⟫ + ∑ i, ⟪G i v, G i w⟫ + ⟪Tr v, Tr w⟫
  compact : IsCompactOperator J
  denseRange : DenseRange J
  inj : Function.Injective J
  weak : ∀ v i, IsWeakPartialDerivOn D.carrier i (J v) (G i v)
  /-- test functions are elements of the space -/
  test : ∀ η : E d → ℝ, IsTestFunctionOn univ η → ∃ v, J v =ᵐ[volume.restrict D.carrier] η ∧
    (∀ i, G i v =ᵐ[volume.restrict D.carrier] partialDeriv i η) ∧ Tr v =ᵐ[S] η
  /-- test functions are dense -/
  dense : Dense {v | ∃ η : E d → ℝ, IsTestFunctionOn univ η ∧
    J v =ᵐ[volume.restrict D.carrier] η ∧
    (∀ i, G i v =ᵐ[volume.restrict D.carrier] partialDeriv i η) ∧ Tr v =ᵐ[S] η}
  /-- every weakly differentiable function is an element of the space -/
  full : ∀ (f : E d → ℝ) (g : Fin d → E d → ℝ), MemLp f 2 (volume.restrict D.carrier) →
    (∀ i, MemLp (g i) 2 (volume.restrict D.carrier)) →
    (∀ i, IsWeakPartialDerivOn D.carrier i f (g i)) →
    ∃ v, J v =ᵐ[volume.restrict D.carrier] f ∧ ∀ i, G i v =ᵐ[volume.restrict D.carrier] g i
  /-- composition with `negStep` is a monotone test -/
  pos : ∀ v, ∃ n, J n =ᵐ[volume.restrict D.carrier] (fun x => negStep (J v x)) ∧
    Tr n =ᵐ[S] (fun x => negStep (Tr v x)) ∧ 0 ≤ ⟪v, n⟫

/-- The slice `f(t, ·)` as an element of `L²(μ)`, zero when it is not square integrable. -/
private noncomputable def slc (μ : Measure (E d)) (f : ℝ → E d → ℝ) (t : ℝ) : Lp ℝ 2 μ :=
  open scoped Classical in if h : MemLp (f t) 2 μ then h.toLp (f t) else 0

private instance fin_dom (D : C2Domain d) : IsFiniteMeasure (volume.restrict D.carrier) :=
  ⟨by simpa using D.isBounded.measure_lt_top (μ := volume)⟩

end Base

/-! ### Functions on the cylinder and functions with values in `L²(Ω)` -/

section Transfer

private theorem hb_countable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] {b : ι → H} (hb : Orthonormal ℝ b) : Countable ι := by
  have h1 : ∀ i j, i ≠ j → Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have h2 : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hb.1 i, hb.1 j, hb.2 hij]; norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  have h3 : (univ : Set ι).Countable :=
    Set.PairwiseDisjoint.countable_of_isOpen (s := fun i => Metric.ball (b i) (1 / 2))
      (fun i _ j _ hij => h1 i j hij) (fun _ _ => Metric.isOpen_ball)
      (fun i _ => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  exact countable_univ_iff.1 h3

/-- Weak measurability implies strong measurability in a separable Hilbert space. -/
private theorem aesm_of_inner {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace α] {τ : Measure α}
    {F : α → H} (hF : ∀ h, AEStronglyMeasurable (fun t => ⟪h, F t⟫) τ) :
    AEStronglyMeasurable F τ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have := hb_countable b.orthonormal
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset w))
    (f := fun s t => ∑ i ∈ s, ⟪b i, F t⟫ • b i) (fun s => ?_) (ae_of_all _ fun t => ?_)
  · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hF _).smul_const _
  · have := b.hasSum_repr (F t)
    simp only [b.repr_apply_apply] at this
    exact this

variable {d : ℕ} {μ : Measure (E d)} {τ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure τ]

private instance sep_Lp (μ : Measure (E d)) [IsFiniteMeasure μ] :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  infer_instance

private theorem slc_ae {f : ℝ → E d → ℝ} (hf : MemLp (Function.uncurry f) 2 (τ.prod μ)) :
    ∀ᵐ t ∂τ, MemLp (f t) 2 μ ∧ slc μ f t =ᵐ[μ] f t := by
  have h1 := hf.integrable_sq.prod_right_ae
  filter_upwards [h1, hf.aestronglyMeasurable.prodMk_left] with t ht hm
  have h2 : MemLp (f t) 2 μ := (memLp_two_iff_integrable_sq hm).2 ht
  refine ⟨h2, ?_⟩
  rw [slc, dite_eq_left h2]
  exact h2.coeFn_toLp

private theorem slc_norm {f : ℝ → E d → ℝ} (hf : MemLp (Function.uncurry f) 2 (τ.prod μ)) :
    (fun t => ‖slc μ f t‖ ^ 2) =ᵐ[τ] fun t => ∫ x, f t x ^ 2 ∂μ := by
  filter_upwards [slc_ae hf] with t ht
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ht.2] with x hx
  simp [hx, pow_two]

private theorem slc_memLp {f : ℝ → E d → ℝ} (hf : MemLp (Function.uncurry f) 2 (τ.prod μ)) :
    MemLp (slc μ f) 2 τ ∧ (∀ᵐ t ∂τ, slc μ f t =ᵐ[μ] f t) ∧
      ∫ t, ‖slc μ f t‖ ^ 2 ∂τ = ∫ y, f y.1 y.2 ^ 2 ∂(τ.prod μ) := by
  have h1 : AEStronglyMeasurable (slc μ f) τ := by
    refine aesm_of_inner fun h => ?_
    have h2 : AEStronglyMeasurable (fun y : ℝ × E d => h y.2 * f y.1 y.2) (τ.prod μ) :=
      (Lp.aestronglyMeasurable h).comp_snd.mul hf.aestronglyMeasurable
    refine h2.integral_prod_right'.congr ?_
    filter_upwards [slc_ae hf] with t ht
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ht.2] with x hx
    simp [hx, mul_comm]
  refine ⟨?_, (slc_ae hf).mono fun t ht => ht.2, ?_⟩
  · rw [memLp_two_iff_integrable_sq_norm h1]
    exact hf.integrable_sq.integral_prod_left.congr (slc_norm hf).symm
  · rw [integral_congr_ae (slc_norm hf)]
    exact (integral_prod _ hf.integrable_sq).symm

private theorem exists_rep {F : ℝ → Lp ℝ 2 μ} (hF : MemLp F 2 τ) :
    ∃ f : ℝ → E d → ℝ, Measurable (Function.uncurry f) ∧
      MemLp (Function.uncurry f) 2 (τ.prod μ) ∧ ∀ᵐ t ∂τ, f t =ᵐ[μ] F t := by
  refine MemLp.induction (p := 2) (by simp) (motive := fun F : ℝ → Lp ℝ 2 μ =>
    ∃ f : ℝ → E d → ℝ, Measurable (Function.uncurry f) ∧
      MemLp (Function.uncurry f) 2 (τ.prod μ) ∧ ∀ᵐ t ∂τ, f t =ᵐ[μ] F t) ?_ ?_ ?_ ?_ hF
  · intro c s hs _
    have hm : Measurable (Function.uncurry
        fun (t : ℝ) (x : E d) => s.indicator (fun _ => c x) t) := by
      have : (Function.uncurry fun (t : ℝ) (x : E d) => s.indicator (fun _ => c x) t) =
          (s ×ˢ (univ : Set (E d))).indicator fun y => c y.2 := by
        ext ⟨t, x⟩
        by_cases h : t ∈ s <;> simp [h]
      rw [this]
      exact ((Lp.stronglyMeasurable c).measurable.comp measurable_snd).indicator
        (hs.prod MeasurableSet.univ)
    refine ⟨_, hm, ?_, ae_of_all _ fun t => ?_⟩
    · refine MemLp.of_le ((Lp.memLp c).comp_snd τ) hm.aestronglyMeasurable (ae_of_all _ ?_)
      rintro ⟨t, x⟩
      by_cases h : t ∈ s <;> simp [h]
    · by_cases h : t ∈ s
      · simp [h]
      · simp only [h, not_false_eq_true, indicator_of_notMem]
        exact (Lp.coeFn_zero ℝ 2 μ).symm
  · rintro F G - - - ⟨f, hf1, hf2, hf3⟩ ⟨g, hg1, hg2, hg3⟩
    refine ⟨fun t x => f t x + g t x, hf1.add hg1, hf2.add hg2, ?_⟩
    filter_upwards [hf3, hg3] with t h1 h2
    filter_upwards [h1, h2, Lp.coeFn_add (F t) (G t)] with x h3 h4 h5
    rw [Pi.add_apply, h5, Pi.add_apply, h3, h4]
  · refine IsSeqClosed.isClosed ?_
    intro G G₀ hG hlim
    choose f hf1 hf2 hf3 using hG
    have hs : ∀ n, slc μ (f n) =ᵐ[τ] G n := fun n => by
      filter_upwards [slc_ae (hf2 n), hf3 n] with t h1 h2
      exact Lp.ext (h1.2.trans h2)
    have hn : ∀ n m, ‖(hf2 n).toLp _ - (hf2 m).toLp _‖ = ‖G n - G m‖ := by
      intro n m
      have h0 : MemLp (Function.uncurry fun t x => f n t x - f m t x) 2 (τ.prod μ) :=
        (hf2 n).sub (hf2 m)
      have h1 := slc_memLp h0
      have h2 : slc μ (fun t x => f n t x - f m t x) =ᵐ[τ] fun t => G n t - G m t := by
        filter_upwards [slc_ae h0, hf3 n, hf3 m] with t h1 h2 h3
        refine Lp.ext (h1.2.trans ?_)
        filter_upwards [h2, h3, Lp.coeFn_sub (G n t) (G m t)] with x h4 h5 h6
        rw [h6, Pi.sub_apply, ← h4, ← h5]
      have h3 : ‖(hf2 n).toLp _ - (hf2 m).toLp _‖ ^ 2 = ‖G n - G m‖ ^ 2 := by
        rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          L2.inner_def, L2.inner_def]
        have h4 := h1.2.2
        calc _ = ∫ y, (f n y.1 y.2 - f m y.1 y.2) ^ 2 ∂(τ.prod μ) := by
              refine integral_congr_ae ?_
              filter_upwards [((hf2 n).sub (hf2 m)).coeFn_toLp] with y hy
              rw [hy]
              simp [pow_two, Function.uncurry]
          _ = _ := by
              rw [← h4]
              refine integral_congr_ae ?_
              filter_upwards [h2, Lp.coeFn_sub (G n) (G m)] with t h5 h6
              rw [h5, h6, real_inner_self_eq_norm_sq, Pi.sub_apply]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
    have hc : CauchySeq fun n => (hf2 n).toLp _ := by
      have := hlim.cauchySeq
      rw [Metric.cauchySeq_iff] at this ⊢
      simpa only [dist_eq_norm, hn] using this
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
    have hgm := (Lp.stronglyMeasurable g).measurable
    have hg2 : MemLp (Function.uncurry fun t x => g (t, x)) 2 (τ.prod μ) := Lp.memLp g
    refine ⟨fun t x => g (t, x), hgm, hg2, ?_⟩
    have h1 := slc_memLp hg2
    have h2 : (h1.1.toLp _ : Lp (Lp ℝ 2 μ) 2 τ) = G₀ := by
      refine tendsto_nhds_unique ?_ hlim
      rw [tendsto_iff_norm_sub_tendsto_zero] at hg ⊢
      refine hg.congr fun n => ?_
      have h0 : MemLp (Function.uncurry fun t x => f n t x - g (t, x)) 2 (τ.prod μ) :=
        (hf2 n).sub hg2
      have h3 := slc_memLp h0
      have h4 : slc μ (fun t x => f n t x - g (t, x)) =ᵐ[τ]
          fun t => G n t - slc μ (fun t x => g (t, x)) t := by
        filter_upwards [slc_ae h0, hf3 n, h1.2.1] with t h1 h2 h3
        refine Lp.ext (h1.2.trans ?_)
        filter_upwards [h2, h3, Lp.coeFn_sub (G n t) (slc μ (fun t x => g (t, x)) t)]
          with x h4 h5 h6
        rw [h6, Pi.sub_apply, ← h4, h5]
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      calc _ = ∫ y, (f n y.1 y.2 - g (y.1, y.2)) ^ 2 ∂(τ.prod μ) := by
            refine integral_congr_ae ?_
            filter_upwards [(hf2 n).coeFn_toLp, Lp.coeFn_sub ((hf2 n).toLp _) g] with y hy hy2
            rw [hy2, Pi.sub_apply, hy]
            simp [pow_two, Function.uncurry]
        _ = _ := by
            rw [← h3.2.2]
            refine integral_congr_ae ?_
            filter_upwards [h4, Lp.coeFn_sub (G n) (h1.1.toLp _), h1.1.coeFn_toLp] with t h5 h6 h7
            rw [h5, h6, real_inner_self_eq_norm_sq, Pi.sub_apply, h7]
    filter_upwards [h1.2.1, h1.1.coeFn_toLp] with t h3 h4
    rw [← h2, h4]
    exact h3.symm
  · rintro F G hFG - ⟨f, hf1, hf2, hf3⟩
    refine ⟨f, hf1, hf2, ?_⟩
    filter_upwards [hFG, hf3] with t h1 h2
    rw [← h1]; exact h2

end Transfer

/-! ### Duhamel's formula for scalar equations -/

section Scalar

private theorem sc_prod {f g : ℝ → ℝ} {T a b : ℝ} (hT : 0 ≤ T) (hf : IntegrableOn f (Ioc 0 T))
    (hg : IntegrableOn g (Ioc 0 T)) :
    ∫ t in Ioc 0 T, (f t * (b + ∫ s in Ioc 0 t, g s) + (a + ∫ s in Ioc 0 t, f s) * g t) =
      (a + ∫ s in Ioc 0 T, f s) * (b + ∫ s in Ioc 0 T, g s) - a * b := by
  have key : ∀ {h : ℝ → ℝ} (c : ℝ), IntegrableOn h (Ioc 0 T) →
      AbsolutelyContinuousOnInterval (fun t => c + ∫ s in (0 : ℝ)..t, h s) 0 T ∧
      ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (fun t => c + ∫ s in (0 : ℝ)..t, h s) (h t) t := by
    intro h c hh
    have hi : IntervalIntegrable h volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hh
    refine ⟨(isometry_add_left c).lipschitzWith.comp_absolutelyContinuousOnInterval
      (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc), ?_⟩
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht h1
    exact (ht h1 0 left_mem_uIcc).const_add c
  obtain ⟨hF, hF'⟩ := key a hf
  obtain ⟨hG, hG'⟩ := key b hg
  have h1 := hF.integral_deriv_mul_eq_sub hG
  simp only [intervalIntegral.integral_same, add_zero] at h1
  rw [← intervalIntegral.integral_of_le hT (f := f), ← intervalIntegral.integral_of_le hT (f := g),
    ← h1, intervalIntegral.integral_of_le hT]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [hF', hG'] with t h2 h3 ht
  have ht' : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨ht.1.le, ht.2⟩
  rw [(h2 ht').deriv, (h3 ht').deriv, intervalIntegral.integral_of_le ht.1.le,
    intervalIntegral.integral_of_le ht.1.le]

end Scalar

/-! ### Eigenfunctions of a compact embedding -/

section Eigen

open scoped Topology ENNReal NNReal RealInnerProductSpace

/-- An orthonormal basis of eigenvectors for an injective compact symmetric operator. -/
private theorem ei_family {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    (hi : ∀ x, T x = 0 → x = 0) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ H) (θ : ι → ℝ), (∀ i, θ i ≠ 0) ∧
      ∀ i, T (b i) = θ i • b i := by
  let E : ℝ → Submodule ℝ H := fun μ => Module.End.eigenspace (T : Module.End ℝ H) μ
  have hE0 : E 0 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have := Module.End.mem_eigenspace_iff.1 hx
    exact hi x (by simpa using this)
  have hfd : ∀ μ, FiniteDimensional ℝ (E μ) := by
    intro μ
    by_cases hμ : μ = 0
    · rw [hμ, hE0]; infer_instance
    · exact ContinuousLinearMap.finite_dimensional_eigenspace hc μ hμ
  have hO := hs.orthogonalFamily_eigenspaces
  let bE : ∀ μ, OrthonormalBasis (Fin (Module.finrank ℝ (E μ))) ℝ (E μ) := fun μ =>
    stdOrthonormalBasis ℝ (E μ)
  have hon : Orthonormal ℝ fun a : Σ μ, Fin (Module.finrank ℝ (E μ)) => (bE a.1 a.2 : H) :=
    hO.orthonormal_sigma_orthonormal (v_family := fun μ => bE μ) fun μ => (bE μ).orthonormal
  have hbot : (Submodule.span ℝ (range fun a : Σ μ, Fin (Module.finrank ℝ (E μ)) =>
      (bE a.1 a.2 : H)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h1 : x ∈ (⨆ μ, E μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ
      rw [Submodule.mem_orthogonal]
      intro y hy
      have h2 := (bE μ).sum_repr ⟨y, hy⟩
      have h3 : y = ∑ j, (bE μ).repr ⟨y, hy⟩ j • (bE μ j : H) := by
        have := congrArg (Subtype.val) h2
        simpa using this.symm
      rw [h3, sum_inner]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_left, (Submodule.mem_orthogonal _ _).1 hx _
        (Submodule.subset_span ⟨⟨μ, j⟩, rfl⟩), mul_zero]
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at h1
    exact (Submodule.mem_bot ℝ).1 h1
  refine ⟨Σ μ, Fin (Module.finrank ℝ (E μ)), HilbertBasis.mkOfOrthogonalEqBot hon hbot,
    fun a => a.1, ?_, ?_⟩
  · rintro ⟨μ, j⟩ h0
    simp only at h0
    subst h0
    have hbot : ∀ z ∈ E 0, z = 0 := fun z hz => by
      rw [hE0] at hz; exact (Submodule.mem_bot ℝ).1 hz
    have h1 : bE 0 j = 0 := Subtype.ext (hbot _ (bE 0 j).2)
    have h2 := (bE 0).orthonormal.1 j
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  · rintro ⟨μ, j⟩
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact Module.End.mem_eigenspace_iff.1 (bE μ j).2

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Eigenfunctions `w i` of the form `⟪·, ·⟫` of `V` relative to `H`, with eigenvalues `lam i`:
`⟪w i, v⟫ = lam i ⟪e i, J v⟫`, `J (w i) = e i`. -/
private structure Eig (J : V →L[ℝ] H) where
  ι : Type
  countable : Countable ι
  e : HilbertBasis ι ℝ H
  w : ι → V
  lam : ι → ℝ
  lam_pos : ∀ i, 0 < lam i
  J_w : ∀ i, J (w i) = e i
  inner_w : ∀ i v, ⟪w i, v⟫ = lam i * ⟪e i, J v⟫
  finite : ∀ Λ, {i | lam i ≤ Λ}.Finite
  f : HilbertBasis ι ℝ V
  f_eq : ∀ i, f i = (√(lam i))⁻¹ • w i

private theorem exists_eig [TopologicalSpace.SeparableSpace H] (J : V →L[ℝ] H)
    (hc : IsCompactOperator J)
    (hd : DenseRange J) (hi : Function.Injective J) : Nonempty (Eig J) := by
  let K : H →L[ℝ] H := J ∘L J.adjoint
  have hK : ∀ x y, ⟪K x, y⟫ = ⟪J.adjoint x, J.adjoint y⟫ := fun x y =>
    (ContinuousLinearMap.adjoint_inner_right J _ _).symm
  have hKs : K.IsSymmetric := fun x y => by
    change ⟪K x, y⟫ = ⟪x, K y⟫
    rw [hK, real_inner_comm, ← hK, real_inner_comm]
  have hKi : ∀ x, K x = 0 → x = 0 := by
    intro x hx
    have h1 : J.adjoint x = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), ← hK, hx, inner_zero_left]
    have h2 : ∀ y, ⟪x, y⟫ = 0 := by
      intro y
      refine hd.induction_on (p := fun y => ⟪x, y⟫ = 0) y
        (isClosed_eq (by fun_prop) continuous_const) fun v => ?_
      rw [← ContinuousLinearMap.adjoint_inner_left, h1, inner_zero_left]
    exact inner_self_eq_zero.1 (h2 x)
  obtain ⟨ι, e, θ, hθ, hKe⟩ := ei_family K (hc.comp_clm _) hKs hKi
  have hcount : Countable ι := hb_countable e.orthonormal
  have hJJ : ∀ i, J (J.adjoint (e i)) = θ i • e i := hKe
  have hθpos : ∀ i, 0 < θ i := by
    intro i
    refine lt_of_le_of_ne ?_ (hθ i).symm
    have h1 := hK (e i) (e i)
    rw [hKe, inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h1
    simp only [conj_trivial, one_pow, mul_one] at h1
    rw [h1]; exact real_inner_self_nonneg
  let w : ι → V := fun i => (θ i)⁻¹ • J.adjoint (e i)
  have hw1 : ∀ i, J (w i) = e i := fun i => by
    simp only [w, map_smul, hJJ, smul_smul, inv_mul_cancel₀ (hθ i), one_smul]
  have hw2 : ∀ i v, ⟪w i, v⟫ = (θ i)⁻¹ * ⟪e i, J v⟫ := fun i v => by
    simp only [w, inner_smul_left, ContinuousLinearMap.adjoint_inner_left, conj_trivial]
  have hon : Orthonormal ℝ fun i => (√((θ i)⁻¹))⁻¹ • w i := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_smul_left, inner_smul_right, hw2, hw1,
      orthonormal_iff_ite.1 e.orthonormal i j]
    have h1 : 0 < √((θ i)⁻¹) := Real.sqrt_pos.2 (inv_pos.2 (hθpos i))
    split_ifs with h
    · subst h
      have h2 := Real.mul_self_sqrt (inv_pos.2 (hθpos i)).le
      simp only [conj_trivial, mul_one]
      generalize √((θ i)⁻¹) = r at h1 h2
      rw [← h2]
      field_simp
    · simp
  have hbot : (Submodule.span ℝ (range fun i => (√((θ i)⁻¹))⁻¹ • w i))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h1 : ∀ i, ⟪e i, J v⟫ = 0 := by
      intro i
      have h2 := (Submodule.mem_orthogonal _ _).1 hv _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [inner_smul_left, hw2] at h2
      have h3 : (√((θ i)⁻¹))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_pos.2 (inv_pos.2 (hθpos i))).ne'
      exact ((mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h3)).resolve_left
        (inv_ne_zero (hθ i)))
    have h2 : J v = 0 := by
      have h3 := e.hasSum_repr (J v)
      simp only [e.repr_apply_apply, h1, zero_smul] at h3
      exact h3.unique hasSum_zero
    exact hi (h2.trans (map_zero J).symm)
  refine ⟨⟨ι, hcount, e, w, fun i => (θ i)⁻¹, fun i => inv_pos.2 (hθpos i), hw1, hw2, ?_,
    HilbertBasis.mkOfOrthogonalEqBot hon hbot, fun i => by
      rw [HilbertBasis.coe_mkOfOrthogonalEqBot]⟩⟩
  intro Λ
  by_contra hinf
  have hinf' : {i | (θ i)⁻¹ ≤ Λ}.Infinite := hinf
  let a := hinf'.natEmbedding
  have hb : ∀ n, w (a n) ∈ Metric.closedBall (0 : V) (√Λ) := by
    intro n
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, hw2, hw1, real_inner_self_eq_norm_sq, e.orthonormal.1,
      one_pow, mul_one]
    exact (a n).2
  obtain ⟨x, -, φ, hφ, hx⟩ := (hc.isCompact_closure_image_closedBall (√Λ)).tendsto_subseq
    (x := fun n => J (w (a n))) fun n => subset_closure (mem_image_of_mem J (hb n))
  have h1 := hx.cauchySeq
  rw [Metric.cauchySeq_iff'] at h1
  obtain ⟨N, hN⟩ := h1 1 one_pos
  have h2 := hN (N + 1) (Nat.le_succ N)
  simp only [Function.comp_apply, hw1, dist_eq_norm] at h2
  have hne : (a (φ (N + 1)) : ι) ≠ a (φ N) := fun h =>
    (hφ (Nat.lt_succ_self N)).ne' (a.injective (Subtype.ext h))
  have h3 : ‖e (a (φ (N + 1))) - e (a (φ N))‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, e.orthonormal.1, e.orthonormal.1, e.orthonormal.2 hne]; norm_num
  nlinarith [norm_nonneg (e (a (φ (N + 1))) - e (a (φ N)))]

end Eigen

/-! ### The linear evolution equation in the eigenbasis -/

section Parabolic

open scoped Topology ENNReal NNReal RealInnerProductSpace

section HB

variable {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem hb_parseval (b : HilbertBasis ι ℝ K) (x : K) :
    HasSum (fun i => ⟪b i, x⟫ ^ 2) (‖x‖ ^ 2) := by
  have := b.hasSum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at this
  refine this.congr_fun fun i => ?_
  rw [pow_two, real_inner_comm x]

end HB

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : V →L[ℝ] H}

namespace Eig

private theorem inner_f (G : Eig J) (i : G.ι) (v : V) : ⟪G.f i, v⟫ = √(G.lam i) * ⟪G.e i, J v⟫ := by
  have h1 := Real.sqrt_pos.2 (G.lam_pos i)
  have h2 := Real.mul_self_sqrt (G.lam_pos i).le
  rw [G.f_eq, inner_smul_left, G.inner_w, conj_trivial]
  nth_rewrite 2 [← h2]
  field_simp

private theorem inner_f_sq (G : Eig J) (i : G.ι) (v : V) :
    ⟪G.f i, v⟫ ^ 2 = G.lam i * ⟪G.e i, J v⟫ ^ 2 := by
  rw [G.inner_f, mul_pow, Real.sq_sqrt (G.lam_pos i).le]

variable {m T : ℝ} {y₀ : H} {ℓ : ℝ → V}

private theorem split_le (G : Eig J) {Λ : ℝ} (hΛ : 0 < Λ) {F : Finset G.ι}
    (hF : ∀ i ∉ F, Λ < G.lam i)
    (v : V) : ‖J v‖ ^ 2 ≤ ∑ i ∈ F, ⟪G.e i, J v⟫ ^ 2 + Λ⁻¹ * ‖v‖ ^ 2 := by
  classical
  have h1 := hb_parseval G.e (J v)
  have h2 := (hb_parseval G.f v).mul_left Λ⁻¹
  have h3 : HasSum (fun i => if i ∈ F then ⟪G.e i, J v⟫ ^ 2 else 0)
      (∑ i ∈ F, ⟪G.e i, J v⟫ ^ 2) := by
    have h4 : HasSum (fun i => if i ∈ F then ⟪G.e i, J v⟫ ^ 2 else 0)
        (∑ i ∈ F, if i ∈ F then ⟪G.e i, J v⟫ ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by simp [hi]
    rwa [Finset.sum_congr rfl fun i hi => ite_eq_left hi] at h4
  refine hasSum_le (fun i => ?_) h1 (h3.add h2)
  simp only [G.inner_f_sq]
  have h4 := G.lam_pos i
  split_ifs with hi
  · have : 0 ≤ Λ⁻¹ * (G.lam i * ⟪G.e i, J v⟫ ^ 2) := by positivity
    linarith
  · rw [zero_add, ← mul_assoc]
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    rw [inv_mul_eq_div, one_le_div hΛ]
    exact (hF i hi).le

end Eig

end Parabolic

/-! ### Solutions as functions on the cylinder -/

section MildSolutions

open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)

variable {d : ℕ}

private theorem inner_toFun {μ : Measure (E d)} {y z : Lp ℝ 2 μ} {f g : E d → ℝ} (hf : y =ᵐ[μ] f)
    (hg : z =ᵐ[μ] g) : ⟪y, z⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x h1 h2
  simp [h1, h2, mul_comm]

variable {D : C2Domain d} {S : Measure (E d)} [IsFiniteMeasure S] {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

variable {T : ℝ}

private theorem eLp_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (√(∫ y, f y ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  congr 1
  simp [Real.sqrt_eq_rpow]

end MildSolutions

/-! ### Regularity of the Neumann problem at a fixed time -/

section Neumann

open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)

variable {d : ℕ} {D : C2Domain d}

private theorem tm_eq (T : ℝ) :
    (volume.restrict (Ioo 0 T) : Measure ℝ) = volume.restrict (Ioc 0 T) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc

private theorem test_memLp' {μ : Measure (E d)} [IsFiniteMeasureOnCompacts μ] {η : E d → ℝ}
    (hη : IsTestFunctionOn univ η) : MemLp η 2 μ :=
  hη.1.continuous.memLp_of_hasCompactSupport hη.2.1

private theorem test_partial_memLp {μ : Measure (E d)} [IsFiniteMeasure μ] {η : E d → ℝ}
    (hη : IsTestFunctionOn univ η) (i : Fin d) : MemLp (partialDeriv i η) 2 μ := by
  have h1 : Continuous (partialDeriv i η) :=
    (hη.1.continuous_fderiv (by simp)).clm_apply continuous_const
  refine h1.memLp_of_hasCompactSupport ?_
  exact (hη.2.1.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E d →L[ℝ] ℝ =>
    L (EuclideanSpace.single i 1)) (by simp)

private theorem test_univ {U : Set (E d)} {η : E d → ℝ} (hη : IsTestFunctionOn U η) :
    IsTestFunctionOn univ η := ⟨hη.1, hη.2.1, subset_univ _⟩

private theorem weak_congr {U : Set (E d)} {i : Fin d} {f f' g g' : E d → ℝ}
    (h : IsWeakPartialDerivOn U i f g) (hf : f =ᵐ[volume.restrict U] f')
    (hg : g =ᵐ[volume.restrict U] g') : IsWeakPartialDerivOn U i f' g' := by
  intro φ hφ
  rw [← integral_congr_ae (hf.mono fun x hx => by simp only [hx] :
      (fun x => f x * partialDeriv i φ x) =ᵐ[volume.restrict U] fun x => f' x * partialDeriv i φ x),
    ← integral_congr_ae (hg.mono fun x hx => by simp only [hx] :
      (fun x => g x * φ x) =ᵐ[volume.restrict U] fun x => g' x * φ x)]
  exact h φ hφ

private theorem weak_unique {U : Set (E d)} (hU : IsOpen U) {i : Fin d} {f g g' : E d → ℝ}
    (hg : MemLp g 2 (volume.restrict U)) (hg' : MemLp g' 2 (volume.restrict U))
    (h : IsWeakPartialDerivOn U i f g) (h' : IsWeakPartialDerivOn U i f g') :
    g =ᵐ[volume.restrict U] g' := by
  have h1 : ∀ᵐ x, x ∈ U → (g - g') x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) ?_ ?_
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hg.sub hg').locallyIntegrable (by norm_num))
    · intro φ hφ hφc hφs
      have h2 : IsTestFunctionOn U φ := ⟨hφ, hφc, hφs⟩
      have h3 := h φ h2
      have h4 := h' φ h2
      have h5 := test_memLp' (μ := volume.restrict U) (test_univ h2)
      have h6 : ∫ x in U, φ x • (g - g') x = 0 := by
        have h7 : ∀ x, φ x • (g - g') x = g x * φ x - g' x * φ x := fun x => by
          simp only [Pi.sub_apply, smul_eq_mul]; ring
        have h8 : Integrable (fun x => g x * φ x) (volume.restrict U) :=
          hg.integrable_mul h5
        have h9 : Integrable (fun x => g' x * φ x) (volume.restrict U) :=
          hg'.integrable_mul h5
        simp only [h7]
        rw [integral_sub h8 h9]
        linarith
      rw [← h6, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφs h), zero_smul]
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [h1] with x hx hxD
  exact sub_eq_zero.1 (hx hxD)

variable {S : Measure (E d)} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem lp_norm_sq {μ : Measure (E d)} {y : Lp ℝ 2 μ} {f : E d → ℝ} (h : y =ᵐ[μ] f) :
    ‖y‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toFun h h]
  simp only [pow_two]

variable [CompleteSpace V]

end Neumann

/-! ### Density of smooth functions in `H¹(Ω)` -/

section Density

open scoped Topology ENNReal NNReal ContDiff Convolution Manifold
open ContinuousLinearMap (lsmul)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn)
open MathlibExt.Analysis.PDE.WeakMollification

variable {d : ℕ}

private theorem dn_mixed (i : Fin d) (φ : E d → ℝ) : mixedDeriv
    (Pi.single i 1) φ = partialDeriv i φ := by
  classical
  obtain ⟨l₁, l₂, h⟩ := List.append_of_mem (List.mem_finRange i)
  have hn := List.nodup_finRange d
  rw [h, List.nodup_append] at hn
  have h1 : i ∉ l₁ := fun hi => hn.2.2 i hi i (by simp) rfl
  have h2 : i ∉ l₂ := (List.nodup_cons.1 hn.2.1).1
  have h3 : ∀ (l : List (Fin d)) (ψ : E d → ℝ), i ∉ l →
      l.foldr (fun j ψ => (partialDeriv j)^[(Pi.single i 1 : Fin d → ℕ) j] ψ) ψ = ψ := by
    intro l ψ hl
    induction l with
    | nil => rfl
    | cons j l ih =>
      have hj : j ≠ i := fun e => hl (by simp [e])
      rw [List.foldr_cons, ih fun hi => hl (List.mem_cons_of_mem _ hi), Pi.single_eq_of_ne hj]
      rfl
  rw [mixedDeriv, h, List.foldr_append, List.foldr_cons, h3 _ _ h2, Pi.single_eq_same, h3 _ _ h1]
  rfl

/-- The derivative of a mollified function whose kernel stays inside the open set. -/
private theorem dn_conv {U : Set (E d)} (hU : IsOpen U) {i : Fin d} {f g K : E d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hw : IsWeakPartialDerivOn U i f g) (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    (x : E d) (hs : tsupport (fun y => K (x - y)) ⊆ U) :
    partialDeriv i (U.indicator f ⋆[lsmul ℝ ℝ] K) x = (U.indicator g ⋆[lsmul ℝ ℝ] K) x := by
  have h1 : IsWeakDerivOn U (Pi.single i 1) f g := by
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num)),
      locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable (by norm_num)),
      fun ψ hψ => ?_⟩
    rw [dn_mixed, hw ψ hψ, Finset.sum_pi_single' i 1 Finset.univ]
    simp
  rw [← dn_mixed]
  exact smooth_weak_mollification hU (by norm_num) hf h1 hK hc x hs

/-- Near every point of the closure, the domain contains an inward cone of uniform height. -/
private theorem dn_cone (D : C2Domain d) {b : E d} (hb : b ∈ closure D.carrier) :
    ∃ r > (0 : ℝ), ∃ a : E d, ∃ δ > (0 : ℝ), ∃ τ > (0 : ℝ),
      ∀ x ∈ closure D.carrier, x ∈ Metric.ball b r →
        ∀ w ∈ Metric.ball a δ, ∀ t ∈ Ioc (0 : ℝ) τ, x + t • w ∈ D.carrier := by
  by_cases hbD : b ∈ D.carrier
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 D.isOpen b hbD
    refine ⟨r / 2, half_pos hr, 0, 1, one_pos, r / 2, half_pos hr, fun x _ hx w hw t ht => ?_⟩
    apply hball
    rw [mem_ball_iff_norm] at hx ⊢
    rw [mem_ball_zero_iff] at hw
    have h1 : ‖t • w‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_right ht.1.le hw.le).trans ht.2
    calc ‖x + t • w - b‖ = ‖(x - b) + t • w‖ := by congr 1; abel
      _ ≤ ‖x - b‖ + ‖t • w‖ := norm_add_le _ _
      _ < r := by linarith
  have hcl : ∀ x ∈ closure D.carrier, D.ρ x ≤ 0 := fun x hx => by
    refine closure_minimal (t := {x | D.ρ x ≤ 0}) ?_
      (isClosed_le D.contDiff_ρ.continuous continuous_const) hx
    rw [D.carrier_eq]
    exact fun y (hy : D.ρ y < 0) => (show D.ρ y ≤ 0 from hy.le)
  have hρ : D.ρ b = 0 := le_antisymm (hcl b hb) (not_lt.1 fun h => hbD (by
    rw [D.carrier_eq]; exact h))
  obtain ⟨a, ha⟩ : ∃ a, fderiv ℝ D.ρ b a < 0 := by
    by_contra! h
    refine D.fderiv_ne_zero b hρ (ContinuousLinearMap.ext fun a => le_antisymm ?_ (h a))
    have := h (-a)
    rw [map_neg] at this
    simpa using this
  have hopen : IsOpen {q : E d × E d | fderiv ℝ D.ρ q.1 q.2 < 0} :=
    isOpen_lt (((D.contDiff_ρ.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply
      continuous_snd) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (b, a) ha
  have hM : 0 < ‖a‖ + ε := by positivity
  refine ⟨ε / 2, half_pos hε, a, ε, hε, ε / 2 / (‖a‖ + ε), by positivity,
    fun x hx hxb w hw t ht => ?_⟩
  have hw' : ‖w‖ < ‖a‖ + ε := by
    have h1 := norm_add_le a (w - a)
    rw [add_sub_cancel] at h1
    exact h1.trans_lt (add_lt_add_right (mem_ball_iff_norm.1 hw) _)
  have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => D.ρ (x + s • w))
      (fderiv ℝ D.ρ (x + s • w) w) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => x + s • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x
    exact (D.contDiff_ρ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s h1
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => D.ρ (x + s • w)) _ ht.1
    (fun s _ => (hder s).continuousAt.continuousWithinAt) fun s _ => hder s
  have hneg : fderiv ℝ D.ρ (x + s • w) w < 0 := by
    refine hball (show (x + s • w, w) ∈ Metric.ball (b, a) ε from ?_)
    rw [← ball_prod_same]
    refine ⟨?_, hw⟩
    rw [mem_ball_iff_norm] at hxb ⊢
    have h1 : ‖s • w‖ ≤ ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1.le]
      calc s * ‖w‖ ≤ ε / 2 / (‖a‖ + ε) * (‖a‖ + ε) :=
            mul_le_mul (hs.2.le.trans ht.2) hw'.le (norm_nonneg _) (by positivity)
        _ = ε / 2 := div_mul_cancel₀ _ hM.ne'
    calc ‖x + s • w - b‖ = ‖(x - b) + s • w‖ := by congr 1; abel
      _ ≤ ‖x - b‖ + ‖s • w‖ := norm_add_le _ _
      _ < ε := by linarith
  rw [hslope, zero_smul, add_zero, sub_zero, div_neg_iff] at hneg
  have h2 : D.ρ (x + t • w) - D.ρ x < 0 := by
    rcases hneg with h | h
    · linarith [ht.1, h.2]
    · exact h.1
  rw [D.carrier_eq]
  exact (sub_neg.1 h2).trans_le (hcl x hx)

/-- Multiplication by a bounded function preserves convergence to zero in `L²`. -/
private theorem dn_bdd {ι : Type*} {l : Filter ι} {μ : Measure (E d)} {χ : E d → ℝ} {C : ℝ}
    (hχc : Continuous χ) (hχ : ∀ x, |χ x| ≤ C) {F : ι → E d → ℝ}
    (hFm : ∀ᶠ t in l, AEStronglyMeasurable (F t) μ)
    (hF : Tendsto (fun t => eLpNorm (F t) 2 μ) l (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => χ x * F t x) 2 μ) l (𝓝 0) := by
  have h1 : Tendsto (fun t => ENNReal.ofReal C * eLpNorm (F t) 2 μ) l (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hF (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal C)
    rwa [mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) (hFm.mono fun t ht => ?_)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hχc.aestronglyMeasurable.mul ht)
    (ae_of_all _ fun x => ?_) 2
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hχ x) (norm_nonneg _)

private theorem dn_sum {ι κ : Type*} {l : Filter ι} {μ : Measure (E d)} (s : Finset κ)
    {F : κ → ι → E d → ℝ} (hF : ∀ j ∈ s, Tendsto (fun t => eLpNorm (F j t) 2 μ) l (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => ∑ j ∈ s, F j t x) 2 μ) l (𝓝 0) := by
  have h1 := tendsto_finsetSum s hF
  rw [Finset.sum_const_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun t => ?_
  have h2 : (fun x => ∑ j ∈ s, F j t x) = ∑ j ∈ s, F j t := by
    funext x; rw [Finset.sum_apply]
  simp only
  rw [h2]
  exact eLpNorm_sum_le (by norm_num)

/-- **Density.** A weakly differentiable function on `Ω` and its weak derivatives are limits in
`L²(Ω)`, along a filter, of test functions and their derivatives. -/
private theorem dn_approx (D : C2Domain d) {f : E d → ℝ} {g : Fin d → E d → ℝ}
    (hf : MemLp f 2 (volume.restrict D.carrier))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict D.carrier))
    (hd : ∀ i, IsWeakPartialDerivOn D.carrier i f (g i)) :
    ∃ F : ℝ → E d → ℝ, (∀ᶠ t in 𝓝[>] (0 : ℝ), IsTestFunctionOn univ (F t)) ∧
      Tendsto (fun t => eLpNorm (fun x => F t x - f x) 2 (volume.restrict D.carrier))
        (𝓝[>] 0) (𝓝 0) ∧
      ∀ i, Tendsto (fun t => eLpNorm (fun x => partialDeriv i (F t) x - g i x) 2
        (volume.restrict D.carrier)) (𝓝[>] 0) (𝓝 0) := by
  classical
  have hO := D.isOpen
  choose r hr a δ hδ τ hτ hcone using fun b : closure D.carrier => dn_cone D b.2
  obtain ⟨J, hJ⟩ := D.isBounded.isCompact_closure.elim_finite_subcover
    (fun b : closure D.carrier => Metric.ball (b : E d) (r b)) (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E d) isClosed_closure
    (fun j : J => Metric.ball (j.1 : E d) (r j.1)) (fun _ => Metric.isOpen_ball) fun x hx => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hJ hx)
      obtain ⟨hjJ, hjx⟩ := mem_iUnion.1 hj
      exact mem_iUnion.2 ⟨⟨j, hjJ⟩, hjx⟩
  have hχt : ∀ j, IsTestFunctionOn univ (χ j) := fun j => ⟨(χ j).contMDiff.contDiff,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      ((hχ j).trans Metric.ball_subset_closedBall), subset_univ _⟩
  have hχ1 : ∀ x ∈ D.carrier, ∑ j, χ j x = 1 := fun x hx =>
    χ.sum_finsupport' x (subset_closure hx) (Finset.subset_univ _)
  choose ψ hψ1 hψ2 hψ3 hψ4 hψ5 using fun j : J => unit_mass_in_ball (a j.1) (hδ j.1)
  have hind : ∀ {q : E d → ℝ}, MemLp q 2 (volume.restrict D.carrier) →
      MemLp (D.carrier.indicator q) 2 := fun hq =>
    (memLp_indicator_iff_restrict hO.measurableSet.nullMeasurableSet).2 hq
  let M : (E d → ℝ) → J → ℝ → E d → ℝ := fun q j t =>
    D.carrier.indicator q ⋆[lsmul ℝ ℝ] inward_kernel (ψ j) t
  have hMs : ∀ {q : E d → ℝ}, MemLp q 2 (volume.restrict D.carrier) → ∀ j t, 0 < t →
      ContDiff ℝ ∞ (M q j t) := fun hq j t ht => by
    obtain ⟨k1, k2, -, -⟩ := inward_kernel_properties (hψ1 j) (hψ2 j) (hψ3 j) (hψ4 j) ht
    exact k2.contDiff_convolution_right _ ((hind hq).locallyIntegrable (by norm_num)) k1
  have hMlim : ∀ {q : E d → ℝ}, MemLp q 2 (volume.restrict D.carrier) → ∀ j,
      Tendsto (fun t => eLpNorm (fun x => M q j t x - q x) 2 (volume.restrict D.carrier))
        (𝓝[>] 0) (𝓝 0) := fun {q} hq j => by
    have h1 := smooth_tendsto (p := 2) (by norm_num) (by simp) (hind hq) (hψ1 j) (hψ2 j)
      (hψ3 j) (hψ4 j) (hψ5 j)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun t => ?_
    refine (eLpNorm_congr_ae ?_).trans_le
      (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := D.carrier)))
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    simp [M, hx]
  have hMm : ∀ {q : E d → ℝ}, MemLp q 2 (volume.restrict D.carrier) → ∀ j,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun x => M q j t x - q x)
        (volume.restrict D.carrier) := fun {q} hq j => by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hMs hq j t ht).continuous.aestronglyMeasurable.sub hq.aestronglyMeasurable
  have hχc : ∀ j i, Continuous (partialDeriv i (χ j)) := fun j i =>
    ((hχt j).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχb : ∀ j, ∃ C, ∀ x, |χ j x| ≤ C := fun j => by
    obtain ⟨C, hC⟩ := (hχt j).2.1.exists_bound_of_continuous (hχt j).1.continuous
    exact ⟨C, hC⟩
  have hχb' : ∀ j i, ∃ C, ∀ x, |partialDeriv i (χ j) x| ≤ C := fun j i => by
    obtain ⟨C, hC⟩ := ((hχt j).2.1.fderiv_apply ℝ
      (EuclideanSpace.single i 1)).exists_bound_of_continuous (hχc j i)
    exact ⟨C, hC⟩
  have hτ' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j : J, t ∈ Ioc 0 (τ j.1) := by
    rw [eventually_all]
    exact fun j => Ioc_mem_nhdsGT (hτ j.1)
  refine ⟨fun t x => ∑ j, χ j x * M f j t x, ?_, ?_, fun i => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨ContDiff.sum fun j _ => (hχt j).1.mul (hMs hf j t ht), ?_, subset_univ _⟩
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun j => (hχt j).2.1.isCompact) fun x hx => ?_
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact mem_iUnion.2 ⟨j, subset_tsupport _ (left_ne_zero_of_mul hj)⟩
  · have h1 := dn_sum (μ := volume.restrict D.carrier) Finset.univ
      fun j _ => dn_bdd (hχt j).1.continuous (hχb j).choose_spec (hMm hf j)
        (hMlim hf j)
    refine h1.congr fun t => eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hχ1 x hx, one_mul]
  · have h1 := dn_sum (μ := volume.restrict D.carrier) Finset.univ
      fun j _ => dn_bdd (hχc j i) (hχb' j i).choose_spec (hMm hf j) (hMlim hf j)
    have h2 := dn_sum (μ := volume.restrict D.carrier) Finset.univ
      fun j _ => dn_bdd (hχt j).1.continuous (hχb j).choose_spec (hMm (hg i) j)
        (hMlim (hg i) j)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hτ', self_mem_nhdsWithin] with t ht ht0
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_add_le (by norm_num))
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    have hdiff : ∀ j, partialDeriv i (fun x => χ j x * M f j t x) x =
        χ j x * M (g i) j t x + partialDeriv i (χ j) x * M f j t x := fun j => by
      have e1 := (hχt j).1.differentiable (by simp) x
      have e2 := (hMs hf j t ht0).differentiable (by simp) x
      have e3 : partialDeriv i (fun x => χ j x * M f j t x) x =
          χ j x * partialDeriv i (M f j t) x + partialDeriv i (χ j) x * M f j t x := by
        rw [partialDeriv, fderiv_fun_mul e1 e2]
        simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv]
        ring
      rw [e3]
      by_cases hxj : x ∈ Metric.ball (j.1 : E d) (r j.1)
      · obtain ⟨k1, k2, -, -⟩ := inward_kernel_properties (hψ1 j) (hψ2 j) (hψ3 j) (hψ4 j) ht0
        rw [dn_conv hO hf (hg i) (hd i) k1 k2 x (inward_kernel_supported (a := a j.1)
          (δ := δ j.1) ht0 (fun w hw => hcone j.1 x (subset_closure hx) hxj w hw t (ht j))
          (hψ5 j))]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hxj (hχ j h), zero_mul, zero_mul]
    have hsum0 : ∑ j, partialDeriv i (χ j) x = 0 := by
      have e1 : (fun y => ∑ j, χ j y) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [hO.mem_nhds hx] with y hy using hχ1 y hy
      have e2 := e1.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_fun_sum fun j _ => (hχt j).1.differentiable (by simp) x] at e2
      have e3 := congrArg (fun L : E d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) e2
      simpa [partialDeriv, sum_apply] using e3
    have hder : partialDeriv i (fun x => ∑ j, χ j x * M f j t x) x =
        ∑ j, partialDeriv i (fun x => χ j x * M f j t x) x := by
      have e1 : ∀ j ∈ Finset.univ, DifferentiableAt ℝ (fun x => χ j x * M f j t x) x :=
        fun j _ => ((hχt j).1.differentiable (by simp) x).mul
          ((hMs hf j t ht0).differentiable (by simp) x)
      rw [partialDeriv, fderiv_fun_sum e1]
      simp [partialDeriv]
    simp only [Pi.add_apply]
    rw [hder]
    simp only [hdiff, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hχ1 x hx, hsum0]
    ring

/-- Compactly supported weakly differentiable functions on `ℝᵈ` are limits of test functions
supported in a given neighbourhood of their support. -/
private theorem dn_compact {U : Set (E d)} (hU : IsOpen U) {v : E d → ℝ} {Dv : Fin d → E d → ℝ}
    (hv : MemLp v 2) (hDv : ∀ i, MemLp (Dv i) 2) (hc : HasCompactSupport v) (hs : tsupport v ⊆ U)
    (hw : ∀ i, IsWeakPartialDerivOn univ i v (Dv i)) :
    ∃ φ : ℕ → E d → ℝ, (∀ m, IsTestFunctionOn U (φ m)) ∧
      Tendsto (fun m => eLpNorm (φ m - v) 2 volume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun m => eLpNorm (partialDeriv i (φ m) - Dv i) 2 volume) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hsub⟩ := hc.isCompact.exists_cthickening_subset_open hU hs
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := unit_mass_in_ball (0 : E d) one_pos
  have hr : ∀ m : ℕ, 0 < δ * (1 / ((m : ℝ) + 1)) := fun m => by positivity
  have hr1 : ∀ m : ℕ, δ * (1 / ((m : ℝ) + 1)) ≤ δ := fun m =>
    mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).2 (by
      linarith [Nat.cast_nonneg (α := ℝ) m]))
  have hlim : Tendsto (fun m : ℕ => δ * (1 / ((m : ℝ) + 1))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hr⟩
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have happ : ∀ {q : E d → ℝ}, MemLp q 2 → Tendsto (fun m : ℕ => eLpNorm
      ((q ⋆[lsmul ℝ ℝ] inward_kernel ψ (δ * (1 / ((m : ℝ) + 1)))) - q) 2 volume) atTop (𝓝 0) :=
    fun hq => (smooth_tendsto (p := 2) (by norm_num) (by simp) hq p1 p2 p3 p4 p5).comp hlim
  have hk := fun m => inward_kernel_properties p1 p2 p3 p4 (hr m)
  refine ⟨fun m => v ⋆[lsmul ℝ ℝ] inward_kernel ψ (δ * (1 / ((m : ℝ) + 1))), fun m => ⟨?_, ?_, ?_⟩,
    happ hv, fun i => ?_⟩
  · exact (hk m).2.1.contDiff_convolution_right _ (hv.locallyIntegrable (by norm_num)) (hk m).1
  · exact hc.convolution _ (hk m).2.1
  · refine (closure_minimal ?_ Metric.isClosed_cthickening).trans hsub
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := support_convolution_subset (lsmul ℝ ℝ) hx
    refine Metric.mem_cthickening_of_dist_le _ y _ _ (subset_closure hy) ?_
    have h0 := inward_kernel_supported (x := (0 : E d)) (a := 0) (δ := 1)
      (D := Metric.ball 0 (δ * (1 / ((m : ℝ) + 1)))) (hr m) (fun w hw => by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [zero_add, norm_smul, Real.norm_of_nonneg (hr m).le]
        exact mul_lt_of_lt_one_right (hr m) hw) p5
    have h1 : -z ∈ Metric.ball (0 : E d) (δ * (1 / ((m : ℝ) + 1))) := by
      refine h0 (subset_tsupport _ ?_)
      rw [Function.mem_support, zero_sub, neg_neg]
      exact hz
    rw [mem_ball_zero_iff, norm_neg] at h1
    rw [dist_eq_norm, add_sub_cancel_left]
    exact h1.le.trans (hr1 m)
  · refine (happ (hDv i)).congr fun m => ?_
    congr 2
    funext x
    have h1 := dn_conv isOpen_univ (hv.mono_measure Measure.restrict_le_self)
      ((hDv i).mono_measure Measure.restrict_le_self) (hw i) (hk m).1 (hk m).2.1 x
      (subset_univ _)
    simpa only [indicator_univ] using h1.symm

end Density

/-! ### Weak limits -/

section Limits

open scoped Topology ENNReal NNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem inner_toLp {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp [h1, h2, mul_comm]

private theorem norm_toLp_sq {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]
  simp only [pow_two]

private theorem wk_sub_H {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {x : ℕ → H} {C : ℝ} (hC : ∀ n, ‖x n‖ ^ 2 ≤ C) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : H,
      ∀ y, Tendsto (fun n => ⟪x (φ n), y⟫) atTop (𝓝 ⟪z, y⟫) := by
  have hC0 : 0 ≤ C := (sq_nonneg _).trans (hC 0)
  have hpos : 0 < √C + 1 := by positivity
  obtain ⟨φ, hφ, z, -, hz⟩ :=
    WeakSequentialCompactness.exists_subseq_tendsto_inner
      (𝕜 := ℝ) (fun n => (√C + 1)⁻¹ • x n) fun n => by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_one₀ hpos]
        exact (Real.le_sqrt_of_sq_le (hC n)).trans (by linarith)
  refine ⟨φ, hφ, (√C + 1) • z, fun y => ?_⟩
  have h1 := (hz y).const_mul (√C + 1)
  rw [inner_smul_left, conj_trivial]
  refine h1.congr fun n => ?_
  rw [inner_smul_left, conj_trivial, mul_inv_cancel_left₀ hpos.ne']

/-- Bounded a.e. convergent factors times weakly convergent factors converge weakly. -/
private theorem ws_lim {A : ℕ → X → ℝ} {A₀ : X → ℝ} {χ : ℕ → X → ℝ} {χ₀ : X → ℝ} {M C : ℝ}
    (hA : ∀ n, AEStronglyMeasurable (A n) μ) (hA₀ : AEStronglyMeasurable A₀ μ)
    (hM : ∀ n, ∀ᵐ x ∂μ, |A n x| ≤ M) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 (A₀ x)))
    (hχ : ∀ n, MemLp (χ n) 2 μ) (hC : ∀ n, ∫ x, χ n x ^ 2 ∂μ ≤ C)
    (hw : ∀ k, MemLp k 2 μ →
      Tendsto (fun n => ∫ x, k x * χ n x ∂μ) atTop (𝓝 (∫ x, k x * χ₀ x ∂μ)))
    {k : X → ℝ} (hk : MemLp k 2 μ) :
    Tendsto (fun n => ∫ x, k x * (A n x * χ n x) ∂μ) atTop (𝓝 (∫ x, k x * (A₀ x * χ₀ x) ∂μ)) := by
  have hM' : ∀ᵐ x ∂μ, ∀ n, |A n x| ≤ M := ae_all_iff.2 hM
  have hM0 : ∀ᵐ x ∂μ, |A₀ x| ≤ M := by
    filter_upwards [hM', hlim] with x h1 h2
    exact le_of_tendsto' h2.abs h1
  have hmul : ∀ {B : X → ℝ}, AEStronglyMeasurable B μ → (∀ᵐ x ∂μ, |B x| ≤ M) →
      MemLp (fun x => k x * B x) 2 μ := fun hB hBM => by
    refine MemLp.of_le_mul (c := M) hk (hk.aestronglyMeasurable.mul hB) ?_
    filter_upwards [hBM] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have h1 : MemLp (fun x => k x * A₀ x) 2 μ := hmul hA₀ hM0
  have h2 : ∀ n, MemLp (fun x => k x * A n x) 2 μ := fun n => hmul (hA n) (hM n)
  have h3 := hw _ h1
  have h4 : Tendsto (fun n => ‖((h2 n).sub h1).toLp _‖ ^ 2) atTop (𝓝 0) := by
    simp only [norm_toLp_sq, Pi.sub_apply]
    have h5 : ∫ _, (0 : ℝ) ∂μ = 0 := integral_zero _ _
    rw [← h5]
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * M) ^ 2 * k x ^ 2)
      (fun n => ((h2 n).sub h1).integrable_sq.aestronglyMeasurable)
      (hk.integrable_sq.const_mul _) (fun n => ?_) ?_
    · filter_upwards [hM n, hM0] with x a1 a2
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_sub, mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
    · filter_upwards [hlim] with x hx
      have := ((hx.const_mul (k x)).sub_const (k x * A₀ x)).pow 2
      simpa using this
  have h5 : Tendsto (fun n => ‖((h2 n).sub h1).toLp _‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h4
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  have h6 : Tendsto (fun n => ∫ x, (k x * A n x - k x * A₀ x) * χ n x ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ‖((h2 n).sub h1).toLp _‖ * √C) (fun n => ?_)
      (by simpa using h5.mul_const (√C))
    have h7 := inner_toLp ((h2 n).sub h1) (hχ n)
    simp only [Pi.sub_apply] at h7
    rw [← h7]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact Real.le_sqrt_of_sq_le (by rw [norm_toLp_sq]; exact hC n)
  have h7 := h6.add h3
  rw [zero_add] at h7
  have h8 : ∫ x, k x * (A₀ x * χ₀ x) ∂μ = ∫ x, k x * A₀ x * χ₀ x ∂μ := by simp only [mul_assoc]
  rw [h8]
  refine h7.congr fun n => ?_
  have i1 : Integrable (fun x => (k x * A n x - k x * A₀ x) * χ n x) μ :=
    ((h2 n).sub h1).integrable_mul (hχ n)
  have i2 : Integrable (fun x => k x * A₀ x * χ n x) μ := h1.integrable_mul (hχ n)
  rw [← integral_add i1 i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  ring

private theorem ae_sub {f : ℕ → X → ℝ} {f₀ : X → ℝ}
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun n => f (φ n) x) atTop (𝓝 (f₀ x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by simp) h).exists_seq_tendsto_ae

variable {d : ℕ} {D : C2Domain d} {S : Measure (E d)} [IsFiniteMeasure S] {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {T : ℝ}

end Limits

/-! ### Integration by parts with the defining function -/

section Gmt

open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace Manifold
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)

variable {d : ℕ}

private theorem gmt_int {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (w : E d) :
    Integrable fun x => fderiv ℝ f x w :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ w)

private theorem gmt_zero {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (w : E d) :
    ∫ x, fderiv ℝ f x w = 0 := by
  have h1 : Integrable fun x => fderiv ℝ f x w := gmt_int hf hc w
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E d)))
    (f := fun _ => (1 : ℝ)) (g := f) (v := w) (by simp) (by simpa using h1)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa using this

private theorem gmt_c1 (D : C2Domain d) (w : E d) : ContDiff ℝ 1 fun x => fderiv ℝ D.ρ x w :=
  (D.contDiff_ρ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- The derivative of a product with a first derivative of the defining function. -/
private theorem gmt_mul (D : C2Domain d) {g : E d → ℝ} (hg : ContDiff ℝ 1 g) (v w x : E d) :
    fderiv ℝ (fun x => g x * fderiv ℝ D.ρ x v) x w =
      fderiv ℝ g x w * fderiv ℝ D.ρ x v + g x * fderiv ℝ (fderiv ℝ D.ρ) x w v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ D.ρ) x :=
    (D.contDiff_ρ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [fderiv_fun_mul (hg.differentiable one_ne_zero x)
    ((gmt_c1 D v).differentiable one_ne_zero x)]
  have h2 : fderiv ℝ (fun x => fderiv ℝ D.ρ x v) x w = fderiv ℝ (fderiv ℝ D.ρ) x w v := by
    rw [fderiv_clm_apply h1 (differentiableAt_const v)]
    simp
  simp only [add_apply, smul_apply, smul_eq_mul, h2]
  ring

private theorem gmt_symm (D : C2Domain d) (v w x : E d) :
    fderiv ℝ (fderiv ℝ D.ρ) x w v = fderiv ℝ (fderiv ℝ D.ρ) x v w :=
  (D.contDiff_ρ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) w v

/-- Fields tangential to the level sets of the defining function have no flux. -/
private theorem gmt_tan (D : C2Domain d) {g : E d → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (v w : E d) :
    ∫ x in D.carrier, (fderiv ℝ g x w * fderiv ℝ D.ρ x v - fderiv ℝ g x v * fderiv ℝ D.ρ x w) =
      0 := by
  let T : E d → ℝ := fun x => fderiv ℝ g x w * fderiv ℝ D.ρ x v - fderiv ℝ g x v * fderiv ℝ D.ρ x w
  have hρ1 : ContDiff ℝ 1 D.ρ := D.contDiff_ρ.of_le (by norm_num)
  have hTi : Integrable T := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        (gmt_c1 D v).continuous).sub (((hg.continuous_fderiv one_ne_zero).clm_apply
          continuous_const).mul (gmt_c1 D w).continuous)
    · exact ((hc.fderiv_apply ℝ w).mul_right).sub ((hc.fderiv_apply ℝ v).mul_right)
  let χ : ℕ → E d → ℝ := fun n x => Real.smoothTransition (-(n : ℝ) * D.ρ x)
  have hχ : ∀ n, ContDiff ℝ 1 (χ n) := fun n =>
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hρ1)
  have hzero : ∀ n, ∫ x, χ n x * T x = 0 := by
    intro n
    let G : E d → ℝ := fun x => χ n x * g x
    have hG : ContDiff ℝ 1 G := (hχ n).mul hg
    have hGc : HasCompactSupport G := hc.mul_left
    have hdG : ∀ x u, fderiv ℝ G x u = χ n x * fderiv ℝ g x u +
        g x * (deriv Real.smoothTransition (-(n : ℝ) * D.ρ x) * (-(n : ℝ) * fderiv ℝ D.ρ x u)) := by
      intro x u
      have h1 : HasFDerivAt (χ n) (deriv Real.smoothTransition (-(n : ℝ) * D.ρ x) •
          (-(n : ℝ) • fderiv ℝ D.ρ x)) x := by
        have h2 : HasFDerivAt (fun x => -(n : ℝ) * D.ρ x) (-(n : ℝ) • fderiv ℝ D.ρ x) x :=
          (hρ1.differentiable one_ne_zero x).hasFDerivAt.const_mul _
        exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
          _).hasDerivAt.comp_hasFDerivAt x h2
      rw [show fderiv ℝ G x = _ from (h1.mul
        (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
    have h1 := gmt_zero (hG.mul (gmt_c1 D v)) hGc.mul_right w
    have h2 := gmt_zero (hG.mul (gmt_c1 D w)) hGc.mul_right v
    have h3 := integral_sub (gmt_int (hG.mul (gmt_c1 D v)) hGc.mul_right w)
      (gmt_int (hG.mul (gmt_c1 D w)) hGc.mul_right v)
    rw [h1, h2, sub_zero] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [gmt_mul D hG, hdG, gmt_symm D v w x, T]
    ring
  have hlim : Tendsto (fun n => ∫ x, χ n x * T x) atTop (𝓝 (∫ x, D.carrier.indicator T x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖T x‖)
      (fun n => ((hχ n).continuous.aestronglyMeasurable).mul hTi.aestronglyMeasurable)
      hTi.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · by_cases hx : x ∈ D.carrier
      · rw [indicator_of_mem hx]
        have hneg : D.ρ x < 0 := by rw [D.carrier_eq] at hx; exact hx
        obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / -D.ρ x)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop n₀] with n hn
        have h1 : 1 ≤ -(n : ℝ) * D.ρ x := by
          have h2 : 1 / -D.ρ x < n := hn₀.trans_le (by exact_mod_cast hn)
          rw [div_lt_iff₀ (by linarith)] at h2
          linarith
        rw [show χ n x = 1 from Real.smoothTransition.one_of_one_le h1, one_mul]
      · rw [indicator_of_notMem hx]
        have hnn : 0 ≤ D.ρ x := by
          rw [D.carrier_eq] at hx
          exact not_lt.1 hx
        refine tendsto_const_nhds.congr fun n => ?_
        have h1 : -(n : ℝ) * D.ρ x ≤ 0 := by
          have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hnn
          linarith
        rw [show χ n x = 0 from Real.smoothTransition.zero_of_nonpos h1, zero_mul]
  simp only [hzero] at hlim
  rw [integral_indicator D.isOpen.measurableSet] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

end Gmt

/-! ### `H²` regularity of the Neumann problem -/

section H2

open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace Convolution
open ContinuousLinearMap (lsmul)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn IsWeakSolutionOn interior_H2_regularity)
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted
  (testFunction_partitionOfUnity)

variable {d : ℕ}

open Finset (card_univ sum_congr sum_nonneg mul_sum sum_mul sum_add_distrib single_le_sum
  sum_sub_distrib sum_neg_distrib sum_le_sum sum_const_zero sum_ite_eq' sum_const sum_eq_zero
  sum_ite_eq sum_eq_zero_iff_of_nonneg)

local notation "𝓜" D => volume.restrict (C2Domain.carrier D)
local notation "pD" => partialDeriv
local notation "C¹" => ContDiff ℝ 1
local notation "eS" => EuclideanSpace.single
local notation "isW" => IsWeakPartialDerivOn
local notation "isT" => IsTestFunctionOn
local notation "zS" => image_eq_zero_of_notMem_tsupport
local notation "iS" => integral_finsetSum
local notation "jS" => integrable_finsetSum
local notation "mL" => mul_le_mul_of_nonneg_left
local notation "mR" => mul_le_mul_of_nonneg_right
local notation "iC" => integral_congr_ae
local notation:max "Q3" d:max => (E d → ℝ) × (E d → ℝ) × (Fin d → E d → ℝ)
local notation "hCS" => HasCompactSupport

private theorem h2_ic {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (h : ∀ x, f x = g x) : ∫ x, f x ∂μ = ∫ x, g x ∂μ := iC (.of_forall h)

private theorem h2_restrict {U V : Set (E d)} {u g : E d → ℝ} {i : Fin d}
    (hw : isW U i u g) (hVU : V ⊆ U) : isW V i u g := by
  intro φ hφ
  have zeroD {x} (hx : x ∉ V) : pD i φ x = 0 := by
    have hz : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hφ.2.2 h))
    simp [partialDeriv, hz.fderiv_eq]
  have zeroφ {x} (hx : x ∉ V) : φ x = 0 := zS fun h => hx (hφ.2.2 h)
  have h := hw φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have hzero {S : Set (E d)} (hVS : V ⊆ S) : (∫ x in S, u x * pD i φ x) = ∫ x, u x * pD i φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => by
      rw [zeroD (fun hv => hx (hVS hv)), mul_zero]
  have hzero' {S : Set (E d)} (hVS : V ⊆ S) : (∫ x in S, g x * φ x) = ∫ x, g x * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => by
      rw [zeroφ (fun hv => hx (hVS hv)), mul_zero]
  rwa [hzero Set.Subset.rfl, hzero' Set.Subset.rfl, ← hzero hVU, ← hzero' hVU]

private theorem h2_pair {μ : Measure (E d)} {F v : E d → ℝ}
    {vₘ : ℕ → E d → ℝ} (hF : MemLp F 2 μ) (hv : MemLp v 2 μ) (hm : ∀ m, MemLp (vₘ m) 2 μ)
    (hlim : Tendsto (fun m => eLpNorm (vₘ m - v) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, F x * vₘ m x ∂μ) atTop (𝓝 (∫ x, F x * v x ∂μ)) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' vₘ hm v hv (fi := atTop)).mpr hlim
  have he {g : E d → ℝ} (hg : MemLp g 2 μ) := inner_toFun hF.coeFn_toLp hg.coeFn_toLp
  simpa only [he] using (tendsto_const_nhds (x := hF.toLp F)).inner (𝕜 := ℝ) h

private theorem h2_c1_weak {χ : E d → ℝ} (hχ : C¹ χ) (hc : hCS χ) (i : Fin d) :
    isW univ i χ (pD i χ) := by
  intro φ hφ
  have h1 : Continuous (pD i χ) := (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : Continuous (pD i φ) := (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  simp only [Measure.restrict_univ]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((h1.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    ((hχ.continuous.mul h2).integrable_of_hasCompactSupport hc.mul_right)
    ((hχ.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hχ.differentiable one_ne_zero x) (fun x _ => hφ.1.differentiable (by simp) x)

private theorem h2_c1_memLp {χ : E d → ℝ} (hχ : C¹ χ) (hc : hCS χ)
    (μ : Measure (E d)) [IsFiniteMeasureOnCompacts μ] :
    MemLp χ 2 μ ∧ ∀ i, MemLp (pD i χ) 2 μ :=
  ⟨hχ.continuous.memLp_of_hasCompactSupport hc, fun _ =>
    ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)⟩

private theorem h2_ca {U : Set (E d)} (hU : IsOpen U) {χ : E d → ℝ} (hχ : C¹ χ)
    (hc : hCS χ) (hs : tsupport χ ⊆ U) :
    ∃ φ : ℕ → E d → ℝ, (∀ m, isT U (φ m)) ∧
      Tendsto (fun m => eLpNorm (φ m - χ) 2 volume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun m => eLpNorm (pD i (φ m) - pD i χ) 2 volume) atTop (𝓝 0) :=
  dn_compact hU (h2_c1_memLp hχ hc volume).1 (h2_c1_memLp hχ hc volume).2 hc hs (h2_c1_weak hχ hc)

private theorem h2_tm {U : Set (E d)} {φ : E d → ℝ} (hφ : isT U φ)
    (μ : Measure (E d)) [IsFiniteMeasureOnCompacts μ] :
    MemLp φ 2 μ ∧ ∀ i, MemLp (pD i φ) 2 μ :=
  h2_c1_memLp (hφ.1.of_le (by simp)) hφ.2.1 μ

private theorem h2_rt {U : Set (E d)} {q : ℕ → E d → ℝ}
    (hh : Tendsto (fun m => eLpNorm (q m) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm (q m) 2 (volume.restrict U)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)

private theorem h2_c1_test {U : Set (E d)} (hU : IsOpen U) {f G : E d → ℝ} {j : Fin d}
    (hf : MemLp f 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
    (hw : isW U j f G) {χ : E d → ℝ} (hχ : C¹ χ)
    (hc : hCS χ) (hs : tsupport χ ⊆ U) :
    ∫ x in U, f x * pD j χ x = -∫ x in U, G x * χ x := by
  obtain ⟨φ, hφ, h1, h2⟩ := h2_ca hU hχ hc hs
  have hχm := h2_c1_memLp hχ hc (volume.restrict U)
  have l1 := h2_pair hf (hχm.2 j) (fun m => (h2_tm (hφ m) _).2 j) (h2_rt (h2 j))
  have l2 := (h2_pair hG hχm.1 (fun m => (h2_tm (hφ m) _).1) (h2_rt h1)).neg
  refine tendsto_nhds_unique l1 (l2.congr fun m => ?_)
  exact (hw _ (hφ m)).symm

private theorem h2_pd_test {U : Set (E d)} {η : E d → ℝ} (hη : isT U η) (i : Fin d) :
    isT U (pD i η) :=
  ⟨(hη.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hη.2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans hη.2.2⟩

private theorem h2_test_pd {η : E d → ℝ} (hη : isT univ η) (j k : Fin d) (x : E d) :
    pD j (pD k η) x = pD k (pD j η) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ η) x :=
    (hη.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h1 (a b : Fin d) : pD a (pD b η) x = fderiv ℝ (fderiv ℝ η) x (eS a 1) (eS b 1) := by
    change fderiv ℝ (fun y => fderiv ℝ η y (eS b 1)) x _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1, h1]
  exact (hη.1.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

private theorem h2_symm {U : Set (E d)} (hU : IsOpen U) {u : E d → ℝ} {g : Fin d → E d → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict U))
    (hw : ∀ i, isW U i u (g i)) (j k : Fin d) {χ : E d → ℝ}
    (hχ : C¹ χ) (hc : hCS χ) (hs : tsupport χ ⊆ U) :
    ∫ x in U, g k x * pD j χ x = ∫ x in U, g j x * pD k χ x := by
  obtain ⟨φ, hφ, h1, h2⟩ := h2_ca hU hχ hc hs
  have hχm := h2_c1_memLp hχ hc (volume.restrict U)
  have l1 := h2_pair (hg k) (hχm.2 j) (fun m => (h2_tm (hφ m) _).2 j) (h2_rt (h2 j))
  have l2 := h2_pair (hg j) (hχm.2 k) (fun m => (h2_tm (hφ m) _).2 k) (h2_rt (h2 k))
  refine tendsto_nhds_unique l1 (l2.congr fun m => ?_)
  have e1 := hw j _ (h2_pd_test (hφ m) k)
  have e2 := hw k _ (h2_pd_test (hφ m) j)
  simp only [h2_test_pd ⟨(hφ m).1, (hφ m).2.1, subset_univ _⟩ j k] at e1
  linarith

private theorem h2_iadd {μ : Measure (E d)} {F G : E d → ℝ} (hF : Integrable F μ)
    (hG : Integrable G μ) :
    Integrable (fun x => F x + G x) μ := hF.add hG

private theorem h2_isub {μ : Measure (E d)} {F G : E d → ℝ} (hF : Integrable F μ)
    (hG : Integrable G μ) :
    Integrable (fun x => F x - G x) μ := hF.sub hG

private theorem h2_madd {μ : Measure (E d)} {F G : E d → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    MemLp (fun x => F x + G x) 2 μ := hF.add hG

private theorem h2_cs_sum {ι : Type*} [Fintype ι] {F : ι → E d → ℝ} (hF : ∀ i, hCS (F i)) :
    hCS (fun x => ∑ i, F i x) := by
  refine HasCompactSupport.intro (isCompact_iUnion fun i => (hF i).isCompact) fun x hx => ?_
  exact sum_eq_zero fun i _ => zS fun h =>
    hx (mem_iUnion_of_mem i h)

private theorem h2_int {μ : Measure (E d)} {F G : E d → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun x => F x * G x) μ := hF.integrable_mul hG

private theorem h2_inner {m : Measure (E d)} {F : E d → ℝ} (hF : MemLp F 2 m) (q : Lp ℝ 2 m) :
    ⟪hF.toLp F, q⟫ = ∫ x, F x * q x ∂m :=
  inner_toFun hF.coeFn_toLp .rfl

private theorem h2_normsq {m : Measure (E d)} (q : Lp ℝ 2 m) : ‖q‖ ^ 2 = ∫ x, q x ^ 2 ∂m :=
  lp_norm_sq .rfl

private theorem h2_solve {a : E d → ℝ} (ha : Continuous a) {ε : ℝ} (hε : 0 < ε) (hlo : ∀ x, ε ≤ a x)
    (hhi : ∀ x, a x ≤ 1) {f : E d → ℝ} (hf : MemLp f 2 volume) :
    ∃ (u : E d → ℝ) (g : Fin d → E d → ℝ), MemLp u 2 volume ∧ (∀ i, MemLp (g i) 2 volume) ∧
      (∀ i, isW univ i u (g i)) ∧
      (∀ η : E d → ℝ, isT univ η →
        ∫ x, a x * (u x * η x + ∑ i, g i x * pD i η x) = ∫ x, a x * (f x * η x)) ∧
      ∫ x, a x * (u x ^ 2 + ∑ i, g i x ^ 2) ≤ ∫ x, a x * f x ^ 2 := by
  classical
  have ha0 (x : E d) : 0 < a x := hε.trans_le (hlo x)
  let m : Measure (E d) := volume.withDensity fun x => ENNReal.ofReal (a x)
  have ham : Measurable fun x => ENNReal.ofReal (a x) := ha.measurable.ennreal_ofReal
  have hm1 : m ≤ volume := by
    calc m ≤ volume.withDensity 1 := withDensity_mono (.of_forall fun x => by
          simpa using ENNReal.ofReal_le_ofReal (hhi x))
      _ = volume := withDensity_one
  have hm2 : volume ≤ ENNReal.ofReal ε⁻¹ • m := by
    calc (volume : Measure (E d)) = volume.withDensity 1 := withDensity_one.symm
      _ ≤ volume.withDensity (ENNReal.ofReal ε⁻¹ • fun x => ENNReal.ofReal (a x)) := by
          refine withDensity_mono (.of_forall fun x => ?_)
          rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 hε.le),
            Pi.one_apply, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hε).2 (by simpa using hlo x))
      _ = ENNReal.ofReal ε⁻¹ • m := withDensity_smul _ ham
  have hloc : IsLocallyFiniteMeasure m := Measure.isLocallyFiniteMeasure_of_le hm1
  have hint (F : E d → ℝ) : ∫ x, F x ∂m = ∫ x, a x * F x := by
    rw [integral_withDensity_eq_integral_toReal_smul ham (.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal (ha0 _).le]
  have hback {F : E d → ℝ} (hF : MemLp F 2 m) : MemLp F 2 volume :=
    hF.of_measure_le_smul ENNReal.ofReal_ne_top hm2
  have hdiv {F : E d → ℝ} (hF : Continuous F) (hc : hCS F) : MemLp (fun x => F x / a x) 2 m := by
    refine (hF.div ha fun x => (ha0 x).ne').memLp_of_hasCompactSupport ?_
    simp only [div_eq_mul_inv]
    exact hc.mul_right
  let T := {η : E d → ℝ // isT univ η}
  let Gr (η : T) : PiLp 2 (fun _ : Option (Fin d) => Lp ℝ 2 m) := WithLp.toLp 2 fun o =>
    o.elim ((h2_tm η.2 m).1.toLp _) fun i => ((h2_tm η.2 m).2 i).toLp _
  let K := (Submodule.span ℝ (range Gr)).topologicalClosure
  have hKc : IsClosed (K : Set (PiLp 2 (fun _ : Option (Fin d) => Lp ℝ 2 m))) :=
    Submodule.isClosed_topologicalClosure _
  have hKcomp : CompleteSpace K := hKc.completeSpace_coe
  let z : PiLp 2 (fun _ : Option (Fin d) => Lp ℝ 2 m) := WithLp.toLp 2 fun o =>
    o.elim ((hf.mono_measure hm1).toLp _) fun _ => 0
  let p := K.starProjection z
  have hpK : p ∈ K := K.starProjection_apply_mem z
  have hGrK (η : T) : Gr η ∈ K := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨η, rfl⟩)
  have horth (η : T) : ⟪Gr η, z⟫ = ⟪Gr η, p⟫ := by
    have h := K.starProjection_inner_eq_zero z _ (hGrK η)
    rw [inner_sub_left, sub_eq_zero] at h
    rw [real_inner_comm, h, real_inner_comm]
  have hpint (q : Lp ℝ 2 m) {F : E d → ℝ} (hF : MemLp F 2 m) :
      Integrable (fun x => q x * F x) m := (Lp.memLp q).integrable_mul hF
  have hweak : ∀ i, isW univ i (p none) (p (some i)) := by
    intro i ψ hψ
    have hψ1 := (hψ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := eS i (1 : ℝ)))
    have hA : MemLp (fun x => pD i ψ x / a x) 2 m := hdiv hψ1 (hψ.2.1.fderiv_apply ℝ _)
    have hB : MemLp (fun x => ψ x / a x) 2 m := hdiv hψ.1.continuous hψ.2.1
    have key (q : Lp ℝ 2 m) {χ : E d → ℝ} (hχ : MemLp (fun x => χ x / a x) 2 m) :
        ⟪hχ.toLp _, q⟫ = ∫ x, q x * χ x := by
      rw [h2_inner, hint]
      exact h2_ic fun x => by field_simp [(ha0 x).ne']
    have key' {F χ : E d → ℝ} (hF : MemLp F 2 m) (hχ : MemLp (fun x => χ x / a x) 2 m) :
        ⟪hχ.toLp _, hF.toLp F⟫ = ∫ x, F x * χ x := by
      rw [key]
      refine iC (Eventually.mono ((Measure.absolutelyContinuous_of_le_smul
        hm2).ae_le hF.coeFn_toLp) fun x hx => by simp only [hx])
    let ℓ : PiLp 2 (fun _ : Option (Fin d) => Lp ℝ 2 m) →L[ℝ] ℝ :=
      (innerSL ℝ (hA.toLp _)).comp (PiLp.proj 2 (fun _ : Option (Fin d) => Lp ℝ 2 m) none) +
        (innerSL ℝ (hB.toLp _)).comp (PiLp.proj 2 (fun _ : Option (Fin d) => Lp ℝ 2 m) (some i))
    have hle : K ≤ LinearMap.ker (ℓ : _ →ₗ[ℝ] ℝ) := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ℓ.isClosed_ker
      rintro _ ⟨η, rfl⟩
      have h3 := h2_c1_weak (η.2.1.of_le (by simp)) η.2.2.1 i ψ hψ
      simp only [Measure.restrict_univ] at h3
      change ⟪hA.toLp _, (h2_tm η.2 m).1.toLp _⟫ + ⟪hB.toLp _, ((h2_tm η.2 m).2 i).toLp _⟫ = 0
      rw [key', key', h3, neg_add_cancel]
    have hp : ⟪hA.toLp _, p none⟫ + ⟪hB.toLp _, p (some i)⟫ = 0 := hle hpK
    rw [key, key] at hp
    simp only [Measure.restrict_univ]
    linarith
  refine ⟨p none, fun i => p (some i), hback (Lp.memLp _), fun i => hback (Lp.memLp _), hweak,
    fun η hη => ?_, ?_⟩
  · have h := horth ⟨η, hη⟩
    have hη' := h2_tm hη m
    simp only [PiLp.inner_apply, Fintype.sum_option] at h
    have e0 : ⟪(Gr ⟨η, hη⟩) none, z none⟫ = ∫ x, a x * (f x * η x) := by
      change ⟪hη'.1.toLp _, z none⟫ = _
      rw [h2_inner, ← hint]
      refine iC ((hf.mono_measure hm1).coeFn_toLp.mono fun x hx => ?_)
      change η x * ((hf.mono_measure hm1).toLp f) x = _
      rw [hx, mul_comm]
    have e1 (i : Fin d) : ⟪(Gr ⟨η, hη⟩) (some i), z (some i)⟫ = 0 := by
      change ⟪_, (0 : Lp ℝ 2 m)⟫ = 0
      exact inner_zero_right _
    have e2 : ⟪(Gr ⟨η, hη⟩) none, p none⟫ = ∫ x, p none x * η x ∂m := by
      change ⟪hη'.1.toLp _, p none⟫ = _
      rw [h2_inner]
      simp only [mul_comm]
    have e3 (i : Fin d) : ⟪(Gr ⟨η, hη⟩) (some i), p (some i)⟫ =
        ∫ x, p (some i) x * pD i η x ∂m := by
      change ⟪(hη'.2 i).toLp _, p (some i)⟫ = _
      rw [h2_inner]
      simp only [mul_comm]
    simp only [e0, e1, e2, e3, sum_const_zero, add_zero] at h
    rw [h, ← hint, integral_add (hpint _ hη'.1) (jS _ fun i _ =>
      hpint _ (hη'.2 i)), iS _ fun i _ => hpint _ (hη'.2 i)]
  · have h : ‖p‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      gcongr
      exact K.norm_starProjection_apply_le z
    have hsq (q : Lp ℝ 2 m) : Integrable (fun x => q x ^ 2) m := (Lp.memLp q).integrable_sq
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_option, Fintype.sum_option] at h
    have e1 (i : Fin d) : ‖z (some i)‖ ^ 2 = 0 := by
      change ‖(0 : Lp ℝ 2 m)‖ ^ 2 = 0
      simp
    have e0 : ‖z none‖ ^ 2 = ∫ x, a x * f x ^ 2 := by
      rw [h2_normsq, ← hint]
      refine iC ((hf.mono_measure hm1).coeFn_toLp.mono fun x hx => ?_)
      change ((hf.mono_measure hm1).toLp f) x ^ 2 = _
      rw [hx]
    simp only [e0, e1, sum_const_zero, add_zero, h2_normsq] at h
    rwa [← hint, integral_add (hsq _) (jS _ fun i _ => hsq _), iS _ fun i _ => hsq _]

private theorem h2_pd_mul {f g : E d → ℝ} (hf : C¹ f) (hg : C¹ g) (i : Fin d)
    (x : E d) : pD i (fun y => f y * g y) x = pD i f x * g x + f x * pD i g x := by
  have h := ((hf.differentiable one_ne_zero x).hasFDerivAt.mul
    (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv
  change fderiv ℝ (f * g) x _ = _
  rw [h]
  simp only [partialDeriv, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem h2_pd_sum {ι : Type*} (s : Finset ι) {f : ι → E d → ℝ} (hf : ∀ k, C¹ (f k))
    (i : Fin d) (x : E d) : pD i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, pD i (f k) x := by
  simp only [partialDeriv]
  rw [fderiv_fun_sum fun k _ => (hf k).differentiable one_ne_zero x]
  simp

private theorem h2_pd_cont {f : E d → ℝ} (hf : C¹ f) (i : Fin d) : Continuous (pD i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem h2_bm {μ : Measure (E d)} {b F : E d → ℝ} (hb : Continuous b) {M : ℝ}
    (hM : ∀ x, |b x| ≤ M) (hF : MemLp F 2 μ) : MemLp (fun x => b x * F x) 2 μ :=
  MemLp.of_le_mul (c := M) hF (hb.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    (.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mR (hM x) (norm_nonneg _))

private theorem h2_supp_mul {V : Set (E d)} (hV : IsOpen V) {b F : E d → ℝ} (hb : Continuous b)
    (hc : hCS b) (hs : tsupport b ⊆ V) (hF : MemLp F 2 (volume.restrict V)) :
    MemLp (fun x => b x * F x) 2 volume := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hb
  have h := (memLp_indicator_iff_restrict hV.measurableSet.nullMeasurableSet).2 (h2_bm hb hM hF)
  refine h.ae_eq (.of_forall fun x => ?_)
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx, zS fun h => hx (hs h),
      zero_mul]

private theorem h2_supp_int {V : Set (E d)} {F b : E d → ℝ} (hs : tsupport b ⊆ V) :
    ∫ x in V, F x * b x = ∫ x, F x * b x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [zS fun h => hx (hs h), mul_zero]

private theorem h2_local {a : E d → ℝ} (ha : C¹ a) {ε : ℝ} (hε : 0 < ε) (hlo : ∀ x, ε ≤ a x)
    (hhi : ∀ x, a x ≤ 1) {f u : E d → ℝ} {g : Fin d → E d → ℝ} (hf : MemLp f 2 volume)
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ i, isW univ i u (g i))
    (heq : ∀ η : E d → ℝ, isT univ η →
      ∫ x, a x * (u x * η x + ∑ i, g i x * pD i η x) = ∫ x, a x * (f x * η x))
    (R : ℝ) : ∃ H : Fin d → Fin d → E d → ℝ, ∀ k j,
      MemLp (H k j) 2 (volume.restrict (Metric.ball 0 R)) ∧
      isW (Metric.ball 0 R) j (g k) (H k j) := by
  have ha0 (x : E d) : |a x| ≤ 1 := abs_le.2 ⟨by linarith [hlo x], hhi x⟩
  let U : Set (E d) := Metric.ball 0 (R + 1)
  let V : Set (E d) := Metric.ball 0 R
  have hVU : V ⊆ U := Metric.ball_subset_ball (by linarith)
  let A : Fin d → Fin d → E d → ℝ := fun i j x => if i = j then a x else 0
  have hVc : IsCompact (closure V) := Metric.isBounded_ball.isCompact_closure
  have hcl : closure V ⊆ U := by
    refine (Metric.closure_ball_subset_closedBall).trans ?_
    exact Metric.closedBall_subset_ball (by linarith)
  have hsum (x : E d) (p q : Fin d → ℝ) : ∑ i, ∑ j, A i j x * p i * q j = a x * ∑ i, p i * q i := by
    simp only [A, ite_mul, zero_mul, sum_ite_eq, Finset.mem_univ, ite_true, mul_sum, mul_assoc]
  obtain ⟨C, hC⟩ := interior_H2_regularity (U := U) (V := V) Metric.isOpen_ball
    Metric.isBounded_ball A (fun _ _ => 0) a
    (fun i j => by by_cases h : i = j <;> simp [A, h, ha.contDiffOn, contDiffOn_const])
    (fun i j => ⟨1, fun x _ => by by_cases h : i = j <;> simp [A, h, ha0]⟩)
    (fun _ => MemLp.zero') (memLp_top_of_bound ha.continuous.aestronglyMeasurable 1
      (.of_forall ha0)) hε
    (fun x _ ξ => by
      rw [hsum]
      simp only [← pow_two]
      exact mR (hlo x) (sum_nonneg fun i _ => sq_nonneg _))
    Metric.isOpen_ball hVc hcl
  obtain ⟨Du, D2, h1, h2, -⟩ := hC u (fun x => a x * f x)
    ((h2_bm ha.continuous ha0 hf).restrict _) ⟨hu.restrict _, g, fun i =>
      ⟨(hg i).restrict _, h2_restrict (hw i) (subset_univ _)⟩, fun φ hφ => by
        have h := heq φ ⟨hφ.1, hφ.2.1, subset_univ _⟩
        have z0 {x} (hx : x ∉ U) : φ x = 0 := zS fun h => hx (hφ.2.2 h)
        have z1 {x} (hx : x ∉ U) (i : Fin d) : pD i φ x = 0 :=
          zS fun h => hx ((h2_pd_test hφ i).2.2 h)
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [z0 hx, z1 hx], setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [z0 hx]]
        refine Eq.trans (h2_ic fun x => ?_) (h.trans (h2_ic fun x => by ring))
        simp only [hsum, zero_mul, sum_const_zero, add_zero]
        ring⟩
  refine ⟨D2, fun k j => ⟨(h2 k j).1, fun φ hφ => ?_⟩⟩
  have hae := weak_unique Metric.isOpen_ball (h1 k).1 ((hg k).restrict _) (h1 k).2
    (h2_restrict (hw k) (subset_univ _))
  rw [← (h2 k j).2 φ hφ]
  exact iC (hae.mono fun x hx => by simp only [hx])

private theorem h2_alg (d : ℕ) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u f : ℝ) (g P X : Fin d → ℝ)
    (DX : Fin d → Fin d → ℝ), (∀ j k, |DX j k| ≤ M) → (∀ k, |X k| ≤ M) →
    ∑ j, ∑ k, (DX j k * g k * P j - g j * DX k k * P j + g j * DX j k * P k) +
      (u - f) * ∑ k, X k * P k ≤ 1 / 2 * ∑ j, P j ^ 2 + C * (u ^ 2 + f ^ 2 + ∑ k, g k ^ 2) := by
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  set K : ℝ := 2 * (d + 1) * M ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨3 * d * K, by positivity, fun u f g P X DX hD hX => ?_⟩
  have y {c x y : ℝ} (hc : |c| ≤ M) : c * x * y ≤ 1 / (6 * (d + 1)) * y ^ 2 + K * x ^ 2 := by
    have h1 : c ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 hc).1 (abs_le.1 hc).2
    have h2 : 0 ≤ (y - 3 * (d + 1) * (c * x)) ^ 2 / (6 * (d + 1)) := by positivity
    have h3 : (y - 3 * (d + 1) * (c * x)) ^ 2 / (6 * (d + 1)) =
        1 / (6 * (d + 1)) * y ^ 2 - c * x * y + 3 / 2 * (d + 1) * (c ^ 2 * x ^ 2) := by
      field_simp
      ring
    have h4 : (d + 1) * (c ^ 2 * x ^ 2) ≤ (d + 1) * (M ^ 2 * x ^ 2) := by gcongr
    have h5 : 0 ≤ (d + 1) * (M ^ 2 * x ^ 2) := by positivity
    rw [hK]
    linarith
  have h1 := sum_le_sum fun j (_ : j ∈ Finset.univ) => sum_le_sum
    fun k (_ : k ∈ Finset.univ) => add_le_add (add_le_add (y (x := g k) (y := P j) (hD j k))
      (y (x := -g j) (y := P j) (hD k k))) (y (x := g j) (y := P k) (hD j k))
  have h2 := sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    y (x := u - f) (y := P k) (hX k)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, neg_sq] at h1 h2
  have hS : 0 ≤ ∑ j, P j ^ 2 := by positivity
  have h3 : (3 * d + 1) * (1 / (6 * (d + 1)) * ∑ j, P j ^ 2) ≤ 1 / 2 * ∑ j, P j ^ 2 := by
    rw [← mul_assoc]
    refine mR ?_ hS
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have h4 : 0 ≤ d * K * (u ^ 2 + f ^ 2 + (u + f) ^ 2) := by positivity
  have e1 : ∑ j, ∑ k, (DX j k * g k * P j - g j * DX k k * P j + g j * DX j k * P k) =
      ∑ j, ∑ k, DX j k * g k * P j + ∑ j, ∑ k, DX k k * -g j * P j +
        ∑ j, ∑ k, DX j k * g j * P k := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have e2 : (u - f) * ∑ k, X k * P k = ∑ k, X k * (u - f) * P k := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [e1, e2]
  linarith

private theorem h2_c1_eq {a : E d → ℝ} (ha : Continuous a) (ha0 : ∀ x, |a x| ≤ 1)
    {f u : E d → ℝ} {g : Fin d → E d → ℝ} (hf : MemLp f 2 volume)
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (heq : ∀ η : E d → ℝ, isT univ η →
      ∫ x, a x * (u x * η x + ∑ i, g i x * pD i η x) = ∫ x, a x * (f x * η x))
    {χ : E d → ℝ} (hχ : C¹ χ) (hc : hCS χ) :
    (∫ x, a x * u x * χ x) + ∑ i, ∫ x, a x * g i x * pD i χ x = ∫ x, a x * f x * χ x := by
  obtain ⟨φ, hφ, h1, h2⟩ := h2_ca isOpen_univ hχ hc (subset_univ _)
  have hχm := h2_c1_memLp hχ hc volume
  have hau := h2_bm ha ha0 hu
  have haf := h2_bm ha ha0 hf
  have hag := fun i => h2_bm ha ha0 (hg i)
  have l1 := h2_pair hau hχm.1 (fun m => (h2_tm (hφ m) _).1) h1
  have l2 := h2_pair haf hχm.1 (fun m => (h2_tm (hφ m) _).1) h1
  have l3 := tendsto_finsetSum Finset.univ fun i _ => h2_pair (hag i) (hχm.2 i)
    (fun m => (h2_tm (hφ m) _).2 i) (h2 i)
  refine tendsto_nhds_unique (l1.add l3) (Tendsto.congr (fun m => ?_) l2)
  have hm := h2_tm (hφ m) volume
  have h := heq _ (hφ m)
  rw [← iS _ fun i _ => h2_int (hag i) (hm.2 i), ← integral_add (h2_int hau hm.1)
      (jS _ fun i _ => h2_int (hag i) (hm.2 i))]
  refine Eq.trans (h2_ic fun x => by ring)
    (h.symm.trans (h2_ic fun x => ?_))
  simp only [mul_add, mul_sum, mul_assoc]

private theorem h2_sq_tendsto {a b : E d → ℝ} {φ : ℕ → E d → ℝ} (ha : Continuous a)
    (ha0 : ∀ x, |a x| ≤ 1) (hb : MemLp b 2 volume) (hφ : ∀ m, MemLp (φ m) 2 volume)
    (hlim : Tendsto (fun m => eLpNorm (φ m - b) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, a x * φ m x ^ 2) atTop (𝓝 (∫ x, a x * b x ^ 2)) := by
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hφ b hb).2 hlim
  have hlim' : Tendsto (fun m => eLpNorm ((fun x => a x * φ m x) - fun x => a x * b x) 2 volume)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
      fun m => eLpNorm_mono_ae ((h2_bm ha ha0 (hφ m)).sub
        (h2_bm ha ha0 hb)).aestronglyMeasurable (.of_forall fun x => ?_)
    simp only [Pi.sub_apply, ← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha0 x)
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun m => h2_bm ha ha0 (hφ m)) _
    (h2_bm ha ha0 hb)).2 hlim'
  have h3 := h2.inner (𝕜 := ℝ) h1
  have e {F : E d → ℝ} (hF : MemLp F 2 volume) :
      ⟪(h2_bm ha ha0 hF).toLp _, hF.toLp F⟫ = ∫ x, a x * F x ^ 2 := by
    rw [h2_inner]
    refine iC (hF.coeFn_toLp.mono fun x hx => ?_)
    simp only [hx]
    ring
  simpa only [e] using h3

private theorem h2_sq {a F : E d → ℝ} (ha : Continuous a) (ha1 : ∀ x, |a x| ≤ 1)
    (hF : MemLp F 2 volume) : Integrable (fun x => a x * F x ^ 2) := by
  refine (h2_int (h2_bm ha ha1 hF) hF).congr (.of_forall fun x => ?_)
  ring

private theorem h2_est (d : ℕ) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : E d → ℝ) (ε : ℝ)
    (u f : E d → ℝ) (g X : Fin d → E d → ℝ), C¹ a → 0 < ε → (∀ x, ε ≤ a x) →
    (∀ x, a x ≤ 1) → MemLp f 2 volume → MemLp u 2 volume → (∀ i, MemLp (g i) 2 volume) →
    (∀ i, isW univ i u (g i)) →
    (∀ η : E d → ℝ, isT univ η →
      ∫ x, a x * (u x * η x + ∑ i, g i x * pD i η x) = ∫ x, a x * (f x * η x)) →
    (∀ k, C¹ (X k)) → (∀ k, hCS (X k)) → (∀ k x, |X k x| ≤ M) →
    (∀ j k x, |pD j (X k) x| ≤ M) → (∀ x, ∑ k, X k x * pD k a x = 0) →
    ∃ T : Fin d → E d → ℝ, (∀ j, MemLp (T j) 2 volume) ∧
      (∀ j, isW univ j (fun x => ∑ k, X k x * g k x) (T j)) ∧
      ∫ x, a x * ∑ j, T j x ^ 2 ≤ C * ∫ x, a x * (u x ^ 2 + f x ^ 2 + ∑ i, g i x ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := h2_alg d M
  refine ⟨2 * C, by positivity, fun a ε u f g X ha hε hlo hhi hf hu hg hw heq hX hXc hXM hDX
    htan => ?_⟩
  have ha0 (x : E d) : 0 < a x := hε.trans_le (hlo x)
  have ha1 (x : E d) : |a x| ≤ 1 := abs_le.2 ⟨by linarith [ha0 x], hhi x⟩
  obtain ⟨R, hR⟩ : ∃ R, ∀ k, tsupport (X k) ⊆ Metric.ball 0 R := by
    have hb : Bornology.IsBounded (⋃ k, tsupport (X k)) :=
      Bornology.isBounded_iUnion.2 fun k => (hXc k).isCompact.isBounded
    obtain ⟨R, hR⟩ := hb.subset_ball 0
    exact ⟨R, fun k => (subset_iUnion _ k).trans hR⟩
  let V : Set (E d) := Metric.ball 0 R
  have hV : IsOpen V := Metric.isOpen_ball
  obtain ⟨H, hH⟩ := h2_local ha hε hlo hhi hf hu hg hw heq R
  have hXH (k j : Fin d) : MemLp (fun x => X k x * H k j x) 2 volume :=
    h2_supp_mul hV (hX k).continuous (hXc k) (hR k) (hH k j).1
  have hDg (k j : Fin d) : MemLp (fun x => pD j (X k) x * g k x) 2 volume :=
    h2_bm (h2_pd_cont (hX k) j) (hDX j k) (hg k)
  have hXg (k : Fin d) : MemLp (fun x => X k x * g k x) 2 volume :=
    h2_bm (hX k).continuous (hXM k) (hg k)
  let T : Fin d → E d → ℝ := fun j x => ∑ k, (pD j (X k) x * g k x + X k x * H k j x)
  have hT (j : Fin d) : MemLp (T j) 2 volume :=
    memLp_finsetSum _ fun k _ => h2_madd (hDg k j) (hXH k j)
  have hwm : MemLp (fun x => ∑ k, X k x * g k x) 2 volume := memLp_finsetSum _ fun k _ => hXg k
  have hibp (k j : Fin d) {χ : E d → ℝ} (hχ : C¹ χ) (hχc : hCS χ) :
      ∫ x, g k x * pD j (fun y => X k y * χ y) x = -∫ x, X k x * H k j x * χ x := by
    have hs : tsupport (fun y => X k y * χ y) ⊆ V :=
      (tsupport_mul_subset_left (f := X k)).trans (hR k)
    have h := h2_c1_test hV ((hg k).restrict V) (hH k j).1 (hH k j).2 ((hX k).mul hχ)
      (hχc.mul_left) hs
    rw [h2_supp_int hs, h2_supp_int (b := pD j fun y => X k y * χ y)
      ((tsupport_fderiv_apply_subset ℝ _).trans hs)] at h
    rw [h]
    congr 1
    exact h2_ic fun x => by ring
  have hweak (j : Fin d) : isW univ j (fun x => ∑ k, X k x * g k x) (T j) := by
    intro ψ hψ
    have hψm := h2_tm hψ volume
    simp only [Measure.restrict_univ, T, sum_mul]
    rw [iS _ fun k _ => h2_int (hXg k) (hψm.2 j),
      iS _ fun k _ => h2_int (h2_madd (hDg k j) (hXH k j)) hψm.1,
      ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    have h := hibp k j (hψ.1.of_le (by simp)) hψ.2.1
    have e1 : ∫ x, g k x * pD j (fun y => X k y * ψ y) x = (∫ x, pD j (X k) x * g k x * ψ x) +
          ∫ x, X k x * g k x * pD j ψ x := by
      rw [← integral_add (h2_int (hDg k j) hψm.1) (h2_int (hXg k) (hψm.2 j))]
      refine h2_ic fun x => ?_
      simp only [h2_pd_mul (hX k) (hψ.1.of_le (by simp)) j x]
      ring
    have e2 : ∫ x, (pD j (X k) x * g k x + X k x * H k j x) * ψ x =
        (∫ x, pD j (X k) x * g k x * ψ x) + ∫ x, X k x * H k j x * ψ x := by
      rw [← integral_add (h2_int (hDg k j) hψm.1) (h2_int (hXH k j) hψm.1)]
      exact h2_ic fun x => by ring
    rw [e1] at h
    rw [e2]
    linarith
  refine ⟨T, hT, hweak, ?_⟩
  let E0 := ∫ x, a x * (u x ^ 2 + f x ^ 2 + ∑ i, g i x ^ 2)
  have hsq {F : E d → ℝ} (hF : MemLp F 2 volume) := h2_sq ha.continuous ha1 hF
  have hE : Integrable fun x => a x * (u x ^ 2 + f x ^ 2 + ∑ i, g i x ^ 2) := by
    refine (h2_iadd (h2_iadd (hsq hu) (hsq hf)) (jS Finset.univ fun i _ =>
      hsq (hg i))).congr (.of_forall fun x => ?_)
    simp only [mul_add, mul_sum]
  have hmain (η : E d → ℝ) (hη : isT univ η) : ∑ j, ∫ x, a x * T j x * pD j η x ≤
        1 / 2 * (∑ j, ∫ x, a x * pD j η x ^ 2) + C * E0 := by
    have hη1 : C¹ η := hη.1.of_le (by simp)
    have hηm := h2_tm hη volume
    have hP (j : Fin d) := h2_pd_test hη j
    have hP1 (j : Fin d) : C¹ (pD j η) := (hP j).1.of_le (by simp)
    have hY1 (j : Fin d) : C¹ (fun x => a x * pD j η x) := ha.mul (hP1 j)
    have hYc (j : Fin d) : hCS (fun x => a x * pD j η x) := (hP j).2.1.mul_left
    have i1 (j k : Fin d) : ∫ x, X k x * H k j x * (a x * pD j η x) =
        -∫ x, g j x * pD k (fun y => X k y * (a y * pD j η y)) x := by
      rw [← neg_eq_iff_eq_neg, ← hibp k j (hY1 j) (hYc j)]
      have := h2_symm isOpen_univ (u := u) (g := g) (fun i => (hg i).restrict _) hw j k
        ((hX k).mul (hY1 j)) ((hYc j).mul_left) (subset_univ _)
      simpa only [Measure.restrict_univ] using this
    let χ : E d → ℝ := fun x => ∑ k, X k x * pD k η x
    have hχ1 : C¹ χ := ContDiff.sum fun k _ => (hX k).mul (hP1 k)
    have hχc : hCS χ := h2_cs_sum fun k => (hP k).2.1.mul_left
    have i2 := h2_c1_eq ha.continuous ha1 hf hu hg heq hχ1 hχc
    have hχm := h2_c1_memLp hχ1 hχc volume
    have hau := h2_int (h2_bm ha.continuous ha1 hu) hχm.1
    have haf := h2_int (h2_bm ha.continuous ha1 hf) hχm.1
    have hag (i : Fin d) := h2_int (h2_bm ha.continuous ha1 (hg i)) (hχm.2 i)
    have hYm (j : Fin d) := h2_c1_memLp (hY1 j) (hYc j) volume
    have hZm (j k : Fin d) := h2_c1_memLp ((hX k).mul (hY1 j)) ((hYc j).mul_left) volume
    have j1 (j k : Fin d) := h2_int (hDg k j) (hYm j).1
    have j2 (j k : Fin d) := h2_int (hg j) ((hZm j k).2 k)
    have j3 (j k : Fin d) := h2_int (hXH k j) (hYm j).1
    have j0 (j : Fin d) := jS Finset.univ fun k _ => h2_isub (j1 j k) (j2 j k)
    have j5 := jS Finset.univ fun i _ => hag i
    have j4 := h2_isub (h2_iadd hau j5) haf
    have hl : ∑ j, ∫ x, a x * T j x * pD j η x =
        ∫ x, (∑ j, ∑ k, (pD j (X k) x * g k x * (a x * pD j η x) -
          g j x * pD k (fun y => X k y * (a y * pD j η y)) x) +
          ((a x * u x * χ x + ∑ i, a x * g i x * pD i χ x) - a x * f x * χ x)) := by
      have k1 : ∫ x, ((a x * u x * χ x + ∑ i, a x * g i x * pD i χ x) - a x * f x * χ x) = 0 := by
        rw [integral_sub (h2_iadd hau j5) haf, integral_add hau j5,
          iS _ fun i _ => hag i, i2, sub_self]
      rw [integral_add (jS _ fun j _ => j0 j) j4, k1, add_zero, iS _ fun j _ => j0 j]
      refine sum_congr rfl fun j _ => ?_
      rw [iS _ fun k _ => h2_isub (j1 j k) (j2 j k)]
      have : ∫ x, a x * T j x * pD j η x = ∫ x, ∑ k, (pD j (X k) x * g k x * (a x * pD j η x) +
            X k x * H k j x * (a x * pD j η x)) := by
        refine h2_ic fun x => ?_
        simp only [T, mul_sum, sum_mul]
        exact sum_congr rfl fun k _ => by ring
      rw [this, iS _ fun k _ => h2_iadd (j1 j k) (j3 j k)]
      refine sum_congr rfl fun k _ => ?_
      rw [integral_add (j1 j k) (j3 j k), integral_sub (j1 j k) (j2 j k), i1, sub_eq_add_neg]
    have hr : 1 / 2 * (∑ j, ∫ x, a x * pD j η x ^ 2) + C * E0 =
        ∫ x, (1 / 2 * ∑ j, a x * pD j η x ^ 2 +
          C * (a x * (u x ^ 2 + f x ^ 2 + ∑ i, g i x ^ 2))) := by
      rw [integral_add ((jS _ fun j _ => hsq (hηm.2 j)).const_mul _)
        (hE.const_mul _), integral_const_mul, integral_const_mul,
        iS _ fun j _ => hsq (hηm.2 j)]
    rw [hl, hr]
    refine integral_mono (h2_iadd (jS _ fun j _ => j0 j) j4)
      (h2_iadd ((jS _ fun j _ => hsq (hηm.2 j)).const_mul _) (hE.const_mul _))
      fun x => ?_
    have h1 := hC (u x) (f x) (fun k => g k x) (fun j => pD j η x) (fun k => X k x)
      (fun j k => pD j (X k) x) (fun j k => hDX j k x) (fun k => hXM k x)
    have h2 := mL h1 (ha0 x).le
    have d1 (j k : Fin d) : pD k (fun y => X k y * (a y * pD j η y)) x =
        pD k (X k) x * (a x * pD j η x) + X k x * (pD k a x *
          pD j η x + a x * pD k (pD j η) x) := by
      rw [h2_pd_mul (hX k) (hY1 j), h2_pd_mul ha (hP1 j)]
    have d2 (j : Fin d) : pD j χ x = ∑ k, (pD j (X k) x * pD k η x + X k x * pD k (pD j η) x) := by
      rw [h2_pd_sum _ (fun k => (hX k).mul (hP1 k))]
      exact sum_congr rfl fun k _ => by rw [h2_pd_mul (hX k) (hP1 k), h2_test_pd hη j k]
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
    · have t0 : ∑ j, ∑ k, g j x * (X k x * pD k a x * pD j η x) = 0 := by
        refine sum_eq_zero fun j _ => ?_
        rw [← mul_sum, ← sum_mul, htan x, zero_mul, mul_zero]
      have t1 : ∑ i, a x * g i x * pD i χ x = ∑ j, ∑ k, a x * g j x * (pD j (X k) x * pD k η x +
            X k x * pD k (pD j η) x) := by
        simp only [d2, mul_sum]
      have t2 : ∑ j, ∑ k, (pD j (X k) x * g k x * (a x * pD j η x) -
          g j x * pD k (fun y => X k y * (a y * pD j η y)) x) +
          ∑ j, ∑ k, a x * g j x * (pD j (X k) x * pD k η x + X k x * pD k (pD j η) x) =
          a x * ∑ j, ∑ k, (pD j (X k) x * g k x * pD j η x - g j x * pD k (X k) x * pD j η x +
            g j x * pD j (X k) x * pD k η x) := by
        rw [← sub_eq_zero, ← neg_eq_zero, ← t0]
        simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib, d1]
        exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
      rw [t1, mul_add (a x), ← t2]
      simp only [χ]
      ring
    · rw [← mul_sum]
      ring
  have hwc : hCS (fun x => ∑ k, X k x * g k x) := h2_cs_sum fun k => (hXc k).mul_right
  obtain ⟨φ, hφ, -, hφ2⟩ := dn_compact isOpen_univ hwm hT hwc (subset_univ _) hweak
  have hφm := fun m => h2_tm (hφ m) volume
  have l1 := tendsto_finsetSum Finset.univ fun j _ => h2_pair (h2_bm ha.continuous ha1 (hT j))
    (hT j) (fun m => (hφm m).2 j) (hφ2 j)
  have l2 := ((tendsto_finsetSum Finset.univ fun j _ => h2_sq_tendsto ha.continuous ha1 (hT j)
    (fun m => (hφm m).2 j) (hφ2 j)).const_mul (1 / 2)).add_const (C * E0)
  have hle := le_of_tendsto_of_tendsto' l1 l2 fun m => hmain _ (hφ m)
  have e1 : ∫ x, a x * ∑ j, T j x ^ 2 = ∑ j, ∫ x, a x * T j x ^ 2 := by
    rw [← iS _ fun j _ => hsq (hT j)]
    simp only [mul_sum]
  have e2 (j : Fin d) : ∫ x, a x * T j x * T j x = ∫ x, a x * T j x ^ 2 := h2_ic fun x => by ring
  simp only [e2] at hle
  rw [e1]
  change _ ≤ 2 * C * E0
  linarith

private theorem h2_extract {κ : Type} [Fintype κ] {μ : Measure (E d)} (W : ℕ → κ → E d → ℝ)
    (hW : ∀ n o, MemLp (W n o) 2 μ) {B : ℝ} (hB : ∀ n, ∑ o, ∫ x, W n o x ^ 2 ∂μ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Z : κ → E d → ℝ, (∀ o, MemLp (Z o) 2 μ) ∧
      (∀ o, ∫ x, Z o x ^ 2 ∂μ ≤ B) ∧ ∀ o ξ, MemLp ξ 2 μ →
        Tendsto (fun m => ∫ x, W (σ m) o x * ξ x ∂μ) atTop (𝓝 (∫ x, Z o x * ξ x ∂μ)) := by
  classical
  let w (n : ℕ) : PiLp 2 (fun _ : κ => Lp ℝ 2 μ) := WithLp.toLp 2 fun o => (hW n o).toLp _
  have hB0 : 0 ≤ B := (sum_nonneg fun o _ => integral_nonneg fun x => sq_nonneg _).trans (hB 0)
  have hw (n : ℕ) : ‖w n‖ ≤ √B := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine le_trans (le_of_eq ?_) (hB n)
    exact sum_congr rfl fun o _ => lp_norm_sq (hW n o).coeFn_toLp
  obtain ⟨σ, hσ, z, hlim⟩ := wk_sub_H (C := B) fun n =>
    (pow_le_pow_left₀ (norm_nonneg _) (hw n) 2).trans_eq (Real.sq_sqrt hB0)
  have hz : ‖z‖ ≤ √B := by
    have h1 : ⟪z, z⟫ ≤ √B * ‖z‖ := le_of_tendsto' (hlim z) fun n =>
      (real_inner_le_norm _ _).trans (mR (hw _) (norm_nonneg _))
    rw [real_inner_self_eq_norm_sq] at h1
    by_contra! h2
    nlinarith [Real.sqrt_nonneg B]
  refine ⟨σ, hσ, fun o => z o, fun o => Lp.memLp _, fun o => ?_, fun o ξ hξ => ?_⟩
  · rw [← h2_normsq]
    have h1 : ‖z‖ ^ 2 ≤ B := by
      calc ‖z‖ ^ 2 ≤ √B ^ 2 := by gcongr
        _ = B := Real.sq_sqrt hB0
    rw [PiLp.norm_sq_eq_of_L2] at h1
    exact (single_le_sum (f := fun o => ‖z o‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ o)).trans h1
  · let y : PiLp 2 (fun _ : κ => Lp ℝ 2 μ) := WithLp.toLp 2 fun o' =>
      if o' = o then hξ.toLp ξ else 0
    have hy (q : PiLp 2 (fun _ : κ => Lp ℝ 2 μ)) : ⟪q, y⟫ = ∫ x, q o x * ξ x ∂μ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single o]
      · change ⟪q o, if o = o then hξ.toLp ξ else 0⟫ = _
        rw [ite_eq_left rfl, real_inner_comm, h2_inner]
        simp only [mul_comm]
      · intro b _ hb
        change ⟪q b, if b = o then hξ.toLp ξ else 0⟫ = _
        rw [ite_eq_right hb, inner_zero_right]
      · exact fun h => absurd (Finset.mem_univ o) h
    have h := hlim y
    simp only [hy] at h
    refine h.congr fun m => ?_
    exact iC ((hW (σ m) o).coeFn_toLp.mono fun x hx => by
      change ((hW (σ m) o).toLp _) x * _ = _
      rw [hx])

private theorem h2_n (D : C2Domain d) (a : Fin d) : C¹ (pD a D.ρ) :=
  (D.contDiff_ρ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem h2_neg (D : C2Domain d) {S : Set (E d)} (hS : IsCompact S) (hSD : S ⊆ D.carrier) :
    ∃ r > 0, ∀ x ∈ S, D.ρ x < -r := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  · obtain ⟨y, hy, hmax⟩ := hS.exists_isMaxOn hne D.contDiff_ρ.continuous.continuousOn
    have hy' := hSD hy
    rw [D.carrier_eq] at hy'
    have hy' : D.ρ y < 0 := hy'
    exact ⟨-D.ρ y / 2, by linarith, fun x hx => by linarith [show D.ρ x ≤ D.ρ y from hmax hx]⟩

private noncomputable def h2_a (D : C2Domain d) (ε : ℝ) (x : E d) : ℝ :=
  ε + (1 - ε) * Real.smoothTransition (-(D.ρ x) / ε)

private theorem h2_a_contDiff (D : C2Domain d) (ε : ℝ) : C¹ (h2_a D ε) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((D.contDiff_ρ.of_le (by norm_num)).neg.div_const _)))

private theorem h2_a_lo (D : C2Domain d) {ε : ℝ} (h1 : ε ≤ 1) (x : E d) : ε ≤ h2_a D ε x := by
  have := mul_nonneg (sub_nonneg.2 h1) (Real.smoothTransition.nonneg (-(D.ρ x) / ε))
  unfold h2_a
  linarith

private theorem h2_a_hi (D : C2Domain d) {ε : ℝ} (h1 : ε ≤ 1) (x : E d) : h2_a D ε x ≤ 1 := by
  have := mL (Real.smoothTransition.le_one (-(D.ρ x) / ε)) (sub_nonneg.2 h1)
  unfold h2_a
  linarith

private theorem h2_a_out (D : C2Domain d) {ε : ℝ} (h0 : 0 < ε) {x : E d} (hx : x ∉ D.carrier) :
    h2_a D ε x = ε := by
  have h : 0 ≤ D.ρ x := by
    rw [D.carrier_eq] at hx
    exact not_lt.1 hx
  rw [h2_a, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    h0.le), mul_zero, add_zero]

private theorem h2_a_in (D : C2Domain d) {ε : ℝ} (h0 : 0 < ε) {x : E d} (hx : D.ρ x ≤ -ε) :
    h2_a D ε x = 1 := by
  rw [h2_a, Real.smoothTransition.one_of_one_le ((one_le_div h0).2 (by linarith))]
  ring

private theorem h2_a_pd (D : C2Domain d) (ε : ℝ) (x : E d) :
    ∃ c : ℝ, ∀ k, pD k (h2_a D ε) x = c * pD k D.ρ x := by
  have h1 : HasFDerivAt D.ρ (fderiv ℝ D.ρ x) x :=
    (D.contDiff_ρ.differentiable (by norm_num) x).hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => ε + (1 - ε) * Real.smoothTransition (-r / ε))
      (deriv (fun r : ℝ => ε + (1 - ε) * Real.smoothTransition (-r / ε)) (D.ρ x)) (D.ρ x) := by
    refine DifferentiableAt.hasDerivAt ?_
    have : C¹ fun r : ℝ => ε + (1 - ε) * Real.smoothTransition (-r / ε) :=
      contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (contDiff_neg.div_const _)))
    exact this.differentiable one_ne_zero _
  refine ⟨deriv (fun r : ℝ => ε + (1 - ε) * Real.smoothTransition (-r / ε)) (D.ρ x), fun k => ?_⟩
  have h3 := h2.comp_hasFDerivAt x h1
  have h4 : h2_a D ε = (fun r : ℝ => ε + (1 - ε) * Real.smoothTransition (-r / ε)) ∘ D.ρ := rfl
  simp only [partialDeriv]
  rw [h4, h3.fderiv]
  simp

private def h2_Sol (D : C2Domain d) (q : Q3 d) : Prop := MemLp q.1 2 (𝓜 D) ∧ MemLp q.2.1 2 (𝓜 D) ∧
    (∀ i, MemLp (q.2.2 i) 2 (𝓜 D) ∧ isW D.carrier i q.1 (q.2.2 i)) ∧
    ∀ η : E d → ℝ, isT univ η →
      ∫ x in D.carrier, ∑ i, q.2.2 i x * pD i η x = ∫ x in D.carrier, q.2.1 x * η x

private noncomputable def h2_N (D : C2Domain d) (q : Q3 d) : ℝ :=
  ∫ x in D.carrier, (q.2.1 x ^ 2 + q.1 x ^ 2)

private theorem h2_neumann_unique (D : C2Domain d) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (h : VS D 0 V) {f u v : E d → ℝ} {g Dv : Fin d → E d → ℝ}
    (hu : MemLp u 2 (𝓜 D))
    (hg : ∀ i, MemLp (g i) 2 (𝓜 D) ∧ isW D.carrier i u (g i))
    (hv : MemLp v 2 (𝓜 D))
    (hDv : ∀ i, MemLp (Dv i) 2 (𝓜 D) ∧ isW D.carrier i v (Dv i))
    (h1 : ∀ η : E d → ℝ, isT univ η →
      (∫ x in D.carrier, u x * η x) + ∑ i, ∫ x in D.carrier, g i x * pD i η x =
        ∫ x in D.carrier, f x * η x)
    (h2 : ∀ η : E d → ℝ, isT univ η →
      (∫ x in D.carrier, v x * η x) + ∑ i, ∫ x in D.carrier, Dv i x * pD i η x =
        ∫ x in D.carrier, f x * η x) (i : Fin d) :
    g i =ᵐ[𝓜 D] Dv i := by
  obtain ⟨p, hp, hpg⟩ := h.full u g hu (fun i => (hg i).1) fun i => (hg i).2
  obtain ⟨r, hr, hrg⟩ := h.full v Dv hv (fun i => (hDv i).1) fun i => (hDv i).2
  have key {w : V} {a : E d → ℝ} {b : Fin d → E d → ℝ} (ha : h.J w =ᵐ[𝓜 D] a)
      (hb : ∀ i, h.G i w =ᵐ[𝓜 D] b i) {t : V} {η : E d → ℝ}
      (ht : h.J t =ᵐ[𝓜 D] η)
      (htg : ∀ i, h.G i t =ᵐ[𝓜 D] pD i η) :
      ⟪w, t⟫ = (∫ x in D.carrier, a x * η x) + ∑ i, ∫ x in D.carrier, b i x * pD i η x := by
    rw [h.inner_eq]
    have e0 : ⟪h.Tr w, h.Tr t⟫ = 0 := by
      rw [L2.inner_def, integral_zero_measure]
    rw [e0, add_zero, inner_toFun ha ht]
    congr 1
    exact sum_congr rfl fun i _ => inner_toFun (hb i) (htg i)
  have h0 : p - r = 0 := by
    refine h.dense.eq_zero_of_inner_left ℝ fun t ht0 => ?_
    obtain ⟨η, hη, ht, htg, -⟩ := ht0
    rw [inner_sub_left, key hp hpg ht htg, key hr hrg ht htg, h1 η hη, h2 η hη, sub_self]
  rw [sub_eq_zero] at h0
  subst h0
  exact (hpg i).symm.trans (hrg i)

private theorem h2_tang (D : C2Domain d) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : VS D 0 V) {X : Fin d → E d → ℝ} (hX : ∀ k, C¹ (X k))
    (hXc : ∀ k, hCS (X k)) {δ : ℝ} (hδ : 0 < δ)
    (htan : ∀ ε, 0 < ε → ε ≤ δ → ∀ x, ∑ k, X k x * pD k (h2_a D ε) x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q, h2_Sol D q → (∀ k, ∫ x in D.carrier, q.2.2 k x ^ 2 ≤ K * h2_N D q) ∧
      ∃ T : Fin d → E d → ℝ, ∀ j, MemLp (T j) 2 (𝓜 D) ∧
        isW D.carrier j (fun x => ∑ k, X k x * q.2.2 k x) (T j) ∧
        ∫ x in D.carrier, T j x ^ 2 ≤ K * h2_N D q := by
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℝ, (∀ k x, |X k x| ≤ M) ∧ ∀ j k x, |pD j (X k) x| ≤ M := by
    choose M1 hM1 using fun k => (hXc k).exists_bound_of_continuous (hX k).continuous
    choose M2 hM2 using fun p : Fin d × Fin d => (HasCompactSupport.fderiv_apply ℝ (hXc p.2)
      (eS p.1 (1 : ℝ))).exists_bound_of_continuous (h2_pd_cont (hX p.2) p.1)
    obtain ⟨A, hA⟩ := (finite_range M1).bddAbove
    obtain ⟨B, hB⟩ := (finite_range M2).bddAbove
    exact ⟨max A B, fun k x => (hM1 k x).trans ((hA ⟨k, rfl⟩).trans (le_max_left _ _)),
      fun j k x => (hM2 (j, k) x).trans ((hB ⟨(j, k), rfl⟩).trans (le_max_right _ _))⟩
  obtain ⟨C, hC0, hC⟩ := h2_est d M
  refine ⟨2 + 4 * C, by positivity, fun q hq => ?_⟩
  obtain ⟨hv, hF, hDv, heq⟩ := hq
  have hΩ : MeasurableSet D.carrier := D.isOpen.measurableSet
  let f : E d → ℝ := D.carrier.indicator fun x => q.2.1 x + q.1 x
  have hFv : MemLp (fun x => q.2.1 x + q.1 x) 2 (𝓜 D) := hF.add hv
  have hf : MemLp f 2 volume := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hFv
  have hfN : ∫ x, f x ^ 2 ≤ 2 * h2_N D q := by
    have e : ∫ x, f x ^ 2 = ∫ x in D.carrier, (q.2.1 x + q.1 x) ^ 2 := by
      rw [← integral_indicator hΩ]
      refine h2_ic fun x => ?_
      by_cases hx : x ∈ D.carrier <;> simp [f, hx]
    rw [e, h2_N, ← integral_const_mul]
    refine integral_mono hFv.integrable_sq ((hF.integrable_sq.add hv.integrable_sq).const_mul 2)
      fun x => ?_
    simp only
    nlinarith [sq_nonneg (q.2.1 x - q.1 x)]
  let ε (n : ℕ) : ℝ := min δ 1 * (1 / ((n : ℝ) + 1))
  have hδ1 : 0 < min δ 1 := lt_min hδ one_pos
  have hε0 (n : ℕ) : 0 < ε n := by positivity
  have hεle (n : ℕ) : ε n ≤ min δ 1 :=
    mul_le_of_le_one_right hδ1.le ((div_le_one (by positivity)).2 (by
      linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hε1 (n : ℕ) : ε n ≤ 1 := (hεle n).trans (min_le_right _ _)
  have hεt : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (min δ 1)
  let a (n : ℕ) : E d → ℝ := h2_a D (ε n)
  have ha (n : ℕ) : C¹ (a n) := h2_a_contDiff D _
  have halo (n : ℕ) (x : E d) : ε n ≤ a n x := h2_a_lo D (hε1 n) x
  have hahi (n : ℕ) (x : E d) : a n x ≤ 1 := h2_a_hi D (hε1 n) x
  have ha0 (n : ℕ) (x : E d) : 0 < a n x := (hε0 n).trans_le (halo n x)
  have ha1 (n : ℕ) (x : E d) : |a n x| ≤ 1 := abs_le.2 ⟨by linarith [ha0 n x], hahi n x⟩
  choose u g hu hg hw hsol hen using fun n =>
    h2_solve (ha n).continuous (hε0 n) (halo n) (hahi n) hf
  choose T hT hTw hTe using fun n => hC (a n) (ε n) (u n) f (g n) X (ha n) (hε0 n) (halo n)
    (hahi n) hf (hu n) (hg n) (hw n) (hsol n) hX hXc hM1 hM2
    (htan (ε n) (hε0 n) ((hεle n).trans (min_le_left _ _)))
  have hsq (n : ℕ) {F : E d → ℝ} (hF : MemLp F 2 volume) := h2_sq (ha n).continuous (ha1 n) hF
  have hN0 : 0 ≤ h2_N D q := integral_nonneg fun x => by positivity
  have hfa (n : ℕ) : ∫ x, a n x * f x ^ 2 ≤ 2 * h2_N D q := by
    refine (integral_mono (hsq n hf) hf.integrable_sq fun x => ?_).trans hfN
    exact mul_le_of_le_one_left (sq_nonneg _) (hahi n x)
  have hE1 (n : ℕ) : (∫ x, a n x * u n x ^ 2) + ∑ i, ∫ x, a n x * g n i x ^ 2 ≤ 2 * h2_N D q := by
    refine le_trans (le_of_eq ?_) ((hen n).trans (hfa n))
    rw [← iS _ fun i _ => hsq n (hg n i), ← integral_add (hsq n (hu n))
      (jS _ fun i _ => hsq n (hg n i))]
    exact h2_ic fun x => by simp only [mul_add, mul_sum]
  have hE2 (n : ℕ) : ∑ j, ∫ x, a n x * T n j x ^ 2 ≤ C * (4 * h2_N D q) := by
    refine le_trans (le_of_eq ?_) ((hTe n).trans (mL ?_ hC0))
    · rw [← iS _ fun i _ => hsq n (hT n i)]
      exact h2_ic fun x => by simp only [mul_sum]
    · have e : ∫ x, a n x * (u n x ^ 2 + f x ^ 2 + ∑ i, g n i x ^ 2) =
          (∫ x, a n x * u n x ^ 2) + (∫ x, a n x * f x ^ 2) + ∑ i, ∫ x, a n x * g n i x ^ 2 := by
        rw [← iS _ fun i _ => hsq n (hg n i), ← integral_add (hsq n (hu n))
          (hsq n hf), ← integral_add (h2_iadd (hsq n (hu n)) (hsq n hf))
          (jS _ fun i _ => hsq n (hg n i))]
        exact h2_ic fun x => by simp only [mul_add, mul_sum]
      rw [e]
      linarith [hE1 n, hfa n]
  let Y (n : ℕ) (o : Option (Fin d ⊕ Fin d)) : E d → ℝ := o.elim (u n) (Sum.elim (g n) (T n))
  let W (n : ℕ) (o : Option (Fin d ⊕ Fin d)) : E d → ℝ := fun x => a n x * Y n o x
  have hW0 (n : ℕ) (o : Option (Fin d ⊕ Fin d)) : MemLp (Y n o) 2 volume := by
    rcases o with _ | i | j
    exacts [hu n, hg n i, hT n j]
  have hWv (n : ℕ) (o : Option (Fin d ⊕ Fin d)) : MemLp (W n o) 2 volume :=
    h2_bm (ha n).continuous (ha1 n) (hW0 n o)
  have hS (n : ℕ) : ∑ o : Option (Fin d ⊕ Fin d), ∫ x, a n x * Y n o x ^ 2 ≤
      (2 + 4 * C) * h2_N D q := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp only [Y, Option.elim, Sum.elim_inl, Sum.elim_inr]
    linarith [hE1 n, hE2 n]
  have hWB (n : ℕ) : ∑ o, ∫ x in D.carrier, W n o x ^ 2 ≤ (2 + 4 * C) * h2_N D q := by
    have hb (o : Option (Fin d ⊕ Fin d)) : ∫ x in D.carrier, W n o x ^ 2 ≤
        ∫ x, a n x * Y n o x ^ 2 := by
      refine (setIntegral_le_integral (hWv n o).integrable_sq (.of_forall fun x =>
        sq_nonneg _)).trans (integral_mono (hWv n o).integrable_sq (hsq n (hW0 n o)) fun x => ?_)
      simp only [W, mul_pow]
      refine mR ?_ (sq_nonneg _)
      nlinarith [ha0 n x, hahi n x]
    exact (sum_le_sum fun o _ => hb o).trans (hS n)
  obtain ⟨σ, hσ, Z, hZ, hZB, hZl⟩ := h2_extract W (fun n o => (hWv n o).restrict D.carrier) hWB
  have hεσ : Tendsto (fun m => ε (σ m)) atTop (𝓝 0) := hεt.comp hσ.tendsto_atTop
  have hone {S : Set (E d)} (hS : IsCompact S) (hSD : S ⊆ D.carrier) :
      ∀ᶠ m in atTop, ∀ x ∈ S, a (σ m) x = 1 := by
    obtain ⟨r, hr, hrS⟩ := h2_neg D hS hSD
    filter_upwards [hεσ.eventually (gt_mem_nhds hr)] with m hm x hx
    exact h2_a_in D (hε0 _) ((hrS x hx).le.trans (by linarith))
  have hlimweak {U G : ℕ → E d → ℝ} {U' G' : E d → ℝ} {j : Fin d}
      (hUG : ∀ n, isW univ j (U n) (G n))
      (hU : ∀ ξ, MemLp ξ 2 (𝓜 D) →
        Tendsto (fun m => ∫ x in D.carrier, a (σ m) x * U (σ m) x * ξ x) atTop
          (𝓝 (∫ x in D.carrier, U' x * ξ x)))
      (hG : ∀ ξ, MemLp ξ 2 (𝓜 D) →
        Tendsto (fun m => ∫ x in D.carrier, a (σ m) x * G (σ m) x * ξ x) atTop
          (𝓝 (∫ x in D.carrier, G' x * ξ x))) :
      isW D.carrier j U' G' := by
    intro ψ hψ
    have hψm := h2_tm hψ (𝓜 D)
    refine tendsto_nhds_unique (hU _ (hψm.2 j)) (Tendsto.congr' ?_ (hG _ hψm.1).neg)
    filter_upwards [hone hψ.2.1.isCompact hψ.2.2] with m hm
    have hr := h2_restrict (hUG (σ m)) (subset_univ D.carrier) ψ hψ
    have e {F φ : E d → ℝ} (h0 : ∀ x ∉ tsupport ψ, φ x = 0) :
        ∫ x in D.carrier, a (σ m) x * F x * φ x = ∫ x in D.carrier, F x * φ x :=
      h2_ic fun x => by
        by_cases hx : x ∈ tsupport ψ
        · rw [hm x hx, one_mul]
        · rw [h0 x hx, mul_zero, mul_zero]
    have z : ∀ x ∉ tsupport ψ, pD j ψ x = 0 := fun x hx =>
      zS fun h => hx (tsupport_fderiv_apply_subset ℝ (f := ψ) (eS j (1 : ℝ)) h)
    rw [e z, e fun x hx => zS hx, hr]
  let gs (i : Fin d) := Z (some (Sum.inl i))
  let Ts (j : Fin d) := Z (some (Sum.inr j))
  have hgs (i : Fin d) : MemLp (gs i) 2 (𝓜 D) := hZ _
  have hgw (i : Fin d) : isW D.carrier i (Z none) (gs i) :=
    hlimweak (fun n => hw n i) (fun ξ hξ => hZl none ξ hξ) fun ξ hξ => hZl (some (Sum.inl i)) ξ hξ
  have hXξ (k : Fin d) {ξ : E d → ℝ} (hξ : MemLp ξ 2 (𝓜 D)) :
      MemLp (fun x => X k x * ξ x) 2 (𝓜 D) :=
    h2_bm (hX k).continuous (hM1 k) hξ
  have hTs (j : Fin d) : isW D.carrier j (fun x => ∑ k, X k x * gs k x) (Ts j) := by
    refine hlimweak (fun n => hTw n j) (fun ξ hξ => ?_) fun ξ hξ => hZl (some (Sum.inr j)) ξ hξ
    have hl := tendsto_finsetSum Finset.univ fun k _ => hZl (some (Sum.inl k)) _ (hXξ k hξ)
    have e1 (m : ℕ) : ∑ k, ∫ x in D.carrier, W (σ m) (some (Sum.inl k)) x * (X k x * ξ x) =
        ∫ x in D.carrier, a (σ m) x * (∑ k, X k x * g (σ m) k x) * ξ x := by
      rw [← iS _ fun k _ => h2_int ((hWv (σ m) _).restrict _) (hXξ k hξ)]
      refine h2_ic fun x => ?_
      simp only [W, Y, Option.elim, Sum.elim_inl, mul_sum, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, ∫ x in D.carrier, Z (some (Sum.inl k)) x * (X k x * ξ x) =
        ∫ x in D.carrier, (∑ k, X k x * gs k x) * ξ x := by
      rw [← iS _ fun k _ => h2_int (hZ _) (hXξ k hξ)]
      refine h2_ic fun x => ?_
      simp only [gs, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    rw [← e2]
    exact hl.congr e1
  have hout (o : Option (Fin d ⊕ Fin d)) {χ : E d → ℝ} (hχ : MemLp χ 2 volume) :
      Tendsto (fun n => ∫ x in D.carrierᶜ, W n o x * χ x) atTop (𝓝 0) := by
    have hb (n : ℕ) : ‖∫ x in D.carrierᶜ, W n o x * χ x‖ ≤
        √(ε n) * (((2 + 4 * C) * h2_N D q + ∫ x, χ x ^ 2) / 2) := by
      let G := Y n o
      have h1 : ∫ x, a n x * G x ^ 2 ≤ (2 + 4 * C) * h2_N D q :=
        (single_le_sum (f := fun o : Option (Fin d ⊕ Fin d) => ∫ x, a n x * Y n o x ^ 2)
        (fun o _ => integral_nonneg fun x =>
            mul_nonneg (ha0 n x).le (sq_nonneg _)) (Finset.mem_univ o)).trans (hS n)
      have hi := (h2_iadd (hsq n (hW0 n o)) hχ.integrable_sq).const_mul (√(ε n) / 2)
      calc ‖∫ x in D.carrierᶜ, W n o x * χ x‖ ≤ ∫ x in D.carrierᶜ, ‖W n o x * χ x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in D.carrierᶜ, √(ε n) / 2 * (a n x * G x ^ 2 + χ x ^ 2) := by
            refine setIntegral_mono_on (h2_int (hWv n o) hχ).norm.integrableOn hi.integrableOn
              hΩ.compl fun x hx => ?_
            have ea : a n x = ε n := h2_a_out D (hε0 n) hx
            have es := Real.mul_self_sqrt (hε0 n).le
            have hs := Real.sqrt_nonneg (ε n)
            change |a n x * G x * χ x| ≤ _
            rw [ea]
            generalize √(ε n) = s at hs es ⊢
            rw [← es, abs_le]
            constructor <;> nlinarith [mul_nonneg hs (sq_nonneg (s * G x + χ x)),
              mul_nonneg hs (sq_nonneg (s * G x - χ x))]
        _ ≤ ∫ x, √(ε n) / 2 * (a n x * G x ^ 2 + χ x ^ 2) := by
            refine setIntegral_le_integral hi (.of_forall fun x => ?_)
            have := (ha0 n x).le
            positivity
        _ = √(ε n) / 2 * ((∫ x, a n x * G x ^ 2) + ∫ x, χ x ^ 2) := by
            rw [integral_const_mul, integral_add (hsq n (hW0 n o)) hχ.integrable_sq]
        _ ≤ _ := by
            have := mL h1 (Real.sqrt_nonneg (ε n))
            linarith
    refine squeeze_zero_norm hb ?_
    have := (Real.continuous_sqrt.tendsto 0).comp hεt
    simpa using this.mul_const (((2 + 4 * C) * h2_N D q + ∫ x, χ x ^ 2) / 2)
  have hall (o : Option (Fin d ⊕ Fin d)) {χ : E d → ℝ} (hχ : MemLp χ 2 volume) :
      Tendsto (fun m => ∫ x, W (σ m) o x * χ x) atTop (𝓝 (∫ x in D.carrier, Z o x * χ x)) := by
    have h1 := (hZl o χ (hχ.restrict _)).add ((hout o hχ).comp hσ.tendsto_atTop)
    rw [add_zero] at h1
    exact h1.congr fun m => integral_add_compl hΩ (h2_int (hWv (σ m) o) hχ)
  have heqs (η : E d → ℝ) (hη : isT univ η) :
      (∫ x in D.carrier, Z none x * η x) + ∑ i, ∫ x in D.carrier, gs i x * pD i η x =
        ∫ x in D.carrier, (q.2.1 x + q.1 x) * η x := by
    have hηm := h2_tm hη volume
    have l1 := (hall none hηm.1).add (tendsto_finsetSum Finset.univ fun i _ =>
      hall (some (Sum.inl i)) (hηm.2 i))
    refine tendsto_nhds_unique l1 (Tendsto.congr (f₁ := fun m => ∫ x, a (σ m) x * f x * η x)
      (fun m => (h2_c1_eq (ha (σ m)).continuous (ha1 (σ m)) hf (hu _) (hg _) (hsol _)
        (hη.1.of_le (by simp)) hη.2.1).symm) ?_)
    have e1 (m : ℕ) : ∫ x, a (σ m) x * f x * η x =
        ∫ x in D.carrier, a (σ m) x * ((q.2.1 x + q.1 x) * η x) := by
      rw [← integral_indicator hΩ]
      refine h2_ic fun x => ?_
      by_cases hx : x ∈ D.carrier
      · simp only [f, indicator_of_mem hx]
        ring
      · simp [f, hx]
    simp only [e1]
    have hi := h2_int hFv (hηm.1.restrict D.carrier)
    refine tendsto_integral_of_dominated_convergence (fun x => ‖(q.2.1 x + q.1 x) * η x‖)
      (fun m => (ha _).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable) hi.norm
      (fun m => .of_forall fun x => ?_) ?_
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha1 _ x)
    · filter_upwards [ae_restrict_mem hΩ] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hone isCompact_singleton (singleton_subset_iff.2 hx)] with m hm
      rw [hm x rfl, one_mul]
  have hae := h2_neumann_unique D h (f := fun x => q.2.1 x + q.1 x) (hZ none)
    (fun i => ⟨hgs i, hgw i⟩) hv hDv heqs fun η hη => by
      have hηm := h2_tm hη (𝓜 D)
      have h1 := heq η hη
      rw [iS _ fun i _ => h2_int (hDv i).1 (hηm.2 i)] at h1
      rw [h1, ← integral_add (h2_int hv hηm.1) (h2_int hF hηm.1)]
      exact h2_ic fun x => by ring
  refine ⟨fun k => ?_, Ts, fun j => ⟨hZ _, fun ψ hψ => ?_, hZB _⟩⟩
  · refine le_trans (le_of_eq ?_) (hZB (some (Sum.inl k)))
    exact iC ((hae k).mono fun x hx => by simp only [← hx, gs])
  · rw [← hTs j ψ hψ]
    refine iC ((ae_all_iff.2 hae).mono fun x hx => ?_)
    simp only [← hx]

private def h2_L2 (D : C2Domain d) (Φ : Q3 d → E d → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ q, h2_Sol D q → MemLp (Φ q) 2 (𝓜 D) ∧
    ∫ x in D.carrier, Φ q x ^ 2 ≤ K * h2_N D q

private def h2_LB (D : C2Domain d) (Φ : Q3 d → E d → ℝ) : Prop :=
  h2_L2 D Φ ∧ ∀ j, ∃ Ψ, h2_L2 D Ψ ∧ ∀ q, h2_Sol D q → isW D.carrier j (Φ q) (Ψ q)

private theorem h2_N_nonneg (D : C2Domain d) (q : Q3 d) :
    0 ≤ h2_N D q := integral_nonneg fun x => by positivity

private theorem h2_L2_F (D : C2Domain d) : h2_L2 D fun q => q.2.1 := by
  refine ⟨1, zero_le_one, fun q hq => ⟨hq.2.1, ?_⟩⟩
  rw [one_mul]
  exact integral_mono hq.2.1.integrable_sq (hq.2.1.integrable_sq.add hq.1.integrable_sq)
    fun x => by simp only [le_add_iff_nonneg_right]; positivity

variable {D : C2Domain d} {Φ Ψ : Q3 d → E d → ℝ}

private theorem h2_La (h1 : h2_L2 D Φ) (h2 : h2_L2 D Ψ) : h2_L2 D fun q x => Φ q x + Ψ q x := by
  obtain ⟨K1, hK1, h1⟩ := h1
  obtain ⟨K2, hK2, h2⟩ := h2
  refine ⟨2 * K1 + 2 * K2, by positivity, fun q hq => ⟨h2_madd (h1 q hq).1 (h2 q hq).1, ?_⟩⟩
  have i1 := (h1 q hq).1.integrable_sq
  have i2 := (h2 q hq).1.integrable_sq
  calc ∫ x in D.carrier, (Φ q x + Ψ q x) ^ 2 ≤
        ∫ x in D.carrier, (2 * Φ q x ^ 2 + 2 * Ψ q x ^ 2) := by
        refine integral_mono (h2_madd (h1 q hq).1 (h2 q hq).1).integrable_sq
          (h2_iadd (i1.const_mul 2) (i2.const_mul 2)) fun x => ?_
        simp only
        nlinarith [sq_nonneg (Φ q x - Ψ q x)]
    _ = 2 * (∫ x in D.carrier, Φ q x ^ 2) + 2 * ∫ x in D.carrier, Ψ q x ^ 2 := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith [(h1 q hq).2, (h2 q hq).2]

private theorem h2_L2_zero : h2_L2 D fun _ _ => 0 := ⟨0, le_rfl, fun _ _ => ⟨MemLp.zero', by simp⟩⟩

private theorem h2_Ls {ι : Type*} (s : Finset ι) {Θ : ι → Q3 d → E d → ℝ} (h : ∀ i, h2_L2 D (Θ i)) :
    h2_L2 D fun q x => ∑ i ∈ s, Θ i q x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h2_L2_zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using h2_La (h i) ih

private theorem h2_bdd_dom (D : C2Domain d) {b : E d → ℝ} (hb : Continuous b) :
    ∃ M : ℝ, ∀ x ∈ D.carrier, |b x| ≤ M := by
  obtain ⟨M, hM⟩ := D.isBounded.isCompact_closure.exists_bound_of_continuousOn hb.continuousOn
  exact ⟨M, fun x hx => hM x (subset_closure hx)⟩

private theorem h2_Lm {b : E d → ℝ} (hb : Continuous b) (h : h2_L2 D Φ) :
    h2_L2 D fun q x => b x * Φ q x := by
  obtain ⟨M, hM⟩ := h2_bdd_dom D hb
  obtain ⟨K, hK, h⟩ := h
  have hΩ : MeasurableSet D.carrier := D.isOpen.measurableSet
  refine ⟨M ^ 2 * K, by positivity, fun q hq => ?_⟩
  have hm : MemLp (fun x => b x * Φ q x) 2 (𝓜 D) := MemLp.of_le_mul (c := M) (h q hq).1
      (hb.aestronglyMeasurable.mul (h q hq).1.aestronglyMeasurable)
      ((ae_restrict_mem hΩ).mono fun x hx => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mR (hM x hx) (norm_nonneg _))
  refine ⟨hm, ?_⟩
  calc ∫ x in D.carrier, (b x * Φ q x) ^ 2 ≤ ∫ x in D.carrier, M ^ 2 * Φ q x ^ 2 := by
        refine setIntegral_mono_on hm.integrable_sq ((h q hq).1.integrable_sq.const_mul _) hΩ
          fun x hx => ?_
        rw [mul_pow]
        exact mR (sq_le_sq' (abs_le.1 (hM x hx)).1 (abs_le.1 (hM x hx)).2) (sq_nonneg _)
    _ ≤ _ := by
        rw [integral_const_mul, mul_assoc]
        exact mL (h q hq).2 (sq_nonneg _)

private theorem h2_Ln (h : h2_L2 D Φ) : h2_L2 D fun q x => -Φ q x := by
  simpa using h2_Lm (b := fun _ => -1) continuous_const h

private theorem h2_Me {q : Q3 d} (h : h2_L2 D Φ) (hq : h2_Sol D q) : MemLp (Φ q) 2 (𝓜 D) := by
  obtain ⟨K, -, h⟩ := h
  exact (h q hq).1

private theorem h2_Ba (h1 : h2_LB D Φ) (h2 : h2_LB D Ψ) : h2_LB D fun q x => Φ q x + Ψ q x := by
  refine ⟨h2_La h1.1 h2.1, fun j => ?_⟩
  obtain ⟨A, hA, hA'⟩ := h1.2 j
  obtain ⟨B, hB, hB'⟩ := h2.2 j
  refine ⟨_, h2_La hA hB, fun q hq ψ hψ => ?_⟩
  have hψm := h2_tm hψ (𝓜 D)
  simp only [add_mul]
  rw [integral_add (h2_int (h2_Me h1.1 hq) (hψm.2 j)) (h2_int (h2_Me h2.1 hq) (hψm.2 j)),
    integral_add (h2_int (h2_Me hA hq) hψm.1) (h2_int (h2_Me hB hq) hψm.1),
    hA' q hq ψ hψ, hB' q hq ψ hψ, neg_add]

private theorem h2_LB_zero : h2_LB D fun _ _ => 0 :=
  ⟨h2_L2_zero, fun _ => ⟨_, h2_L2_zero, fun _ _ _ _ => by simp⟩⟩

private theorem h2_LB_sum {ι : Type*} (s : Finset ι)
    {Θ : ι → Q3 d → E d → ℝ} (h : ∀ i, h2_LB D (Θ i)) :
    h2_LB D fun q x => ∑ i ∈ s, Θ i q x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h2_LB_zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using h2_Ba (h i) ih

private theorem h2_Bm {b : E d → ℝ} (hb : C¹ b) (h : h2_LB D Φ) :
    h2_LB D fun q x => b x * Φ q x := by
  refine ⟨h2_Lm hb.continuous h.1, fun j => ?_⟩
  obtain ⟨A, hA, hA'⟩ := h.2 j
  have t1 := h2_Lm (h2_pd_cont hb j) h.1
  have t2 := h2_Lm hb.continuous hA
  refine ⟨_, h2_La t1 t2, fun q hq ψ hψ => ?_⟩
  have hψm := h2_tm hψ (𝓜 D)
  have hψ1 : C¹ ψ := hψ.1.of_le (by simp)
  have h0 := h2_c1_test D.isOpen (h2_Me h.1 hq) (h2_Me hA hq) (hA' q hq) (hb.mul hψ1)
    hψ.2.1.mul_left ((tsupport_mul_subset_right (f := b)).trans hψ.2.2)
  have i1 := h2_int (h2_Me t1 hq) hψm.1
  have i2 := h2_int (h2_Me t2 hq) hψm.1
  have i3 := h2_int (h2_Me (h2_Lm hb.continuous h.1) hq) (hψm.2 j)
  have e1 : ∫ x in D.carrier, Φ q x * pD j (fun y => b y * ψ y) x =
      (∫ x in D.carrier, pD j b x * Φ q x * ψ x) + ∫ x in D.carrier, b x * Φ q x * pD j ψ x := by
    rw [← integral_add i1 i3]
    refine h2_ic fun x => ?_
    simp only [h2_pd_mul hb hψ1 j x]
    ring
  have e2 : ∫ x in D.carrier, A q x * (b x * ψ x) = ∫ x in D.carrier, b x * A q x * ψ x :=
    h2_ic fun x => by ring
  have h0' : ∫ x in D.carrier, Φ q x * pD j (fun y => b y * ψ y) x =
      -∫ x in D.carrier, A q x * (b x * ψ x) := h0
  rw [e1, e2] at h0'
  simp only [add_mul]
  rw [integral_add i1 i2]
  linarith

private theorem h2_Bc (h : h2_LB D Φ) (he : ∀ q, ∀ x ∈ D.carrier, Φ q x = Ψ q x) : h2_LB D Ψ := by
  have hΩ : MeasurableSet D.carrier := D.isOpen.measurableSet
  have hae (q) : Φ q =ᵐ[𝓜 D] Ψ q := (ae_restrict_mem hΩ).mono fun x hx => he q x hx
  obtain ⟨⟨K, hK, h1⟩, h2⟩ := h
  refine ⟨⟨K, hK, fun q hq => ⟨(h1 q hq).1.ae_eq (hae q), ?_⟩⟩, fun j => ?_⟩
  · refine le_trans (le_of_eq ?_) (h1 q hq).2
    exact iC ((hae q).mono fun x hx => by simp only [hx])
  · obtain ⟨A, hA, hA'⟩ := h2 j
    refine ⟨A, hA, fun q hq ψ hψ => ?_⟩
    rw [← hA' q hq ψ hψ]
    exact iC ((hae q).mono fun x hx => by simp only [hx])

private theorem h2_LB_of {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : VS D 0 V) {X : Fin d → E d → ℝ} (hX : ∀ k, C¹ (X k))
    (hXc : ∀ k, hCS (X k)) {δ : ℝ} (hδ : 0 < δ)
    (htan : ∀ ε, 0 < ε → ε ≤ δ → ∀ x, ∑ k, X k x * pD k (h2_a D ε) x = 0) :
    (∀ k, h2_L2 D fun q => q.2.2 k) ∧ h2_LB D fun q x => ∑ k, X k x * q.2.2 k x := by
  classical
  obtain ⟨K, hK, hq⟩ := h2_tang D h hX hXc hδ htan
  have h1 (k : Fin d) : h2_L2 D fun q => q.2.2 k :=
    ⟨K, hK, fun q h => ⟨(h.2.2.1 k).1, (hq q h).1 k⟩⟩
  refine ⟨h1, h2_Ls _ fun k => h2_Lm (hX k).continuous (h1 k), fun j => ?_⟩
  choose T hT using fun q h => (hq q h).2
  refine ⟨fun q => if h : h2_Sol D q then T q h j else 0, ⟨K, hK, fun q h => ?_⟩, fun q h => ?_⟩
  · simp only [h, dite_true]
    exact ⟨(hT q h j).1, (hT q h j).2.2⟩
  · simp only [h, dite_true]
    exact (hT q h j).2.1

private theorem h2_cu {U K : Set (E d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ζ : E d → ℝ, isT U ζ ∧ ∀ x ∈ K, ζ x = 1 := by
  obtain ⟨φ, -, hsupp, hone⟩ := testFunction_partitionOfUnity (ι := Unit) hK
    (U := fun _ => (⟨U, hU⟩ : TopologicalSpace.Opens (E d)))
    fun x hx => mem_iUnion.2 ⟨(), hKU hx⟩
  exact ⟨φ (), ⟨(φ ()).contDiff, (φ ()).hasCompactSupport, hsupp ()⟩,
    fun x hx => by simpa using hone x hx⟩

private theorem h2_c1_neumann (D : C2Domain d) {q : Q3 d}
    (hq : h2_Sol D q) {χ : E d → ℝ} (hχ : C¹ χ) (hc : hCS χ) :
    ∑ i, ∫ x in D.carrier, q.2.2 i x * pD i χ x = ∫ x in D.carrier, q.2.1 x * χ x := by
  obtain ⟨φ, hφ, h1, h2⟩ := h2_ca isOpen_univ hχ hc (subset_univ _)
  have hχm := h2_c1_memLp hχ hc (𝓜 D)
  have hφm := fun m => h2_tm (hφ m) (𝓜 D)
  have l1 := tendsto_finsetSum Finset.univ fun i _ => h2_pair (hq.2.2.1 i).1 (hχm.2 i)
    (fun m => (hφm m).2 i) (h2_rt (h2 i))
  have l2 := h2_pair hq.2.1 hχm.1 (fun m => (hφm m).1) (h2_rt h1)
  refine tendsto_nhds_unique l1 (Tendsto.congr (fun m => ?_) l2)
  rw [← hq.2.2.2 _ (hφ m), iS _ fun i _ => h2_int (hq.2.2.1 i).1 ((hφm m).2 i)]

private theorem h2_LB_normal (D : C2Domain d) (hDv : ∀ k, h2_L2 D fun q => q.2.2 k)
    (hw : ∀ i j, h2_LB D fun q x =>
      pD i D.ρ x * q.2.2 j x - pD j D.ρ x * q.2.2 i x) :
    h2_LB D fun q x => ∑ a, pD a D.ρ x * q.2.2 a x := by
  have hn := h2_n D
  refine ⟨h2_Ls _ fun a => h2_Lm (hn a).continuous (hDv a), fun j => ?_⟩
  choose T hT hTw using fun i j => (hw i j).2
  have r1 := h2_Lm (hn j).continuous (h2_L2_F D)
  have r2 (a : Fin d) := h2_Lm (h2_pd_cont (hn a) j) (hDv a)
  have r3 (a : Fin d) := h2_Lm (h2_pd_cont (hn a) a) (hDv j)
  have r4 (a : Fin d) := h2_Lm (h2_pd_cont (hn j) a) (hDv a)
  have r5 (a : Fin d) := h2_La (h2_La (h2_Ln (r2 a)) (r3 a)) (h2_La (h2_Ln (r4 a)) (hT j a a))
  refine ⟨_, h2_Ln (h2_La r1 (h2_Ls Finset.univ r5)), fun q hq ψ hψ => ?_⟩
  have hψm := h2_tm hψ (𝓜 D)
  have hψ1 : C¹ ψ := hψ.1.of_le (by simp)
  have hs (a : Fin d) : tsupport (fun y => pD a D.ρ y * ψ y) ⊆ D.carrier :=
    (tsupport_mul_subset_right (f := pD a D.ρ)).trans hψ.2.2
  have hcs (a : Fin d) : hCS (fun y => pD a D.ρ y * ψ y) := hψ.2.1.mul_left
  have hP (a : Fin d) := h2_c1_memLp ((hn a).mul hψ1) (hcs a) (𝓜 D)
  have sym (a : Fin d) := h2_symm D.isOpen (fun i => (hq.2.2.1 i).1) (fun i => (hq.2.2.1 i).2) j a
    ((hn a).mul hψ1) (hcs a) (hs a)
  have neu := h2_c1_neumann D hq ((hn j).mul hψ1) (hcs j)
  have m (a : Fin d) := (hq.2.2.1 a).1
  have hone (a : Fin d) : ∫ x in D.carrier, pD a D.ρ x * q.2.2 a x * pD j ψ x =
      (∫ x in D.carrier, q.2.2 a x * pD a (fun y => pD j D.ρ y * ψ y) x) +
        ∫ x in D.carrier, (-(pD j (pD a D.ρ) x * q.2.2 a x) + pD a (pD a D.ρ) x * q.2.2 j x +
          (-(pD a (pD j D.ρ) x * q.2.2 a x) + T j a a q x)) * ψ x := by
    have hTq := hTw j a a q hq ψ hψ
    have i1 := h2_int (h2_Me (h2_Lm (hn a).continuous (hDv a)) hq) (hψm.2 j)
    have i2 := h2_int (m a) ((hP a).2 j)
    have i3 := h2_int (m j) ((hP a).2 a)
    have i4 := h2_int (m a) ((hP j).2 a)
    have i5 := h2_int (h2_Me (r5 a) hq) hψm.1
    have i6 := h2_int (h2_Me (hT j a a) hq) hψm.1
    have i7 := h2_int (h2_Me (hw j a).1 hq) (hψm.2 a)
    have e : ∫ x in D.carrier, (pD a D.ρ x * q.2.2 a x * pD j ψ x -
        q.2.2 a x * pD j (fun y => pD a D.ρ y * ψ y) x +
        (q.2.2 j x * pD a (fun y => pD a D.ρ y * ψ y) x) -
        (q.2.2 a x * pD a (fun y => pD j D.ρ y * ψ y) x) -
        ((-(pD j (pD a D.ρ) x * q.2.2 a x) + pD a (pD a D.ρ) x * q.2.2 j x +
          (-(pD a (pD j D.ρ) x * q.2.2 a x) + T j a a q x)) * ψ x) +
        T j a a q x * ψ x +
        (pD j D.ρ x * q.2.2 a x - pD a D.ρ x * q.2.2 j x) * pD a ψ x) = 0 := by
      refine (h2_ic fun x => ?_).trans (integral_zero _ _)
      simp only [h2_pd_mul (hn a) hψ1, h2_pd_mul (hn j) hψ1]
      ring
    have s1 := h2_isub i1 i2
    have s2 := h2_iadd s1 i3
    have s3 := h2_isub s2 i4
    have s4 := h2_isub s3 i5
    rw [integral_add (h2_iadd s4 i6) i7, integral_add s4 i6, integral_sub s3 i5,
      integral_sub s2 i4, integral_add s1 i3, integral_sub i1 i2] at e
    have sym' := sym a
    linarith
  have i5 (a : Fin d) := h2_int (h2_Me (r5 a) hq) hψm.1
  have i8 := h2_int (h2_Me r1 hq) hψm.1
  simp only [sum_mul, neg_mul (_ + _), integral_neg, neg_neg, add_mul (_ * _) (∑ _, _)]
  rw [iS _ fun a _ =>
    h2_int (h2_Me (h2_Lm (hn a).continuous (hDv a)) hq) (hψm.2 j),
    integral_add i8 (jS _ fun a _ => i5 a), iS _ fun a _ => i5 a,
    sum_congr rfl fun a _ => hone a, sum_add_distrib, neu]
  congr 1
  exact h2_ic fun x => by ring

private theorem h2_LB_grad (D : C2Domain d)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : VS D 0 V) (i : Fin d) : h2_LB D fun q => q.2.2 i := by
  have hn := h2_n D
  have hKc : IsCompact (closure D.carrier) := D.isBounded.isCompact_closure
  obtain ⟨ζ, hζ, hζ1⟩ := h2_cu hKc isOpen_univ (subset_univ _)
  have hXt (a b k : Fin d) : C¹ fun x => ζ x *
      ((if k = b then pD a D.ρ x else 0) - if k = a then pD b D.ρ x else 0) := by
    refine (hζ.1.of_le (by simp)).mul (ContDiff.sub ?_ ?_)
    · by_cases hk : k = b <;> simp only [hk, ite_true, ite_false, hn a, contDiff_const]
    · by_cases hk : k = a <;> simp only [hk, ite_true, ite_false, hn b, contDiff_const]
  have ht (a b : Fin d) := h2_LB_of h (hXt a b) (fun k => hζ.2.1.mul_right) one_pos
    fun ε _ _ x => by
      obtain ⟨c, hc⟩ := h2_a_pd D ε x
      simp only [hc, mul_sub, sub_mul, mul_ite, ite_mul, mul_zero, zero_mul,
        sum_sub_distrib, sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  have hDv : ∀ k, h2_L2 D fun q => q.2.2 k := (ht i i).1
  have hw (a b : Fin d) : h2_LB D fun q x =>
      pD a D.ρ x * q.2.2 b x - pD b D.ρ x * q.2.2 a x := by
    refine h2_Bc (ht a b).2 fun q x hx => ?_
    simp only [hζ1 x (subset_closure hx), one_mul, sub_mul, ite_mul, zero_mul,
      sum_sub_distrib, sum_ite_eq', Finset.mem_univ, ite_true]
  let Z : Set (E d) := closure D.carrier ∩ {x | fderiv ℝ D.ρ x = 0}
  have hZc : IsCompact Z := hKc.inter_right
    (isClosed_eq (D.contDiff_ρ.continuous_fderiv (by norm_num)) continuous_const)
  have hZD : Z ⊆ D.carrier := by
    intro x hx
    have h1 : D.ρ x ≤ 0 := by
      refine closure_minimal (t := {x | D.ρ x ≤ 0}) (fun y hy => ?_)
        (isClosed_le D.contDiff_ρ.continuous continuous_const) hx.1
      rw [D.carrier_eq] at hy
      have hy' : D.ρ y < 0 := hy
      exact hy'.le
    rw [D.carrier_eq]
    exact lt_of_le_of_ne h1 fun h0 => D.fderiv_ne_zero x h0 hx.2
  obtain ⟨ξ, hξ, hξ1⟩ := h2_cu hZc D.isOpen hZD
  obtain ⟨r, hr, hrS⟩ := h2_neg D hξ.2.1.isCompact hξ.2.2
  have hint : h2_LB D fun q x => ξ x * q.2.2 i x := by
    have hX (k : Fin d) : C¹ fun x => ξ x * (if k = i then (1 : ℝ) else 0) :=
      (hξ.1.of_le (by simp)).mul contDiff_const
    refine h2_Bc (h2_LB_of h hX (fun k => hξ.2.1.mul_right) hr fun ε h0 hε x => ?_).2
      fun q x _ => ?_
    · refine sum_eq_zero fun k _ => ?_
      by_cases hx : x ∈ tsupport ξ
      · have hev : h2_a D ε =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [D.contDiff_ρ.continuous.continuousAt.eventually
            (gt_mem_nhds (hrS x hx))] with y hy
          exact h2_a_in D h0 (by linarith)
        simp [partialDeriv, hev.fderiv_eq]
      · simp only [zS hx, zero_mul]
    · simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq',
        Finset.mem_univ, ite_true]
  let q₀ : E d → ℝ := fun x => ξ x ^ 2 + ∑ a, pD a D.ρ x ^ 2
  have hq₀ : C¹ q₀ := ((hξ.1.of_le (by simp)).pow 2).add (ContDiff.sum fun a _ => (hn a).pow 2)
  have hq₀0 (x : E d) : 0 ≤ q₀ x := add_nonneg (sq_nonneg _) (sum_nonneg fun a _ => sq_nonneg _)
  have hpos : closure D.carrier ⊆ {x | 0 < q₀ x} := by
    refine fun x hx => lt_of_le_of_ne (hq₀0 x) fun he => ?_
    have h2 : 0 ≤ ∑ a, pD a D.ρ x ^ 2 := sum_nonneg fun a _ => sq_nonneg _
    have he : 0 = ξ x ^ 2 + ∑ a, pD a D.ρ x ^ 2 := he
    have h3 : ∑ a, pD a D.ρ x ^ 2 = 0 := by linarith [sq_nonneg (ξ x)]
    have h4 := (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 h3
    have h0 : fderiv ℝ D.ρ x = 0 := ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun a => by
        simpa [partialDeriv] using h4 a (Finset.mem_univ a))
    rw [hξ1 x ⟨hx, h0⟩] at he
    linarith
  obtain ⟨θ, hθ, hθ1⟩ := h2_cu hKc (isOpen_lt continuous_const hq₀.continuous) hpos
  have hθ' : C¹ θ := hθ.1.of_le (by simp)
  have hQ0 (x : E d) : q₀ x + (1 - θ x) ^ 2 ≠ 0 := by
    by_cases hx : 0 < q₀ x
    · positivity
    · have : θ x = 0 := zS fun h => hx (hθ.2.2 h)
      rw [this]
      have := hq₀0 x
      positivity
  have hQ : C¹ fun x => (q₀ x + (1 - θ x) ^ 2)⁻¹ :=
    (hq₀.add ((contDiff_const.sub hθ').pow 2)).inv hQ0
  have hz := h2_LB_normal D hDv hw
  have hsum := h2_Ba (h2_Bm (hξ.1.of_le (by simp)) hint)
    (h2_Ba (h2_LB_sum Finset.univ fun a => h2_Bm (hn a) (hw a i)) (h2_Bm (hn i) hz))
  refine h2_Bc (h2_Bm hQ hsum) fun q x hx => ?_
  have e1 : (1 - θ x) = 0 := by rw [hθ1 x (subset_closure hx), sub_self]
  have hq0 : q₀ x ≠ 0 := by
    have := hQ0 x
    rwa [e1, zero_pow two_ne_zero, add_zero] at this
  rw [e1, zero_pow two_ne_zero, add_zero, inv_mul_eq_iff_eq_mul₀ hq0]
  simp only [q₀, add_mul, sum_mul, mul_sum, ← sum_add_distrib]
  congr 1
  · ring
  · exact sum_congr rfl fun a _ => by ring

private theorem h2_neumann (D : C2Domain d) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [CompleteSpace V] (h : VS D 0 V) :
    ∃ C : ℝ, ∀ (v F : E d → ℝ) (Dv : Fin d → E d → ℝ), MemLp v 2 (𝓜 D) → MemLp F 2 (𝓜 D) →
      (∀ i, MemLp (Dv i) 2 (𝓜 D) ∧ isW D.carrier i v (Dv i)) →
      (∀ η : E d → ℝ, isT univ η →
        ∫ x in D.carrier, ∑ i, Dv i x * pD i η x = ∫ x in D.carrier, F x * η x) →
      ∀ i j, ∃ G : E d → ℝ, MemLp G 2 (𝓜 D) ∧ isW D.carrier j (Dv i) G ∧
        ∫ x in D.carrier, G x ^ 2 ≤ C * ∫ x in D.carrier, (F x ^ 2 + v x ^ 2) := by
  choose Ψ hΨ hw using fun i => (h2_LB_grad D h i).2
  choose K hK hKb using hΨ
  refine ⟨∑ i, ∑ j, K i j, fun v F Dv hv hF hDv heq i j => ?_⟩
  have hq : h2_Sol D (v, F, Dv) := ⟨hv, hF, hDv, heq⟩
  refine ⟨Ψ i j (v, F, Dv), (hKb i j _ hq).1, hw i j _ hq, (hKb i j _ hq).2.trans ?_⟩
  refine mR ?_ (h2_N_nonneg D (v, F, Dv))
  exact (single_le_sum (f := fun j => K i j) (fun j _ => hK i j) (Finset.mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, K i j) (fun i _ => sum_nonneg fun j _ =>
      hK i j) (Finset.mem_univ i))

end H2

/-! ### The space `H¹(Ω)` as a Hilbert space -/

section Vsp

open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace Convolution Manifold
open ContinuousLinearMap (lsmul)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

variable {d : ℕ}

/-- The square of an average is at most the supremum of the squares, integrated over a second
variable. -/
private lemma vs_avg {Q : Type*} [MeasurableSpace Q] {π : Measure Q} [IsProbabilityMeasure π]
    {μ : Measure (E d)} [IsFiniteMeasure μ] {g : E d → Q → ℝ} {K L : ℝ}
    (hm : Measurable (Function.uncurry g)) (hb : ∀ᵐ p ∂π, ∀ x, |g x p| ≤ L)
    (hK : ∀ᵐ p ∂π, ∫ x, g x p ^ 2 ∂μ ≤ K) :
    ∫ x, (∫ p, g x p ∂π) ^ 2 ∂μ ≤ K := by
  have hsec (x : E d) : Measurable (g x) := hm.of_uncurry_left
  have i1 (x : E d) : Integrable (g x) π :=
    Integrable.of_bound (hsec x).aestronglyMeasurable L (hb.mono fun p hp => hp x)
  have hb2 : ∀ᵐ p ∂π, ∀ x, ‖g x p ^ 2‖ ≤ L ^ 2 := hb.mono fun p hp x => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp x) 2
  have i2 (x : E d) : Integrable (fun p => g x p ^ 2) π :=
    Integrable.of_bound ((hsec x).pow_const 2).aestronglyMeasurable (L ^ 2)
      (hb2.mono fun p hp => hp x)
  have i3 : Integrable (Function.uncurry fun x p => g x p ^ 2) (μ.prod π) :=
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (L ^ 2)
      ((Measure.quasiMeasurePreserving_snd.ae hb2).mono fun z hz => hz z.1)
  have hjen (x : E d) : (∫ p, g x p ∂π) ^ 2 ≤ ∫ p, g x p ^ 2 ∂π := by
    have h0 : 0 ≤ ∫ p, (g x p - ∫ q, g x q ∂π) ^ 2 ∂π := integral_nonneg fun p => sq_nonneg _
    have h1 : ∫ p, (g x p - ∫ q, g x q ∂π) ^ 2 ∂π =
        ∫ p, g x p ^ 2 ∂π - (∫ p, g x p ∂π) ^ 2 := by
      have he : (fun p => (g x p - ∫ q, g x q ∂π) ^ 2) = (fun p => g x p ^ 2) -
          (fun p => (2 * ∫ q, g x q ∂π) * g x p) + fun _ => (∫ q, g x q ∂π) ^ 2 := by
        funext p
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      rw [he, integral_add' ((i2 x).sub ((i1 x).const_mul _)) (integrable_const _),
        integral_sub' (i2 x) ((i1 x).const_mul _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      ring
    linarith
  calc ∫ x, (∫ p, g x p ∂π) ^ 2 ∂μ ≤ ∫ x, ∫ p, g x p ^ 2 ∂π ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) i3.integral_prod_left
          (ae_of_all _ hjen)
    _ = ∫ p, ∫ x, g x p ^ 2 ∂μ ∂π := integral_integral_swap i3
    _ ≤ ∫ _, K ∂π := integral_mono_ae i3.integral_prod_right (integrable_const _) hK
    _ = K := by simp

private lemma vs_shift {U Ω : Set (E d)}
    {h : E d → ℝ} (h0 : ∀ x, 0 ≤ h x) (hi : Integrable h) {a : E d} (ha : ∀ x ∈ U, x + a ∈ Ω) :
    ∫ x in U, h (x + a) ≤ ∫ x in Ω, h x := by
  have hmp : MeasurePreserving (· + a) (volume : Measure (E d)) volume :=
    measurePreserving_add_right volume a
  have he := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight a).measurableEmbedding h Ω
  rw [← he]
  exact setIntegral_mono_set ((hmp.integrable_comp hi.aestronglyMeasurable).mpr hi).integrableOn
    (ae_of_all _ fun x => h0 _) (Eventually.of_forall ha)

private lemma vs_fderiv_sq (η : E d → ℝ) (x w : E d) :
    fderiv ℝ η x w ^ 2 ≤ ‖w‖ ^ 2 * ∑ i, partialDeriv i η x ^ 2 := by
  have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w]
    simp
  have he : fderiv ℝ η x w = ∑ i, w i * partialDeriv i η x := by
    conv_lhs => rw [hw]
    simp [map_sum, partialDeriv]
  rw [he, EuclideanSpace.norm_sq_eq]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => w i)
    (fun i => partialDeriv i η x)

private lemma vs_partial_cont {η : E d → ℝ} (hη : IsTestFunctionOn univ η) (i : Fin d) :
    Continuous (partialDeriv i η) ∧ HasCompactSupport (partialDeriv i η) :=
  ⟨(hη.1.continuous_fderiv (by simp)).clm_apply continuous_const,
    hη.2.1.fderiv_apply (𝕜 := ℝ) _⟩

/-- The uniform probability measure on the closed ball of radius `c` at the origin. -/
private noncomputable def vs_pi (d : ℕ) (c : ℝ) : Measure (E d) :=
  (volume (Metric.closedBall (0 : E d) c))⁻¹ • volume.restrict (Metric.closedBall (0 : E d) c)

private lemma vs_pi_prob {c : ℝ} (hc : 0 < c) : IsProbabilityMeasure (vs_pi d c) := by
  refine ⟨?_⟩
  rw [vs_pi, _root_.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Metric.measure_closedBall_pos volume _ hc).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne

/-- Averages over balls shifted inwards approximate a smooth function with a rate depending only
on its gradient. -/
private lemma vs_local {U Ω : Set (E d)} (hUb : volume U < ⊤) {v : E d}
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hin : ∀ x ∈ U, ∀ r ∈ Ioc 0 ε, Metric.closedBall (x + r • v) (r * c) ⊆ Ω)
    {η : E d → ℝ} (hη : IsTestFunctionOn univ η) :
    ∫ x in U, (∫ y, η (x + ε • (v + y)) ∂(vs_pi d c) - η x) ^ 2 ≤
      (ε * (‖v‖ + c)) ^ 2 * ∫ x in Ω, ∑ i, partialDeriv i η x ^ 2 := by
  have := vs_pi_prob (d := d) hc
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hUb⟩
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  let π := (vs_pi d c).prod (volume.restrict (Ioc (0 : ℝ) 1))
  let g (x : E d) (p : E d × ℝ) : ℝ := fderiv ℝ η (x + (ε * p.2) • (v + p.1)) (ε • (v + p.1))
  have hfd : Continuous (fderiv ℝ η) := hη.1.continuous_fderiv (by simp)
  have hgc : Continuous (Function.uncurry g) := by
    change Continuous fun q : E d × E d × ℝ =>
      fderiv ℝ η (q.1 + (ε * q.2.2) • (v + q.2.1)) (ε • (v + q.2.1))
    exact (hfd.comp (by fun_prop)).clm_apply (by fun_prop)
  obtain ⟨B, hB⟩ := (hη.2.1.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hfd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hball : ∀ᵐ p ∂π, p.1 ∈ Metric.closedBall (0 : E d) c ∧ p.2 ∈ Ioc (0 : ℝ) 1 := by
    have h1 : ∀ᵐ y ∂(vs_pi d c), y ∈ Metric.closedBall (0 : E d) c :=
      Measure.ae_smul_measure (ae_restrict_mem Metric.isClosed_closedBall.measurableSet) _
    have h2 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), s ∈ Ioc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    exact (Measure.quasiMeasurePreserving_fst.ae h1).and
      (Measure.quasiMeasurePreserving_snd.ae h2)
  have hnorm {y : E d} (hy : y ∈ Metric.closedBall (0 : E d) c) :
      ‖ε • (v + y)‖ ≤ ε * (‖v‖ + c) := by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (by linarith [mem_closedBall_zero_iff.mp hy])) hε.le
  have hsum : Continuous fun x => ∑ i, partialDeriv i η x ^ 2 :=
    continuous_finsetSum _ fun i _ => (vs_partial_cont hη i).1.pow 2
  have hsumi : Integrable (fun x => ∑ i, partialDeriv i η x ^ 2) (volume : Measure (E d)) :=
    integrable_finsetSum _ fun i _ =>
      Continuous.integrable_of_hasCompactSupport (f := fun x => partialDeriv i η x ^ 2)
        ((vs_partial_cont hη i).1.pow 2)
        ((vs_partial_cont hη i).2.comp_left (g := fun r : ℝ => r ^ 2) (by simp))
  have key := vs_avg (π := π) (μ := volume.restrict U) (g := g)
    (K := (ε * (‖v‖ + c)) ^ 2 * ∫ x in Ω, ∑ i, partialDeriv i η x ^ 2)
    (L := B * (ε * (‖v‖ + c))) hgc.measurable
    (hball.mono fun p hp x => ((fderiv ℝ η _).le_opNorm _).trans
      (mul_le_mul (hB _) (hnorm hp.1) (norm_nonneg _) hB0))
    (hball.mono fun p hp => by
      have hmem : ∀ x ∈ U, x + (ε * p.2) • (v + p.1) ∈ Ω := fun x hx => by
        refine hin x hx (ε * p.2) ⟨mul_pos hε hp.2.1, mul_le_of_le_one_right hε.le hp.2.2⟩ ?_
        rw [Metric.mem_closedBall, dist_eq_norm, smul_add, ← add_assoc, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg (mul_pos hε hp.2.1).le]
        exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hp.1)
          (mul_pos hε hp.2.1).le
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (vs_shift
        (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _) hsumi hmem) (sq_nonneg _))
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
        (((hsumi.comp_add_right _).integrableOn).const_mul _) (ae_of_all _ fun x => ?_)
      refine (vs_fderiv_sq η _ _).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hnorm hp.1) 2)
        (Finset.sum_nonneg fun i _ => sq_nonneg _)))
  refine le_trans (le_of_eq ?_) key
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  obtain ⟨B', hB'⟩ := hη.2.1.exists_bound_of_continuous hη.1.continuous
  have hgi : Integrable (g x) π := Integrable.of_bound
    (hgc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (B * (ε * (‖v‖ + c))) (hball.mono fun p hp => ((fderiv ℝ η _).le_opNorm _).trans
      (mul_le_mul (hB _) (hnorm hp.1) (norm_nonneg _) hB0))
  have hin2 (y : E d) : ∫ s in Ioc (0 : ℝ) 1, g x (y, s) = η (x + ε • (v + y)) - η x := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => η (x + (ε * s) • (v + y)))
        (g x (y, s)) s := fun s _ => by
      have h1 : HasDerivAt (fun s : ℝ => x + (ε * s) • (v + y)) (ε • (v + y)) s := by
        simpa using (((hasDerivAt_id s).const_mul ε).smul_const (v + y)).const_add x
      exact ((hη.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hgc.comp (by fun_prop : Continuous fun s : ℝ => (x, y, s))).intervalIntegrable _ _)]
    simp
  have he : ∫ p, g x p ∂π = ∫ y, η (x + ε • (v + y)) ∂(vs_pi d c) - η x := by
    rw [integral_prod _ hgi]
    simp_rw [hin2]
    rw [integral_sub _ (integrable_const _), integral_const, probReal_univ, one_smul]
    exact Integrable.of_bound (hη.1.continuous.comp (by fun_prop)).aestronglyMeasurable B'
      (ae_of_all _ fun y => hB' _)
  exact congrArg (· ^ 2) he.symm

open scoped Pointwise in
/-- The average over a shifted ball as an integral over that ball. -/
private lemma vs_avg_eq {c ε : ℝ} (hε : 0 < ε) (v x : E d) (η : E d → ℝ) :
    ∫ y, η (x + ε • (v + y)) ∂(vs_pi d c) =
      ((volume (Metric.closedBall (0 : E d) c))⁻¹).toReal * (ε ^ Module.finrank ℝ (E d))⁻¹ *
        ∫ z in Metric.closedBall (x + ε • v) (ε * c), η z := by
  rw [vs_pi, integral_smul_measure, smul_eq_mul, mul_assoc]
  congr 1
  have h1 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (E d))
    (fun z => η (x + ε • v + z)) (Metric.closedBall (0 : E d) c) hε
  have h2 : ε • Metric.closedBall (0 : E d) c = Metric.closedBall (0 : E d) (ε * c) := by
    rw [smul_closedBall' hε.ne', smul_zero, Real.norm_of_nonneg hε.le]
  have h3 := (measurePreserving_add_left (volume : Measure (E d))
    (x + ε • v)).setIntegral_preimage_emb (MeasurableEquiv.addLeft (x + ε • v)).measurableEmbedding
    η (Metric.closedBall (x + ε • v) (ε * c))
  have h4 : (x + ε • v + ·) ⁻¹' Metric.closedBall (x + ε • v) (ε * c) =
      Metric.closedBall (0 : E d) (ε * c) := by
    ext z
    simp [Metric.mem_closedBall, dist_eq_norm]
  rw [h4] at h3
  rw [h2, smul_eq_mul, h3] at h1
  rw [← h1]
  simp only [smul_add, add_assoc]

/-- On a set from which the domain can be reached by shifted balls, a sequence of test functions
that is bounded in `H¹(Ω)` and tends weakly to zero in `L²(Ω)` tends to zero in `L²`. -/
private lemma vs_key_local {U Ω : Set (E d)} (hUb : volume U < ⊤) (hΩb : volume Ω < ⊤)
    {v : E d} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hU : MeasurableSet U)
    (hin : ∀ x ∈ U, ∀ r ∈ Ioo 0 δ, Metric.closedBall (x + r • v) (r * c) ⊆ Ω)
    {η : ℕ → E d → ℝ} (hη : ∀ n, IsTestFunctionOn univ (η n)) {C : ℝ}
    (hC : ∀ n, ∫ x in Ω, η n x ^ 2 ≤ C)
    (hC' : ∀ n, ∫ x in Ω, ∑ i, partialDeriv i (η n) x ^ 2 ≤ C)
    (hw : ∀ h : E d → ℝ, MemLp h 2 (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, η n x * h x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in U, η n x ^ 2) atTop (𝓝 0) := by
  have fU : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hUb⟩
  have fΩ : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩb⟩
  have hprob := vs_pi_prob (d := d) hc
  have hC0 : 0 ≤ C := (integral_nonneg fun x => sq_nonneg _).trans (hC 0)
  have hsqi (n : ℕ) : Integrable (fun x => η n x ^ 2) (volume : Measure (E d)) :=
    Continuous.integrable_of_hasCompactSupport (f := fun x => η n x ^ 2)
      ((hη n).1.continuous.pow 2)
      ((hη n).2.1.comp_left (g := fun r : ℝ => r ^ 2) (by simp))
  rw [Metric.tendsto_atTop]
  intro a ha
  -- choose the scale of the averages
  let N := ‖v‖ + c
  have hN : 0 < N := add_pos_of_nonneg_of_pos (norm_nonneg v) hc
  obtain ⟨ε, hε, hεδ, hεa⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ 2 * ((ε * N) ^ 2 * C) < a / 2 := by
    have ht : Tendsto (fun ε : ℝ => 2 * ((ε * N) ^ 2 * C)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ => 2 * ((ε * N) ^ 2 * C) := by fun_prop
      have h := this.tendsto 0
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h1, h2⟩ := ((ht.eventually (Iio_mem_nhds (half_pos ha))).and
      (Ioo_mem_nhdsGT hδ)).exists
    exact ⟨ε, h2.1, h2.2, h1⟩
  let A (n : ℕ) (x : E d) : ℝ := ∫ y, η n (x + ε • (v + y)) ∂(vs_pi d c)
  let κ : ℝ := ((volume (Metric.closedBall (0 : E d) c))⁻¹).toReal *
    (ε ^ Module.finrank ℝ (E d))⁻¹
  have hκ : 0 ≤ κ := by positivity
  have hAm (n : ℕ) : StronglyMeasurable (A n) := by
    have hcont : Continuous fun q : E d × E d => η n (q.1 + ε • (v + q.2)) :=
      (hη n).1.continuous.comp (by fun_prop)
    exact hcont.stronglyMeasurable.integral_prod_right'
  have hAeq (n : ℕ) {x : E d} (hx : x ∈ U) : A n x =
      κ * ∫ z in Ω, η n z * (Metric.closedBall (x + ε • v) (ε * c)).indicator 1 z := by
    have h1 : (∫ z in Metric.closedBall (x + ε • v) (ε * c), η n z) =
        ∫ z in Ω, η n z * (Metric.closedBall (x + ε • v) (ε * c)).indicator 1 z := by
      have h2 : (fun z => η n z * (Metric.closedBall (x + ε • v) (ε * c)).indicator 1 z) =
          (Metric.closedBall (x + ε • v) (ε * c)).indicator (η n) := by
        funext z
        by_cases hz : z ∈ Metric.closedBall (x + ε • v) (ε * c) <;> simp [hz]
      rw [h2, setIntegral_indicator Metric.isClosed_closedBall.measurableSet,
        inter_eq_self_of_subset_right (hin x hx ε ⟨hε, hεδ⟩)]
    rw [← h1]
    exact vs_avg_eq hε v x (η n)
  have hAlim {x : E d} (hx : x ∈ U) : Tendsto (fun n => A n x) atTop (𝓝 0) := by
    have hm : MemLp ((Metric.closedBall (x + ε • v) (ε * c)).indicator (1 : E d → ℝ)) 2
        (volume.restrict Ω) :=
      (memLp_const (1 : ℝ)).indicator
        measurableSet_closedBall.nullMeasurableSet
    simpa only [hAeq _ hx, mul_zero] using (hw _ hm).const_mul κ
  let L : ℝ := κ * (volume.real Ω + C)
  have hAb (n : ℕ) {x : E d} (hx : x ∈ U) : |A n x| ≤ L := by
    rw [hAeq n hx, abs_mul, abs_of_nonneg hκ]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ z in Ω, ‖η n z * (Metric.closedBall (x + ε • v) (ε * c)).indicator 1 z‖
        ≤ ∫ z in Ω, (1 + η n z ^ 2) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _)
            ((integrable_const _).add (hsqi n).integrableOn) (ae_of_all _ fun z => ?_)
          simp only [norm_mul, Real.norm_eq_abs]
          have h1 : |(Metric.closedBall (x + ε • v) (ε * c)).indicator (1 : E d → ℝ) z| ≤ 1 := by
            by_cases hz : z ∈ Metric.closedBall (x + ε • v) (ε * c) <;> simp [hz]
          nlinarith [abs_nonneg (η n z), sq_abs (η n z), sq_nonneg (|η n z| - 1)]
      _ = volume.real Ω + ∫ z in Ω, η n z ^ 2 := by
          rw [integral_add (integrable_const _) (hsqi n).integrableOn]
          simp
      _ ≤ volume.real Ω + C := by linarith [hC n]
  have hA2 : Tendsto (fun n => ∫ x in U, A n x ^ 2) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (μ := volume.restrict U)
      (F := fun n x => A n x ^ 2) (f := fun _ => 0) (fun _ => L ^ 2)
      (fun n => ((hAm n).pow 2).aestronglyMeasurable) (integrable_const _)
      (fun n => (ae_restrict_mem hU).mono fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hAb n hx) 2)
      ((ae_restrict_mem hU).mono fun x hx => by simpa using (hAlim hx).pow 2)
    simpa using ht
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp hA2) (a / 4) (by linarith)
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := vs_local (U := U) (Ω := Ω) hUb (v := v) hc hε
    (fun x hx r hr => hin x hx r ⟨hr.1, hr.2.trans_lt hεδ⟩) (hη n)
  have h2 := hn₀ n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)] at h2 ⊢
  have i1 : Integrable (fun x => A n x ^ 2) (volume.restrict U) :=
    Integrable.of_bound ((hAm n).pow 2).aestronglyMeasurable (L ^ 2)
      ((ae_restrict_mem hU).mono fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hAb n hx) 2)
  obtain ⟨B, hB⟩ := (hη n).2.1.exists_bound_of_continuous (hη n).1.continuous
  have i2 : Integrable (fun x => (A n x - η n x) ^ 2) (volume.restrict U) := by
    refine Integrable.of_bound (((hAm n).sub
      (hη n).1.continuous.stronglyMeasurable).pow 2).aestronglyMeasurable ((L + B) ^ 2)
      ((ae_restrict_mem hU).mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hAb n hx) (hB x))) 2
  have h3 : ∫ x in U, η n x ^ 2 ≤
      ∫ x in U, (2 * (A n x - η n x) ^ 2 + 2 * A n x ^ 2) :=
    integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
      ((i2.const_mul 2).add (i1.const_mul 2)) (ae_of_all _ fun x => by
        have := sq_nonneg (2 * A n x - η n x)
        change η n x ^ 2 ≤ 2 * (A n x - η n x) ^ 2 + 2 * A n x ^ 2
        nlinarith)
  rw [integral_add (i2.const_mul 2) (i1.const_mul 2), integral_const_mul, integral_const_mul]
    at h3
  have h4 : (ε * (‖v‖ + c)) ^ 2 * ∫ x in Ω, ∑ i, partialDeriv i (η n) x ^ 2 ≤ (ε * N) ^ 2 * C :=
    mul_le_mul_of_nonneg_left (hC' n) (sq_nonneg _)
  have h5 : ∫ x in U, (A n x - η n x) ^ 2 ≤ (ε * N) ^ 2 * C := h1.trans h4
  linarith

/-- A sequence of test functions that is bounded in `H¹(Ω)` and tends weakly to zero in `L²(Ω)`
tends to zero in `L²(Ω)`. -/
private lemma vs_key (D : C2Domain d) {η : ℕ → E d → ℝ} (hη : ∀ n, IsTestFunctionOn univ (η n))
    {C : ℝ} (hC : ∀ n, ∫ x in D.carrier, η n x ^ 2 ≤ C)
    (hC' : ∀ n, ∫ x in D.carrier, ∑ i, partialDeriv i (η n) x ^ 2 ≤ C)
    (hw : ∀ h : E d → ℝ, MemLp h 2 (volume.restrict D.carrier) →
      Tendsto (fun n => ∫ x in D.carrier, η n x * h x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in D.carrier, η n x ^ 2) atTop (𝓝 0) := by
  have hO := D.isOpen
  have hΩb : volume D.carrier < ⊤ := D.isBounded.measure_lt_top
  choose r hr v c hc δ hδ hcone using fun b : closure D.carrier => dn_cone D b.property
  have hin : ∀ b : closure D.carrier, ∀ x ∈ D.carrier ∩ Metric.ball (b : E d) (r b),
      ∀ ε ∈ Ioo (0 : ℝ) (δ b), Metric.closedBall (x + ε • v b) (ε * (c b / 2)) ⊆ D.carrier := by
    intro b x hx ε hε y hy
    have h1 : ‖ε⁻¹ • (y - x) - v b‖ < c b := by
      have h2 : ε⁻¹ • (y - x) - v b = ε⁻¹ • (y - (x + ε • v b)) := by
        rw [← sub_sub, smul_sub _ (y - x), inv_smul_smul₀ hε.1.ne']
      rw [h2, norm_smul, norm_inv, Real.norm_of_nonneg hε.1.le, inv_mul_lt_iff₀ hε.1]
      have h3 := mem_closedBall_iff_norm.1 hy
      have h4 := mul_lt_mul_of_pos_left (half_lt_self (hc b)) hε.1
      linarith
    have h5 := hcone b x (subset_closure hx.1) hx.2 _ (mem_ball_iff_norm.2 h1) ε ⟨hε.1, hε.2.le⟩
    rwa [smul_inv_smul₀ hε.1.ne', add_sub_cancel] at h5
  obtain ⟨J, hJ⟩ := D.isBounded.isCompact_closure.elim_finite_subcover
    (fun b : closure D.carrier => Metric.ball (b : E d) (r b)) (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩)
  have hloc (b : closure D.carrier) : Tendsto
      (fun n => ∫ x in D.carrier ∩ Metric.ball (b : E d) (r b), η n x ^ 2) atTop (𝓝 0) :=
    vs_key_local ((measure_mono inter_subset_left).trans_lt hΩb) hΩb (half_pos (hc b)) (hδ b)
      (hO.inter Metric.isOpen_ball).measurableSet
      (hin b) hη hC hC' hw
  have hsum := tendsto_finsetSum J fun b _ => hloc b
  simp only [Finset.sum_const_zero] at hsum
  refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hsum
  have hsqi : Integrable (fun x => η n x ^ 2) (volume : Measure (E d)) :=
    Continuous.integrable_of_hasCompactSupport (f := fun x => η n x ^ 2)
      ((hη n).1.continuous.pow 2)
      ((hη n).2.1.comp_left (g := fun r : ℝ => r ^ 2) (by simp))
  have hle : ∀ x ∈ D.carrier, η n x ^ 2 ≤
      ∑ b ∈ J, (Metric.ball (b : E d) (r b)).indicator (fun x => η n x ^ 2) x := by
    intro x hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp (hJ (subset_closure hx))
    obtain ⟨hbJ, hxb⟩ := mem_iUnion.mp hb
    refine le_trans ?_ (Finset.single_le_sum (f := fun b : closure D.carrier =>
      (Metric.ball (b : E d) (r b)).indicator (fun x => η n x ^ 2) x)
      (fun b _ => indicator_nonneg (fun x _ => sq_nonneg _) x) hbJ)
    simp only [indicator_of_mem hxb, le_refl]
  calc ∫ x in D.carrier, η n x ^ 2 ≤ ∫ x in D.carrier,
        ∑ b ∈ J, (Metric.ball (b : E d) (r b)).indicator (fun x => η n x ^ 2) x :=
        setIntegral_mono_on hsqi.integrableOn (integrable_finsetSum _ fun b _ =>
          (hsqi.indicator Metric.isOpen_ball.measurableSet).integrableOn) hO.measurableSet hle
    _ = ∑ b ∈ J, ∫ x in D.carrier ∩ Metric.ball (b : E d) (r b), η n x ^ 2 := by
        rw [integral_finsetSum _ fun b _ =>
          (hsqi.indicator Metric.isOpen_ball.measurableSet).integrableOn]
        exact Finset.sum_congr rfl fun b _ =>
          setIntegral_indicator Metric.isOpen_ball.measurableSet

/-! ### The graph space -/

private lemma vs_test_memLp {m : Measure (E d)} [IsFiniteMeasure m] {η : E d → ℝ}
    (hη : IsTestFunctionOn univ η) : MemLp η 2 m :=
  hη.1.continuous.memLp_of_hasCompactSupport hη.2.1

private lemma vs_test_partial {η : E d → ℝ} (hη : IsTestFunctionOn univ η) (i : Fin d) :
    IsTestFunctionOn univ (partialDeriv i η) :=
  ⟨(hη.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, (vs_partial_cont hη i).2,
    subset_univ _⟩

/-- The space of test functions on `ℝᵈ`. -/
private def vs_tests (d : ℕ) : Submodule ℝ (E d → ℝ) where
  carrier := {η | IsTestFunctionOn univ η}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.1.add h'.2.1, subset_univ _⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, subset_univ _⟩
  smul_mem' _ _ h := ⟨contDiff_const.mul h.1, h.2.1.mul_left, subset_univ _⟩

private noncomputable def vs_L2 (m : Measure (E d)) [IsFiniteMeasure m] :
    vs_tests d →ₗ[ℝ] Lp ℝ 2 m where
  toFun η := (vs_test_memLp η.2).toLp η
  map_add' η η' := MemLp.toLp_add (vs_test_memLp η.2) (vs_test_memLp η'.2)
  map_smul' c η := MemLp.toLp_const_smul c (vs_test_memLp η.2)

private noncomputable def vs_pd (i : Fin d) : vs_tests d →ₗ[ℝ] vs_tests d where
  toFun η := ⟨partialDeriv i η, vs_test_partial η.2 i⟩
  map_add' η η' := by
    ext x
    have h1 := (η.2.1.differentiable (by simp)) x
    have h2 := (η'.2.1.differentiable (by simp)) x
    change fderiv ℝ ((η : E d → ℝ) + (η' : E d → ℝ)) x _ = _
    rw [fderiv_add h1 h2]
    rfl
  map_smul' c η := by
    ext x
    have h1 := (η.2.1.differentiable (by simp)) x
    change fderiv ℝ (c • (η : E d → ℝ)) x _ = _
    rw [fderiv_const_smul h1]
    rfl

/-- The ambient product of `L²` spaces for values, gradients and traces. -/
private noncomputable abbrev vs_X (D : C2Domain d) (S : Measure (E d)) :=
  WithLp 2 (WithLp 2 (HO D × PiLp 2 (fun _ : Fin d => HO D)) × Lp ℝ 2 S)

private lemma vs_inner_gen {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (x y : WithLp 2 (WithLp 2 (A × PiLp 2 (fun _ : Fin d => A)) × B)) :
    ⟪x, y⟫ = ⟪x.fst.fst, y.fst.fst⟫ + ∑ i, ⟪x.fst.snd i, y.fst.snd i⟫ + ⟪x.snd, y.snd⟫ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, PiLp.inner_apply]
  rfl

private lemma vs_tendsto_gen {A : Type*} [NormedAddCommGroup A] {a : ℕ → A} {a' : A}
    {b : ℕ → Fin d → A} {b' : Fin d → A} (ha : Tendsto a atTop (𝓝 a'))
    (hb : ∀ i, Tendsto (fun k => b k i) atTop (𝓝 (b' i))) :
    Tendsto (fun k => (WithLp.toLp 2 (a k, WithLp.toLp 2 (b k)) :
      WithLp 2 (A × PiLp 2 (fun _ : Fin d => A)))) atTop
      (𝓝 (WithLp.toLp 2 (a', WithLp.toLp 2 b'))) :=
  (WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp
    (ha.prodMk_nhds ((PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hb)))

section Graph

variable (D : C2Domain d) (S : Measure (E d)) [IsFiniteMeasure S]

private noncomputable def vs_gr : vs_tests d →ₗ[ℝ] vs_X D S where
  toFun η := WithLp.toLp 2 (WithLp.toLp 2 (vs_L2 (volume.restrict D.carrier) η,
    WithLp.toLp 2 fun i => vs_L2 (volume.restrict D.carrier) (vs_pd i η)), vs_L2 S η)
  map_add' η η' := by simp only [map_add]; rfl
  map_smul' c η := by simp only [map_smul]; rfl

private noncomputable def vs_V : Submodule ℝ (vs_X D S) := (vs_gr D S).range.topologicalClosure

private lemma vs_complete : CompleteSpace (vs_V D S) :=
  (vs_gr D S).range.isClosed_topologicalClosure.completeSpace_coe

private noncomputable def vs_emb : vs_tests d →ₗ[ℝ] vs_V D S :=
  (vs_gr D S).codRestrict _ fun η => (vs_gr D S).range.le_topologicalClosure ⟨η, rfl⟩

private noncomputable def vs_T :
    vs_V D S →L[ℝ] WithLp 2 (HO D × PiLp 2 (fun _ : Fin d => HO D)) :=
  (WithLp.fstL 2 ℝ _ _).comp (vs_V D S).subtypeL

private noncomputable def vs_J : vs_V D S →L[ℝ] HO D := (WithLp.fstL 2 ℝ _ _).comp (vs_T D S)

private noncomputable def vs_G (i : Fin d) : vs_V D S →L[ℝ] HO D :=
  (PiLp.proj 2 (fun _ : Fin d => HO D) i).comp ((WithLp.sndL 2 ℝ _ _).comp (vs_T D S))

private noncomputable def vs_Tr : vs_V D S →L[ℝ] Lp ℝ 2 S :=
  (WithLp.sndL 2 ℝ _ _).comp (vs_V D S).subtypeL

private lemma vs_L2_ae (m : Measure (E d)) [IsFiniteMeasure m] (η : vs_tests d) :
    vs_L2 m η =ᵐ[m] (η : E d → ℝ) := (vs_test_memLp η.2).coeFn_toLp

private lemma vs_J_emb (η : vs_tests d) :
    vs_J D S (vs_emb D S η) = vs_L2 (volume.restrict D.carrier) η := rfl

private lemma vs_G_emb (i : Fin d) (η : vs_tests d) :
    vs_G D S i (vs_emb D S η) = vs_L2 (volume.restrict D.carrier) (vs_pd i η) := rfl

private lemma vs_Tr_emb (η : vs_tests d) : vs_Tr D S (vs_emb D S η) = vs_L2 S η := rfl

private lemma vs_T_emb (η : vs_tests d) : vs_T D S (vs_emb D S η) =
    WithLp.toLp 2 (vs_L2 (volume.restrict D.carrier) η,
      WithLp.toLp 2 fun i => vs_L2 (volume.restrict D.carrier) (vs_pd i η)) := rfl

private lemma vs_inner_eq (v w : vs_V D S) : ⟪v, w⟫ = ⟪vs_J D S v, vs_J D S w⟫ +
    ∑ i, ⟪vs_G D S i v, vs_G D S i w⟫ + ⟪vs_Tr D S v, vs_Tr D S w⟫ := by
  exact vs_inner_gen (v : vs_X D S) (w : vs_X D S)

private lemma vs_norm_eq (v : vs_V D S) : ‖v‖ ^ 2 = ‖vs_J D S v‖ ^ 2 +
    ∑ i, ‖vs_G D S i v‖ ^ 2 + ‖vs_Tr D S v‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using vs_inner_eq D S v v

private lemma vs_emb_dense : DenseRange (vs_emb D S) := by
  intro v
  rw [closure_subtype]
  have h : ((↑) : vs_V D S → vs_X D S) '' range (vs_emb D S) = ((vs_gr D S).range : Set _) := by
    rw [← range_comp]
    rfl
  rw [h]
  exact v.2

variable {D S}

private lemma vs_pair {m : Measure (E d)} {a b : Lp ℝ 2 m} {f g : E d → ℝ}
    (hf : a =ᵐ[m] f) (hg : b =ᵐ[m] g) : ⟪a, b⟫ = ∫ x, f x * g x ∂m := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x hx hy
  simp [hx, hy, mul_comm]

private lemma vs_norm_sq {m : Measure (E d)} {a : Lp ℝ 2 m} {f : E d → ℝ}
    (hf : a =ᵐ[m] f) : ‖a‖ ^ 2 = ∫ x, f x ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, vs_pair hf hf]
  simp only [pow_two]

private lemma vs_trace {C : ℝ} (hS : ∀ η : E d → ℝ, IsTestFunctionOn univ η →
      ∫ x, η x ^ 2 ∂S ≤ C * ∫ x in D.carrier, (η x ^ 2 + ∑ i, partialDeriv i η x ^ 2))
    (v : vs_V D S) :
    ‖vs_Tr D S v‖ ^ 2 ≤ C * (‖vs_J D S v‖ ^ 2 + ∑ i, ‖vs_G D S i v‖ ^ 2) := by
  refine (vs_emb_dense D S).induction_on v (isClosed_le (by fun_prop) (by fun_prop)) fun η => ?_
  have h := hS η η.2
  rw [integral_add (vs_test_memLp η.2).integrable_sq
    (integrable_finsetSum _ fun i _ => (vs_test_memLp (vs_test_partial η.2 i)).integrable_sq),
    integral_finsetSum _ fun i _ => (vs_test_memLp (vs_test_partial η.2 i)).integrable_sq] at h
  rw [vs_J_emb, vs_Tr_emb, vs_norm_sq (vs_L2_ae _ η), vs_norm_sq (vs_L2_ae _ η)]
  simp only [vs_G_emb, vs_norm_sq (vs_L2_ae _ (vs_pd _ η))]
  exact h

private lemma vs_weak (v : vs_V D S) (i : Fin d) :
    IsWeakPartialDerivOn D.carrier i (vs_J D S v) (vs_G D S i v) := by
  intro φ hφ
  let ψ : vs_tests d := ⟨φ, hφ.1, hφ.2.1, subset_univ _⟩
  have hψ := vs_L2_ae (volume.restrict D.carrier) ψ
  have hdψ := vs_L2_ae (volume.restrict D.carrier) (vs_pd i ψ)
  change (∫ x in D.carrier, vs_J D S v x * (vs_pd i ψ : E d → ℝ) x) =
    -∫ x in D.carrier, vs_G D S i v x * (ψ : E d → ℝ) x
  rw [← vs_pair EventuallyEq.rfl hdψ, ← vs_pair EventuallyEq.rfl hψ]
  refine (vs_emb_dense D S).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun χ => ?_
  rw [vs_J_emb, vs_G_emb, vs_pair (vs_L2_ae _ χ) hdψ, vs_pair (vs_L2_ae _ (vs_pd i χ)) hψ]
  have h₁ : (∫ x in D.carrier, (χ : E d → ℝ) x * partialDeriv i φ x) =
      ∫ x, (χ : E d → ℝ) x * partialDeriv i φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
        fun h => hx (hφ.2.2 (tsupport_fderiv_subset ℝ h))
      simp [partialDeriv, this]
  have h₂ : (∫ x in D.carrier, partialDeriv i χ x * φ x) = ∫ x, partialDeriv i χ x * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]
  change (∫ x in D.carrier, (χ : E d → ℝ) x * partialDeriv i φ x) =
    -∫ x in D.carrier, partialDeriv i χ x * φ x
  rw [h₁, h₂]
  have hc := (vs_partial_cont χ.2 i).1
  have hc' := (vs_partial_cont ψ.2 i).1
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hc.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    ((χ.2.1.continuous.mul hc').integrable_of_hasCompactSupport χ.2.2.1.mul_right)
    ((χ.2.1.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport χ.2.2.1.mul_right)
    (fun x _ => (χ.2.1.differentiable (by simp)) x) (fun x _ => (hφ.1.differentiable (by simp)) x)

private lemma vs_weak_zero {U : Set (E d)} (hU : IsOpen U) {g : E d → ℝ}
    {u : E d → ℝ} {i : Fin d} (hg : MemLp g 2 (volume.restrict U))
    (hw : IsWeakPartialDerivOn U i u g) (hu : u =ᵐ[volume.restrict U] 0) :
    g =ᵐ[volume.restrict U] 0 := by
  have hlocal := locallyIntegrableOn_of_locallyIntegrable_restrict
    (hg.locallyIntegrable (by norm_num))
  have hz : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ U → g x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal fun φ hφ hφc hφU => ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => show φ x • g x = 0 by
        rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h)), zero_smul])]
    have h := hw φ ⟨hφ, hφc, hφU⟩
    have h0 : ∫ x in U, u x * partialDeriv i φ x = 0 := by
      rw [← integral_zero (E d) ℝ (μ := volume.restrict U)]
      exact integral_congr_ae (hu.mono fun x hx => by simp [hx])
    rw [h0] at h
    simp only [smul_eq_mul, mul_comm (φ _)]
    linarith
  exact (ae_restrict_iff' hU.measurableSet).2 hz

private lemma vs_inj {C : ℝ} (hS : ∀ η : E d → ℝ, IsTestFunctionOn univ η →
      ∫ x, η x ^ 2 ∂S ≤ C * ∫ x in D.carrier, (η x ^ 2 + ∑ i, partialDeriv i η x ^ 2)) :
    Function.Injective (vs_J D S) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hG (i : Fin d) : vs_G D S i v = 0 := by
    have h := vs_weak_zero D.isOpen (Lp.memLp (vs_G D S i v)) (vs_weak v i)
      (by rw [hv]; exact Lp.coeFn_zero _ _ _)
    exact Lp.ext (h.trans (Lp.coeFn_zero _ _ _).symm)
  have h := vs_trace hS v
  have hn := vs_norm_eq D S v
  simp only [hv, hG, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero, mul_zero, zero_add] at h hn
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (hn.trans_le h)
    (sq_nonneg _)))

private lemma vs_denseRange : DenseRange (vs_J D S) := by
  rw [DenseRange, Metric.dense_iff]
  intro f a ha
  have hU := D.isOpen.measurableSet
  have hf : MemLp (D.carrier.indicator f) 2 (volume : Measure (E d)) :=
    (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (Lp.memLp f)
  obtain ⟨g, hgc, hgs, hfg⟩ := hf.exist_eLpNorm_sub_le (by norm_num) (by norm_num) (half_pos ha)
  let η : vs_tests d := ⟨g, hgs, hgc, subset_univ _⟩
  refine ⟨vs_J D S (vs_emb D S η), ?_, mem_range_self _⟩
  rw [Metric.mem_ball, vs_J_emb, dist_comm, dist_eq_norm]
  have h1 : ‖f - vs_L2 (volume.restrict D.carrier) η‖ ≤ a / 2 := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (half_pos ha).le (le_trans ?_ hfg)
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (eLpNorm_mono_measure (D.carrier.indicator f - g) Measure.restrict_le_self)
    filter_upwards [Lp.coeFn_sub f (vs_L2 (volume.restrict D.carrier) η),
      vs_L2_ae (volume.restrict D.carrier) η, ae_restrict_mem hU] with x h1 h2 h3
    simp only [h1, Pi.sub_apply, h2, indicator_of_mem h3]
    rfl
  linarith

private lemma vs_T_norm (v : vs_V D S) :
    ‖vs_T D S v‖ ^ 2 = ‖vs_J D S v‖ ^ 2 + ∑ i, ‖vs_G D S i v‖ ^ 2 := by
  have h (x : WithLp 2 (HO D × PiLp 2 (fun _ : Fin d => HO D))) :
      ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ∑ i, ‖x.snd i‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact h _

private lemma vs_T_closed {C : ℝ} (hS : ∀ η : E d → ℝ, IsTestFunctionOn univ η →
      ∫ x, η x ^ 2 ∂S ≤ C * ∫ x in D.carrier, (η x ^ 2 + ∑ i, partialDeriv i η x ^ 2)) :
    IsClosed (range (vs_T D S)) := by
  have := vs_complete D S
  have hb (v : vs_V D S) : ‖v‖ ≤ (1 + |C|) * ‖vs_T D S v‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have hC : 0 ≤ |C| := abs_nonneg C
    have h1 := vs_trace hS v
    have h2 := vs_norm_eq D S v
    have h3 := vs_T_norm v
    have h4 : C * ‖vs_T D S v‖ ^ 2 ≤ |C| * ‖vs_T D S v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
    rw [← h3] at h1 h2
    have h5 := mul_nonneg hC (sq_nonneg ‖vs_T D S v‖)
    have h6 := mul_nonneg (sq_nonneg |C|) (sq_nonneg ‖vs_T D S v‖)
    have h7 : ((1 + |C|) * ‖vs_T D S v‖) ^ 2 = ‖vs_T D S v‖ ^ 2 + 2 * (|C| * ‖vs_T D S v‖ ^ 2) +
        |C| ^ 2 * ‖vs_T D S v‖ ^ 2 := by ring
    rw [h7]
    linarith
  exact ((vs_T D S).antilipschitz_of_bound (K := (1 + |C|).toNNReal) fun v => by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hb v).isClosed_range (vs_T D S).uniformContinuous

private lemma vs_full {C : ℝ} (hS : ∀ η : E d → ℝ, IsTestFunctionOn univ η →
      ∫ x, η x ^ 2 ∂S ≤ C * ∫ x in D.carrier, (η x ^ 2 + ∑ i, partialDeriv i η x ^ 2))
    {f : E d → ℝ} {g : Fin d → E d → ℝ} (hf : MemLp f 2 (volume.restrict D.carrier))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict D.carrier))
    (hd : ∀ i, IsWeakPartialDerivOn D.carrier i f (g i)) :
    ∃ v, vs_J D S v =ᵐ[volume.restrict D.carrier] f ∧
      ∀ i, vs_G D S i v =ᵐ[volume.restrict D.carrier] g i := by
  obtain ⟨F, hF, hFlim, hFlimD⟩ := dn_approx D hf hg hd
  have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hF)
  have hu' := hu.comp (tendsto_add_atTop_nat N)
  let η : ℕ → E d → ℝ := fun k => F (1 / (((k + N : ℕ) : ℝ) + 1))
  have hη : ∀ k, IsTestFunctionOn univ (η k) := fun k => hN _ (Nat.le_add_left N k)
  have hlim : Tendsto (fun k => eLpNorm (η k - f) 2 (volume.restrict D.carrier)) atTop (𝓝 0) :=
    hFlim.comp hu'
  have hlimD : ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (η k) - g i) 2
      (volume.restrict D.carrier)) atTop (𝓝 0) := fun i => (hFlimD i).comp hu'
  let e (k : ℕ) : vs_tests d := ⟨η k, hη k⟩
  have hv : Tendsto (fun k => vs_L2 (volume.restrict D.carrier) (e k)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k => η k)
      (fun k => vs_test_memLp (hη k)) f hf (fi := atTop)).mpr hlim
  have hgv (i : Fin d) : Tendsto (fun k => vs_L2 (volume.restrict D.carrier) (vs_pd i (e k)))
      atTop (𝓝 ((hg i).toLp (g i))) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k => partialDeriv i (η k))
      (fun k => vs_test_memLp (vs_test_partial (hη k) i)) (g i) (hg i) (fi := atTop)).mpr (hlimD i)
  have ht := vs_tendsto_gen hv hgv
  simp only [← vs_T_emb D S] at ht
  obtain ⟨v, hv⟩ := (vs_T_closed hS).mem_of_tendsto ht
    (Eventually.of_forall fun k => mem_range_self _)
  refine ⟨v, ?_, fun i => ?_⟩
  · have : vs_J D S v = hf.toLp f := by
      change (vs_T D S v).fst = _
      rw [hv]
      rfl
    rw [this]
    exact hf.coeFn_toLp
  · have : vs_G D S i v = (hg i).toLp (g i) := by
      change (vs_T D S v).snd i = _
      rw [hv]
      rfl
    rw [this]
    exact (hg i).coeFn_toLp

end Graph

/-! ### Compactness and monotone tests -/

private lemma vs_negStep_contDiff : ContDiff ℝ ∞ negStep :=
  (Real.smoothTransition.contDiff.comp contDiff_neg).neg

private lemma vs_negStep_zero {r : ℝ} (hr : 0 ≤ r) : negStep r = 0 := by
  rw [negStep, Real.smoothTransition.zero_of_nonpos (by linarith), neg_zero]

private lemma vs_negStep_mul (r : ℝ) : 0 ≤ r * negStep r := by
  rcases le_total 0 r with hr | hr
  · rw [vs_negStep_zero hr, mul_zero]
  · exact mul_nonneg_of_nonpos_of_nonpos hr (neg_nonpos.2 (Real.smoothTransition.nonneg _))

private lemma vs_negStep_mono : Monotone negStep := fun _ _ h =>
  neg_le_neg (Real.smoothTransition.monotone (neg_le_neg h))

private lemma vs_negStep_deriv : ∃ B : ℝ≥0, (∀ r, ‖deriv negStep r‖ ≤ B) ∧
    LipschitzWith B negStep := by
  have hs := vs_negStep_contDiff
  have hc : HasCompactSupport (deriv negStep) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 0)) fun r hr => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hr
    rcases hr with hr | hr
    · have he : negStep =ᶠ[𝓝 r] fun _ => -1 := by
        filter_upwards [Iio_mem_nhds hr] with x hx
        rw [negStep, Real.smoothTransition.one_of_one_le (by linarith [mem_Iio.1 hx])]
      rw [he.deriv_eq, deriv_const]
    · have he : negStep =ᶠ[𝓝 r] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hr] with x hx
        exact vs_negStep_zero (le_of_lt hx)
      rw [he.deriv_eq, deriv_const]
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous (hs.continuous_deriv (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨⟨B, hB0⟩, hB, lipschitzWith_of_nnNorm_deriv_le (hs.differentiable (by simp)) fun r => ?_⟩
  exact NNReal.coe_le_coe.1 (hB r)

/-- The properties of the graph space that the compactness and positivity proofs use. -/
private structure vs_Pre (D : C2Domain d) (S : Measure (E d)) [IsFiniteMeasure S] (W : Type)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  J : W →L[ℝ] HO D
  G : Fin d → W →L[ℝ] HO D
  Tr : W →L[ℝ] Lp ℝ 2 S
  e : vs_tests d →ₗ[ℝ] W
  inner_eq : ∀ v w, ⟪v, w⟫ = ⟪J v, J w⟫ + ∑ i, ⟪G i v, G i w⟫ + ⟪Tr v, Tr w⟫
  J_e : ∀ η, J (e η) = vs_L2 (volume.restrict D.carrier) η
  G_e : ∀ i η, G i (e η) = vs_L2 (volume.restrict D.carrier) (vs_pd i η)
  Tr_e : ∀ η, Tr (e η) = vs_L2 S η
  dense : DenseRange e

section Graph2

variable {D : C2Domain d} {S : Measure (E d)} [IsFiniteMeasure S] {W : Type}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace W] in
private lemma vs_Pre.norm_eq (p : vs_Pre D S W) (v : W) : ‖v‖ ^ 2 = ‖p.J v‖ ^ 2 +
    ∑ i, ‖p.G i v‖ ^ 2 + ‖p.Tr v‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using p.inner_eq v v

private lemma vs_weak_subseq {x : ℕ → W} {R : ℝ} (hx : ∀ n, ‖x n‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : W, ‖z‖ ≤ |R| + 1 ∧
      ∀ y, Tendsto (fun j => ⟪x (φ j), y⟫) atTop (𝓝 ⟪z, y⟫) := by
  have hR : 0 < |R| + 1 := by positivity
  obtain ⟨φ, hφ, z, hz, h⟩ := WeakSequentialCompactness.exists_subseq_tendsto_inner (𝕜 := ℝ)
    (fun n => (|R| + 1)⁻¹ • x n) fun n => by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR, mul_one]
      linarith [hx n, le_abs_self R]
  refine ⟨φ, hφ, (|R| + 1) • z, ?_, fun y => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le hz
  · have h1 := (h y).const_mul (|R| + 1)
    simp only [real_inner_smul_left, mul_inv_cancel_left₀ hR.ne'] at h1 ⊢
    exact h1

/-- Weak limits commute with bounded operators; they agree with strong limits. -/
private lemma vs_weak_map {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (L : W →L[ℝ] H) {x : ℕ → W} {z : W}
    (hx : ∀ y, Tendsto (fun j => ⟪x j, y⟫) atTop (𝓝 ⟪z, y⟫)) {h : H}
    (hs : Tendsto (fun j => L (x j)) atTop (𝓝 h)) : L z = h := by
  refine ext_inner_right ℝ fun y => ?_
  have h1 := hx (ContinuousLinearMap.adjoint L y)
  simp only [ContinuousLinearMap.adjoint_inner_right] at h1
  exact tendsto_nhds_unique h1 (hs.inner tendsto_const_nhds)

private lemma vs_pos (p : vs_Pre D S W) (v : W) :
    ∃ n : W, p.J n =ᵐ[volume.restrict D.carrier] (fun x => negStep (p.J v x)) ∧
      p.Tr n =ᵐ[S] (fun x => negStep (p.Tr v x)) ∧ 0 ≤ ⟪v, n⟫ := by
  obtain ⟨B, hB, hLip⟩ := vs_negStep_deriv
  have h0 : negStep 0 = 0 := vs_negStep_zero le_rfl
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 (p.dense v)
  choose η hη using hx
  let nn (k : ℕ) : vs_tests d := ⟨fun x => negStep ((η k : E d → ℝ) x),
    vs_negStep_contDiff.comp (η k).2.1, (η k).2.2.1.comp_left h0, subset_univ _⟩
  have hel : Tendsto (fun k => p.e (η k)) atTop (𝓝 v) := by simpa only [hη] using hlim
  have hnn (m : Measure (E d)) [IsFiniteMeasure m] (k : ℕ) :
      vs_L2 m (nn k) = hLip.compLp h0 (vs_L2 m (η k)) := by
    refine Lp.ext ?_
    filter_upwards [vs_L2_ae m (nn k), hLip.coeFn_compLp h0 (vs_L2 m (η k)), vs_L2_ae m (η k)]
      with x h1 h2 h3
    rw [h1, h2, Function.comp_apply, h3]
  have hpd (i : Fin d) (k : ℕ) (x : E d) : (vs_pd i (nn k) : E d → ℝ) x =
      deriv negStep ((η k : E d → ℝ) x) * (vs_pd i (η k) : E d → ℝ) x := by
    have h1 := ((vs_negStep_contDiff.differentiable (by simp)) ((η k : E d → ℝ) x)).hasDerivAt
    have h2 := (((η k).2.1.differentiable (by simp)) x).hasFDerivAt
    change fderiv ℝ (negStep ∘ (η k : E d → ℝ)) x _ = _
    rw [(h1.comp_hasFDerivAt x h2).fderiv]
    rfl
  have hbound (k : ℕ) : ‖p.e (nn k)‖ ≤ B * ‖p.e (η k)‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have hL (m : Measure (E d)) [IsFiniteMeasure m] :
        ‖vs_L2 m (nn k)‖ ^ 2 ≤ (B : ℝ) ^ 2 * ‖vs_L2 m (η k)‖ ^ 2 := by
      rw [hnn, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hLip.norm_compLp_le h0 _) 2
    have hG (i : Fin d) : ‖vs_L2 (volume.restrict D.carrier) (vs_pd i (nn k))‖ ^ 2 ≤
        (B : ℝ) ^ 2 * ‖vs_L2 (volume.restrict D.carrier) (vs_pd i (η k))‖ ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_le_mul_norm_of_ae_le_mul ?_) 2
      filter_upwards [vs_L2_ae (volume.restrict D.carrier) (vs_pd i (nn k)),
        vs_L2_ae (volume.restrict D.carrier) (vs_pd i (η k))] with x h1 h2
      rw [h1, h2, hpd, norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    rw [mul_pow, p.norm_eq, p.norm_eq, mul_add, mul_add, Finset.mul_sum]
    simp only [p.J_e, p.G_e, p.Tr_e]
    exact add_le_add (add_le_add (hL _) (Finset.sum_le_sum fun i _ => hG i)) (hL _)
  obtain ⟨R, hR⟩ := hel.norm.bddAbove_range
  have hR' (k : ℕ) : ‖p.e (nn k)‖ ≤ B * R :=
    (hbound k).trans (mul_le_mul_of_nonneg_left (hR (mem_range_self k)) B.2)
  obtain ⟨φ, hφ, n, -, hn⟩ := vs_weak_subseq hR'
  have helφ := hel.comp hφ.tendsto_atTop
  have hstrong (m : Measure (E d)) [IsFiniteMeasure m] (L : W →L[ℝ] Lp ℝ 2 m)
      (hLe : ∀ χ, L (p.e χ) = vs_L2 m χ) :
      L n =ᵐ[m] fun x => negStep (L v x) := by
    have h1 : Tendsto (fun j => L (p.e (nn (φ j)))) atTop (𝓝 (hLip.compLp h0 (L v))) := by
      simp only [hLe, hnn]
      have h2 := ((hLip.continuous_compLp h0).tendsto (L v)).comp
        ((L.continuous.tendsto v).comp helφ)
      simpa only [Function.comp_def, hLe] using h2
    rw [vs_weak_map L hn h1]
    exact hLip.coeFn_compLp h0 _
  refine ⟨n, hstrong _ p.J p.J_e, hstrong _ p.Tr p.Tr_e, ?_⟩
  have hpos (k : ℕ) : 0 ≤ ⟪p.e (η k), p.e (nn k)⟫ := by
    rw [p.inner_eq]
    simp only [p.J_e, p.G_e, p.Tr_e]
    rw [vs_pair (vs_L2_ae _ _) (vs_L2_ae _ _), vs_pair (vs_L2_ae S _) (vs_L2_ae S _)]
    refine add_nonneg (add_nonneg (integral_nonneg fun x => vs_negStep_mul _)
      (Finset.sum_nonneg fun i _ => ?_)) (integral_nonneg fun x => vs_negStep_mul _)
    rw [vs_pair (vs_L2_ae _ _) (vs_L2_ae _ _)]
    refine integral_nonneg fun x => ?_
    change 0 ≤ (vs_pd i (η k) : E d → ℝ) x * (vs_pd i (nn k) : E d → ℝ) x
    rw [hpd, mul_left_comm]
    exact mul_nonneg vs_negStep_mono.deriv_nonneg (mul_self_nonneg _)
  have hlim2 : Tendsto (fun j => ⟪p.e (η (φ j)), p.e (nn (φ j))⟫) atTop
      (𝓝 ⟪v, n⟫) := by
    have h1 := hn v
    have h2 : Tendsto (fun j => ⟪p.e (η (φ j)) - v, p.e (nn (φ j))⟫) atTop
        (𝓝 0) := by
      have h3 : Tendsto (fun j => ‖p.e (η (φ j)) - v‖ * (B * R)) atTop (𝓝 0) := by
        simpa using ((helφ.sub_const v).norm).mul_const ((B : ℝ) * R)
      exact squeeze_zero_norm (fun j => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hR' _) (norm_nonneg _))) h3
    have h4 := h2.add h1
    rw [zero_add, real_inner_comm] at h4
    refine h4.congr fun j => ?_
    rw [inner_sub_left, real_inner_comm v]
    ring
  exact ge_of_tendsto' hlim2 fun j => hpos _

private lemma vs_compact (p : vs_Pre D S W) : IsCompactOperator p.J := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact (𝕜₁ := ℝ)
    (p.J : W →ₗ[ℝ] HO D) (r := 1) one_pos).2
    ⟨closure (p.J '' Metric.closedBall 0 1), ?_, subset_closure⟩
  have hstep (v : ℕ → W) (hv : ∀ n, ‖v n‖ ≤ 1) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z, Tendsto (fun j => p.J (v (φ j))) atTop (𝓝 z) := by
    obtain ⟨φ, hφ, z, hz, hw⟩ := vs_weak_subseq hv
    refine ⟨φ, hφ, p.J z, ?_⟩
    have hz' : ‖z‖ ≤ 2 := by simpa [one_add_one_eq_two] using hz
    -- approximate the differences by test functions
    have happ (j : ℕ) : ∃ η : vs_tests d,
        ‖p.e η - (v (φ j) - z)‖ < 1 / ((j : ℝ) + 1) := by
      obtain ⟨η, h⟩ := p.dense.exists_dist_lt (v (φ j) - z)
        (Nat.one_div_pos_of_nat (α := ℝ) (n := j))
      exact ⟨η, by rwa [dist_comm, dist_eq_norm] at h⟩
    choose η hη using happ
    have hη0 : Tendsto (fun j => p.e (η j) - (v (φ j) - z)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => (hη j).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hb (j : ℕ) : ‖p.e (η j)‖ ≤ 4 := by
      have h1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      calc ‖p.e (η j)‖ = ‖(p.e (η j) - (v (φ j) - z)) + (v (φ j) - z)‖ := by
            rw [sub_add_cancel]
        _ ≤ 1 + (1 + 2) := (norm_add_le _ _).trans (add_le_add ((hη j).le.trans h1)
            ((norm_sub_le _ _).trans (add_le_add (hv _) hz')))
        _ = 4 := by norm_num
    have hsq (j : ℕ) : ‖p.e (η j)‖ ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hb j) 2
      linarith
    have hJn (j : ℕ) : ‖p.J (p.e (η j))‖ ^ 2 =
        ∫ x in D.carrier, (η j : E d → ℝ) x ^ 2 := by
      rw [p.J_e]
      exact vs_norm_sq (vs_L2_ae _ (η j))
    have hGn (j : ℕ) : ∑ i, ‖p.G i (p.e (η j))‖ ^ 2 =
        ∫ x in D.carrier, ∑ i, partialDeriv i (η j : E d → ℝ) x ^ 2 := by
      rw [integral_finsetSum _ fun i _ =>
        (vs_test_memLp (vs_test_partial (η j).2 i)).integrable_sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [p.G_e]
      exact vs_norm_sq (vs_L2_ae _ (vs_pd i (η j)))
    have hkey := vs_key D (η := fun j => (η j : E d → ℝ)) (fun j => (η j).2) (C := 16)
      (fun j => by
        rw [← hJn]
        have := p.norm_eq (p.e (η j))
        have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          sq_nonneg ‖p.G i (p.e (η j))‖
        linarith [hsq j, sq_nonneg ‖p.Tr (p.e (η j))‖])
      (fun j => by
        rw [← hGn]
        have := p.norm_eq (p.e (η j))
        linarith [hsq j, sq_nonneg ‖p.Tr (p.e (η j))‖,
          sq_nonneg ‖p.J (p.e (η j))‖])
      (fun h hh => by
        have h1 (j : ℕ) : ∫ x in D.carrier, (η j : E d → ℝ) x * h x =
            ⟪p.e (η j) - (v (φ j) - z), ContinuousLinearMap.adjoint p.J
              (hh.toLp h)⟫ + (⟪v (φ j), ContinuousLinearMap.adjoint p.J (hh.toLp h)⟫ -
              ⟪z, ContinuousLinearMap.adjoint p.J (hh.toLp h)⟫) := by
          rw [← inner_sub_left, ← inner_add_left, sub_add_cancel,
            ContinuousLinearMap.adjoint_inner_right, p.J_e]
          exact (vs_pair (vs_L2_ae _ (η j)) hh.coeFn_toLp).symm
        simp only [h1]
        have h2 := hη0.inner (tendsto_const_nhds (x := ContinuousLinearMap.adjoint p.J
          (hh.toLp h)) (f := atTop)) (𝕜 := ℝ)
        have h3 := (hw (ContinuousLinearMap.adjoint p.J (hh.toLp h))).sub_const
          ⟪z, ContinuousLinearMap.adjoint p.J (hh.toLp h)⟫
        rw [sub_self] at h3
        rw [inner_zero_left] at h2
        simpa using h2.add h3)
    have hJ0 : Tendsto (fun j => p.J (p.e (η j))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 := hkey.sqrt
      rw [Real.sqrt_zero] at h1
      refine h1.congr fun j => ?_
      rw [← hJn, Real.sqrt_sq (norm_nonneg _)]
    have h2 := hJ0.sub ((p.J.continuous.tendsto 0).comp hη0)
    rw [map_zero, sub_zero] at h2
    have h3 := h2.add_const (p.J z)
    rw [zero_add] at h3
    refine h3.congr fun j => ?_
    simp only [Function.comp_apply, map_sub]
    abel
  refine IsSeqCompact.isCompact fun y hy => ?_
  have hy' (n : ℕ) : ∃ v : W, ‖v‖ ≤ 1 ∧ dist (y n) (p.J v) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := Metric.mem_closure_iff.1 (hy n) _
      (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    exact ⟨v, mem_closedBall_zero_iff.1 hv, h⟩
  choose v hv hd using hy'
  obtain ⟨φ, hφ, z, hz⟩ := hstep v hv
  have hd0 : Tendsto (fun n => dist (y n) (p.J (v n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (y ∘ φ) atTop (𝓝 z) :=
    (tendsto_iff_of_dist (hd0.comp hφ.tendsto_atTop)).2 hz
  exact ⟨z, isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n => hy _), φ, hφ, hlim⟩

end Graph2

/-- **The space `H¹(Ω)` with a boundary measure.** For a finite measure `S` whose `L²` norm of
test functions is controlled by their `H¹(Ω)` norm, the closure of the test functions is a Hilbert
space with the properties of `VS`. -/
private theorem exists_VS {d : ℕ} (D : C2Domain d) (S : Measure (E d)) [IsFiniteMeasure S]
    (hS : ∃ C : ℝ, ∀ η : E d → ℝ, IsTestFunctionOn univ η →
      ∫ x, η x ^ 2 ∂S ≤ C * ∫ x in D.carrier, (η x ^ 2 + ∑ i, partialDeriv i η x ^ 2)) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V),
      Nonempty (VS D S V) := by
  obtain ⟨C, hC⟩ := hS
  have := vs_complete D S
  let p : vs_Pre D S (vs_V D S) :=
    { J := vs_J D S
      G := vs_G D S
      Tr := vs_Tr D S
      e := vs_emb D S
      inner_eq := vs_inner_eq D S
      J_e := vs_J_emb D S
      G_e := vs_G_emb D S
      Tr_e := vs_Tr_emb D S
      dense := vs_emb_dense D S }
  refine ⟨vs_V D S, inferInstance, inferInstance, inferInstance, ⟨{
    J := vs_J D S
    G := vs_G D S
    Tr := vs_Tr D S
    inner_eq := vs_inner_eq D S
    compact := vs_compact p
    denseRange := vs_denseRange
    inj := vs_inj hC
    weak := vs_weak
    test := fun η hη => ⟨vs_emb D S ⟨η, hη⟩, vs_L2_ae _ _, fun i => vs_L2_ae _ _, vs_L2_ae _ _⟩
    dense := (vs_emb_dense D S).mono ?_
    full := fun f g hf hg hd => vs_full hC hf hg hd
    pos := vs_pos p }⟩⟩
  rintro _ ⟨η, rfl⟩
  exact ⟨η, η.2, vs_L2_ae _ _, fun i => vs_L2_ae _ _, vs_L2_ae _ _⟩

end Vsp

end WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted.NeumannToolkit

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted.NeumannToolkit
  (Eig HO VS ae_sub aesm_of_inner dn_cone dn_mixed eLp_sqrt exists_VS exists_eig gmt_c1 gmt_mul
      gmt_symm gmt_tan gmt_zero h2_c1_memLp h2_c1_weak h2_pd_cont h2_pd_mul h2_pd_test h2_restrict
      h2_test_pd inner_toFun lp_norm_sq slc test_memLp' test_partial_memLp test_univ tm_eq
      vs_fderiv_sq vs_partial_cont weak_congr weak_unique wk_sub_H ws_lim)

namespace WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted

variable {Ω : Set (E 2)} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The space `H¹(Ω)` and solutions with values in it -/

section

/-- The space `L²(Ω)`. -/
private noncomputable abbrev L2 (Ω : Set (E 2)) := Lp ℝ 2 (volume.restrict Ω)

/-- The Hilbert space `H¹(Ω)` with the inner product `∫ v w + ∇v · ∇w`: values `J`, weak
derivatives `G`, traces `Tr` on the boundary. -/
private structure H1 (Ω : Set (E 2)) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  J : V →L[ℝ] L2 Ω
  G : Fin 2 → V →L[ℝ] L2 Ω
  Tr : V →L[ℝ] Lp ℝ 2 (surfaceMeasure Ω)
  one : V
  inner_eq : ∀ v w, ⟪v, w⟫ = ⟪J v, J w⟫ + ∑ i, ⟪G i v, G i w⟫
  compact : IsCompactOperator J
  denseRange : DenseRange J
  inj : Function.Injective J
  weak : ∀ v i, IsWeakPartialDerivOn Ω i (J v) (G i v)
  /-- test functions are elements of the space -/
  test : ∀ η : E 2 → ℝ, IsTestFunctionOn univ η → ∃ v, J v =ᵐ[volume.restrict Ω] η ∧
    (∀ i, G i v =ᵐ[volume.restrict Ω] partialDeriv i η) ∧ Tr v =ᵐ[surfaceMeasure Ω] η
  /-- test functions are dense -/
  dense : Dense {v | ∃ η : E 2 → ℝ, IsTestFunctionOn univ η ∧
    J v =ᵐ[volume.restrict Ω] η ∧
    (∀ i, G i v =ᵐ[volume.restrict Ω] partialDeriv i η) ∧ Tr v =ᵐ[surfaceMeasure Ω] η}
  /-- every weakly differentiable function is an element of the space -/
  full : ∀ (f : E 2 → ℝ) (g : Fin 2 → E 2 → ℝ), MemLp f 2 (volume.restrict Ω) →
    (∀ i, MemLp (g i) 2 (volume.restrict Ω)) →
    (∀ i, IsWeakPartialDerivOn Ω i f (g i)) →
    ∃ v, J v =ᵐ[volume.restrict Ω] f ∧ ∀ i, G i v =ᵐ[volume.restrict Ω] g i
  one_J : J one =ᵐ[volume.restrict Ω] fun _ => 1
  one_G : ∀ i, G i one = 0
  one_Tr : Tr one =ᵐ[surfaceMeasure Ω] fun _ => 1

/-- The function `u` has the second derivatives `∂ⱼ (g i)`. -/
private def Reg2 (h : H1 Ω V) (u : V) (g : Fin 2 → V) : Prop := ∀ i, h.J (g i) = h.G i u

/-- The right-hand side of the equation for `φ`, tested with `ζ`. -/
private noncomputable def Fphi (h : H1 Ω V) (M : Model 2) (φ μ σ : V) (v : Fin 2 → L2 Ω) (ζ : V) :
    ℝ :=
  ∫ x in Ω, (-(M.m (h.J φ x) * ∑ i, h.G i μ x * h.G i ζ x) +
    M.Γφ (h.J φ x) (h.J μ x) (h.J σ x) * h.J ζ x + h.J φ x * ∑ i, v i x * h.G i ζ x)

/-- The right-hand side of the equation for `σ`, tested with `ζ`; `β` is the boundary supply. -/
private noncomputable def Fsig (h : H1 Ω V) (M : Model 2) (χ b : ℝ) (φ μ σ : V) (v : Fin 2 → L2 Ω)
    (β : E 2 → ℝ) (ζ : V) : ℝ :=
  (∫ x in Ω, (-(M.n (h.J φ x) * ∑ i, (M.D * h.G i σ x - χ * h.G i φ x) * h.G i ζ x) -
    M.S (h.J φ x) (h.J μ x) (h.J σ x) * h.J ζ x + h.J σ x * ∑ i, v i x * h.G i ζ x)) +
  ∫ x, b * (β x - h.Tr σ x) * h.Tr ζ x ∂(surfaceMeasure Ω)

/-- The right-hand side of the equation for `μ`, tested with `ζ`. -/
private noncomputable def Fmu (h : H1 Ω V) (M : Model 2) (χ : ℝ) (φ σ ζ : V) : ℝ :=
  ∫ x in Ω, (M.A * deriv M.Ψ (h.J φ x) * h.J ζ x +
    M.B * (∑ i, h.G i φ x * h.G i ζ x) - χ * h.J σ x * h.J ζ x)

/-- Darcy's law with the mass source `γ`: the equations for the pressure `p` and the velocity. -/
private def Darcy (h : H1 Ω V) (K χ : ℝ) (γ : E 2 → ℝ) (φ μ σ p : V) (v : Fin 2 → L2 Ω) : Prop :=
  (∀ i, MemLp (fun x => (h.J μ x + χ * h.J σ x) * h.G i φ x) 2 (volume.restrict Ω)) ∧
  (∫ x in Ω, h.J p x = 0) ∧
  (∀ ζ, ∑ i, ⟪h.G i p, h.G i ζ⟫ = ∫ x in Ω, (1 / K * γ x * h.J ζ x +
    (h.J μ x + χ * h.J σ x) * ∑ i, h.G i φ x * h.G i ζ x)) ∧
  ∀ i, v i =ᵐ[volume.restrict Ω]
    fun x => -(K * (h.G i p x - (h.J μ x + χ * h.J σ x) * h.G i φ x))

/-- The energy of a pair `(φ, σ)`. -/
private noncomputable def En (h : H1 Ω V) (M : Model 2) (χ : ℝ) (φ σ : V) : ℝ :=
  (∫ x in Ω, (M.A * M.Ψ (h.J φ x) + M.D / 2 * h.J σ x ^ 2 +
    χ * h.J σ x * (1 - h.J φ x))) + M.B / 2 * ∑ i, ‖h.G i φ‖ ^ 2

/-- The admissible parameters: `L` bounds `b`, `K` and, unless `Γ_v = 0`, `1 / K`. -/
private structure Par (M : Model 2) (χ₁ L K χ b : ℝ) : Prop where
  χ_pos : 0 < χ
  χ_le : χ ≤ χ₁
  b_pos : 0 < b
  b_le : b ≤ L
  K_pos : 0 < K
  K_le : K ≤ L
  K_inv : (∀ t x, M.Γv t x = 0) ∨ 1 / K ≤ L

/-- Lebesgue measure on `(0, T)`. -/
private noncomputable abbrev tm (T : ℝ) : Measure ℝ := volume.restrict (Ioo 0 T)

/-- A Galerkin solution in the span of the eigenfunctions with index in `s`, with bound `C₀`. -/
private structure GSol (h : H1 Ω V) (G : Eig h.J) (M : Model 2) (K χ b T C₀ : ℝ) (s : Finset G.ι)
    (φ μ σ p : ℝ → V) (v : ℝ → Fin 2 → L2 Ω) : Prop where
  φ_cont : ContinuousOn φ (Icc 0 T)
  μ_cont : ContinuousOn μ (Icc 0 T)
  σ_cont : ContinuousOn σ (Icc 0 T)
  p_meas : AEStronglyMeasurable p (tm T)
  v_meas : ∀ i, AEStronglyMeasurable (fun t => v t i) (tm T)
  φ_span : ∀ t ∈ Icc 0 T, φ t ∈ Submodule.span ℝ (G.w '' s)
  μ_span : ∀ t ∈ Icc 0 T, μ t ∈ Submodule.span ℝ (G.w '' s)
  σ_span : ∀ t ∈ Icc 0 T, σ t ∈ Submodule.span ℝ (G.w '' s)
  Fφ_int : ∀ i ∈ s, IntegrableOn (fun t => Fphi h M (φ t) (μ t) (σ t) (v t) (G.w i)) (Ioc 0 T)
  Fσ_int : ∀ i ∈ s,
    IntegrableOn (fun t => Fsig h M χ b (φ t) (μ t) (σ t) (v t) (M.σInfty t) (G.w i)) (Ioc 0 T)
  eq_φ : ∀ i ∈ s, ∀ t ∈ Icc 0 T, ⟪G.e i, h.J (φ t)⟫ = (∫ x in Ω, M.φ₀ x * G.e i x) +
    ∫ r in Ioc 0 t, Fphi h M (φ r) (μ r) (σ r) (v r) (G.w i)
  eq_σ : ∀ i ∈ s, ∀ t ∈ Icc 0 T, ⟪G.e i, h.J (σ t)⟫ = (∫ x in Ω, M.σ₀ x * G.e i x) +
    ∫ r in Ioc 0 t, Fsig h M χ b (φ r) (μ r) (σ r) (v r) (M.σInfty r) (G.w i)
  eq_μ : ∀ i ∈ s, ∀ t ∈ Icc 0 T, ⟪h.J (μ t), G.e i⟫ = Fmu h M χ (φ t) (σ t) (G.w i)
  darcy : ∀ᵐ t ∂(tm T), Darcy h K χ (M.Γv t) (φ t) (μ t) (σ t) (p t) (v t)
  bd : ∀ t ∈ Icc 0 T, ‖φ t‖ ^ 2 + ‖h.J (σ t)‖ ^ 2 ≤ C₀
  v_memLp : ∀ i, MemLp (fun t => v t i) 2 (tm T)
  int_bd : ∫ t in Ioo 0 T, (‖μ t‖ ^ 2 + ‖σ t‖ ^ 2 + 1 / K * ∑ i, ‖v t i‖ ^ 2 +
    b * ‖h.Tr (σ t)‖ ^ 2) ≤ C₀

/-- A weak solution with values in `H¹(Ω)`, with the energy bounds given by `C₀`. The evolution
equations are tested with the eigenfunctions of `G`. -/
private structure WSol (h : H1 Ω V) (G : Eig h.J) (M : Model 2) (K χ b T C₀ : ℝ)
    (φ μ σ p : ℝ → V) (v : ℝ → Fin 2 → L2 Ω) : Prop where
  φ_meas : AEStronglyMeasurable φ (tm T)
  p_meas : AEStronglyMeasurable p (tm T)
  μ_mem : MemLp μ 2 (tm T)
  σ_mem : MemLp σ 2 (tm T)
  v_mem : ∀ i, MemLp (fun t => v t i) 2 (tm T)
  φ_bd : ∀ᵐ t ∂(tm T), ‖φ t‖ ^ 2 ≤ C₀
  σ_bd : ∀ᵐ t ∂(tm T), ‖h.J (σ t)‖ ^ 2 ≤ C₀
  μ_int : ∫ t in Ioo 0 T, ‖μ t‖ ^ 2 ≤ C₀
  σ_int : ∫ t in Ioo 0 T, ‖σ t‖ ^ 2 ≤ C₀
  v_int : ∀ i, 1 / K * ∫ t in Ioo 0 T, ‖v t i‖ ^ 2 ≤ C₀
  tr_int : b * ∫ t in Ioo 0 T, ‖h.Tr (σ t)‖ ^ 2 ≤ C₀
  eq_μ : ∀ᵐ t ∂(tm T), ∀ ζ, ⟪h.J (μ t), h.J ζ⟫ = Fmu h M χ (φ t) (σ t) ζ
  darcy : ∀ᵐ t ∂(tm T), Darcy h K χ (M.Γv t) (φ t) (μ t) (σ t) (p t) (v t)
  Fφ_int : ∀ i, Integrable (fun t => Fphi h M (φ t) (μ t) (σ t) (v t) (G.w i)) (tm T)
  Fσ_int : ∀ i,
    Integrable (fun t => Fsig h M χ b (φ t) (μ t) (σ t) (v t) (M.σInfty t) (G.w i)) (tm T)
  eq_φ : ∀ i, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Iio T →
    -(∫ t in Ioo 0 T, deriv θ t * ⟪h.J (φ t), G.e i⟫) - θ 0 * (∫ x in Ω, M.φ₀ x * G.e i x) =
      ∫ t in Ioo 0 T, θ t * Fphi h M (φ t) (μ t) (σ t) (v t) (G.w i)
  eq_σ : ∀ i, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Iio T →
    -(∫ t in Ioo 0 T, deriv θ t * ⟪h.J (σ t), G.e i⟫) - θ 0 * (∫ x in Ω, M.σ₀ x * G.e i x) =
      ∫ t in Ioo 0 T, θ t * Fsig h M χ b (φ t) (μ t) (σ t) (v t) (M.σInfty t) (G.w i)

end

/-! ### Defining functions of `C³` domains -/

section

variable [CompleteSpace V]

/-- The defining function `⟪y, ν⟫ - g y` of a local graph, cut off by a bump function, is `C³`. -/
private theorem dom_term {x : E 2} {r : ℝ} (χ : ContDiffBump x) (hχ : χ.rOut < r)
    {ν : E 2} {g : E 2 → ℝ} (hg : ContDiffOn ℝ 3 g (Metric.ball x r)) :
    ContDiff ℝ 3 fun y => χ y * (⟪y, ν⟫ - g y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Metric.ball x r
  · have h1 : ContDiffAt ℝ 3 g y := hg.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
    exact χ.contDiffAt.mul ((contDiffAt_id.inner ℝ contDiffAt_const).sub h1)
  · have h1 : y ∈ (tsupport χ)ᶜ := by
      rw [χ.tsupport_eq]
      intro h2
      exact hy (Metric.closedBall_subset_ball hχ h2)
    have h2 : (fun y => χ y * (⟪y, ν⟫ - g y)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h1] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h2

/-- The local defining function vanishes on the boundary. -/
private theorem dom_zero (hΩ : IsOpen Ω) {x : E 2} {r : ℝ} {ν : E 2} {g : E 2 → ℝ}
    (hg : ContDiffOn ℝ 3 g (Metric.ball x r))
    (hs : Ω ∩ Metric.ball x r = {y ∈ Metric.ball x r | ⟪y, ν⟫ < g y}) {y : E 2}
    (hy : y ∈ frontier Ω) (hyr : y ∈ Metric.ball x r) : ⟪y, ν⟫ - g y = 0 := by
  have h1 : y ∉ Ω := by
    rw [hΩ.frontier_eq] at hy
    exact hy.2
  have h2 : g y ≤ ⟪y, ν⟫ := by
    by_contra h3
    have h4 : y ∈ Ω ∩ Metric.ball x r := by
      rw [hs]
      exact ⟨hyr, not_le.1 h3⟩
    exact h1 h4.1
  have hc : ContinuousAt (fun z : E 2 => ⟪z, ν⟫ - g z) y :=
    (continuousAt_id.inner continuousAt_const).sub
      (hg.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hyr))
  have h3 : ⟪y, ν⟫ - g y ≤ 0 := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have h4 : ∀ᶠ z in 𝓝 y, ⟪y, ν⟫ - g y - ε < ⟪z, ν⟫ - g z :=
      hc.eventually_const_lt (by linarith)
    have h5 : ∀ᶠ z in 𝓝 y, z ∈ Metric.ball x r := Metric.isOpen_ball.mem_nhds hyr
    obtain ⟨z, hz, hz1, hz2⟩ :=
      ((mem_closure_iff_frequently.1 (frontier_subset_closure hy)).and_eventually
        (h4.and h5)).exists
    have h6 : z ∈ {y ∈ Metric.ball x r | ⟪y, ν⟫ < g y} := hs ▸ ⟨hz, hz2⟩
    have h7 : ⟪z, ν⟫ < g z := h6.2
    linarith
  linarith

private theorem exists_C2Domain (hΩ : IsBoundedC3Domain Ω) :
    ∃ D : C2Domain 2, D.carrier = Ω ∧ ContDiff ℝ 3 D.ρ := by
  classical
  obtain ⟨hconn, hbdd, hopen, hloc⟩ := hΩ
  choose! r hr ν hν g hg hinv hs using hloc
  have hcomp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hbdd.closure.subset frontier_subset_closure)
  obtain ⟨F, hF, hcov⟩ := hcomp.elim_nhds_subcover (fun x => Metric.ball x (r x / 2))
    fun x hx => Metric.ball_mem_nhds x (half_pos (hr x hx))
  let χ : ∀ x : E 2, ContDiffBump x := fun x =>
    if h : 0 < r x then ⟨r x / 2, 3 * r x / 4, half_pos h, by linarith⟩ else default
  have hχin : ∀ x ∈ F, (χ x).rIn = r x / 2 := fun x hx => by simp [χ, hr x (hF x hx)]
  have hχout : ∀ x ∈ F, (χ x).rOut = 3 * r x / 4 := fun x hx => by simp [χ, hr x (hF x hx)]
  have hχlt : ∀ x ∈ F, (χ x).rOut < r x := fun x hx => by
    have := hr x (hF x hx)
    rw [hχout x hx]
    linarith
  let P : E 2 → ℝ := fun y => ∑ x ∈ F, χ x y * (⟪y, ν x⟫ - g x y)
  have hP : ContDiff ℝ 3 P := ContDiff.sum fun x hx =>
    dom_term (χ x) (hχlt x hx) (hg x (hF x hx))
  have hsupp : ∀ x ∈ F, ∀ y, y ∉ Metric.ball x (r x) → χ x y = 0 := fun x hx y hy =>
    (χ x).zero_of_le_dist (by
      rw [Metric.mem_ball, not_lt] at hy
      exact (hχlt x hx).le.trans hy)
  have hneg : ∀ y ∈ Ω, ∀ x ∈ F, χ x y * (⟪y, ν x⟫ - g x y) ≤ 0 := by
    intro y hy x hx
    by_cases hyr : y ∈ Metric.ball x (r x)
    · have h1 : y ∈ {y ∈ Metric.ball x (r x) | ⟪y, ν x⟫ < g x y} := hs x (hF x hx) ▸ ⟨hy, hyr⟩
      have h2 : ⟪y, ν x⟫ < g x y := h1.2
      exact mul_nonpos_of_nonneg_of_nonpos (χ x).nonneg (by linarith)
    · rw [hsupp x hx y hyr, zero_mul]
  have hpos : ∀ y ∉ Ω, ∀ x ∈ F, 0 ≤ χ x y * (⟪y, ν x⟫ - g x y) := by
    intro y hy x hx
    by_cases hyr : y ∈ Metric.ball x (r x)
    · refine mul_nonneg (χ x).nonneg ?_
      by_contra h1
      have h2 : y ∈ Ω ∩ Metric.ball x (r x) := by
        rw [hs x (hF x hx)]
        exact ⟨hyr, by linarith [not_le.1 h1]⟩
      exact hy h2.1
    · rw [hsupp x hx y hyr, zero_mul]
  have hzero : ∀ y ∈ frontier Ω, P y = 0 := by
    intro y hy
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hyr : y ∈ Metric.ball x (r x)
    · rw [dom_zero hopen (hg x (hF x hx)) (hs x (hF x hx)) hy hyr, mul_zero]
    · rw [hsupp x hx y hyr, zero_mul]
  obtain ⟨a, ha, haC, haI⟩ := hopen.exists_contDiff_support_eq (n := 3)
  obtain ⟨c, hc, hcC, hcI⟩ :=
    (isClosed_closure (s := Ω)).isOpen_compl.exists_contDiff_support_eq (n := 3)
  have ha0 : ∀ y, 0 ≤ a y := fun y => (haI ⟨y, rfl⟩).1
  have hc0 : ∀ y, 0 ≤ c y := fun y => (hcI ⟨y, rfl⟩).1
  have ha1 : ∀ y ∉ Ω, a y = 0 := fun y hy => by
    rw [← ha] at hy
    exact Function.notMem_support.1 hy
  have ha2 : ∀ y ∈ Ω, 0 < a y := fun y hy => by
    rw [← ha] at hy
    exact lt_of_le_of_ne (ha0 y) (Ne.symm hy)
  have hc1 : ∀ y ∈ closure Ω, c y = 0 := fun y hy => by
    by_contra h1
    have h2 : y ∈ Function.support c := h1
    rw [hc] at h2
    exact h2 hy
  have hc2 : ∀ y ∉ closure Ω, 0 < c y := fun y hy => by
    have h2 : y ∈ Function.support c := by
      rw [hc]
      exact hy
    exact lt_of_le_of_ne (hc0 y) (Ne.symm h2)
  let ρ : E 2 → ℝ := fun y => P y - a y + c y
  have hρ : ContDiff ℝ 3 ρ := (hP.sub haC).add hcC
  have hρneg : ∀ y ∈ Ω, ρ y < 0 := fun y hy => by
    have h1 : P y ≤ 0 := Finset.sum_nonpos (hneg y hy)
    have h2 := ha2 y hy
    have h3 := hc1 y (subset_closure hy)
    simp only [ρ]
    linarith
  have hρpos : ∀ y ∉ closure Ω, 0 < ρ y := fun y hy => by
    have h0 : y ∉ Ω := fun h => hy (subset_closure h)
    have h1 : 0 ≤ P y := Finset.sum_nonneg (hpos y h0)
    have h2 := ha1 y h0
    have h3 := hc2 y hy
    simp only [ρ]
    linarith
  have hρzero : ∀ y ∈ frontier Ω, ρ y = 0 := fun y hy => by
    have h0 : y ∉ Ω := by
      rw [hopen.frontier_eq] at hy
      exact hy.2
    have h1 := hzero y hy
    have h2 := ha1 y h0
    have h3 := hc1 y (frontier_subset_closure hy)
    simp only [ρ]
    linarith
  have hcar : Ω = {y | ρ y < 0} := by
    ext y
    refine ⟨hρneg y, fun h1 => ?_⟩
    by_contra h2
    by_cases h3 : y ∈ closure Ω
    · have h4 : y ∈ frontier Ω := by
        rw [hopen.frontier_eq]
        exact ⟨h3, h2⟩
      have h5 := hρzero y h4
      have h6 : ρ y < 0 := h1
      linarith
    · have h5 := hρpos y h3
      have h6 : ρ y < 0 := h1
      linarith
  have hder : ∀ y, ρ y = 0 → fderiv ℝ ρ y ≠ 0 := by
    intro y hy0 hd
    have hy : y ∈ frontier Ω := by
      rw [hopen.frontier_eq]
      refine ⟨?_, fun h1 => (hρneg y h1).ne hy0⟩
      by_contra h1
      exact (hρpos y h1).ne' hy0
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
    have hxf := hF x hx
    have hrx := hr x hxf
    have hyr : y ∈ Metric.ball x (r x) := Metric.ball_subset_ball (by linarith) hyx
    have hline : HasDerivAt (fun t : ℝ => ρ (y + t • ν x)) 0 0 := by
      have h1 : HasFDerivAt ρ (0 : E 2 →L[ℝ] ℝ) (y + (0 : ℝ) • ν x) := by
        rw [zero_smul, add_zero, ← hd]
        exact (hρ.differentiable (by norm_num) y).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => y + t • ν x) ((1 : ℝ) • ν x) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (ν x)).const_add y
      have h3 := h1.comp_hasDerivAt (0 : ℝ) h2
      rw [zero_apply] at h3
      exact h3
    have hlim := hline.tendsto_slope_zero_left
    have hnear : ∀ᶠ t : ℝ in 𝓝[<] 0, y + t • ν x ∈ Metric.ball x (r x / 2) := by
      have h1 : ContinuousAt (fun t : ℝ => y + t • ν x) 0 := by fun_prop
      have h2 : Metric.ball x (r x / 2) ∈ 𝓝 (y + (0 : ℝ) • ν x) := by
        rw [zero_smul, add_zero]
        exact Metric.isOpen_ball.mem_nhds hyx
      exact (h1.eventually h2).filter_mono nhdsWithin_le_nhds
    have hle : ∀ᶠ t : ℝ in 𝓝[<] 0, (1 : ℝ) ≤
        t⁻¹ • (ρ (y + (0 + t) • ν x) - ρ (y + (0 : ℝ) • ν x)) := by
      filter_upwards [hnear, self_mem_nhdsWithin] with t ht ht0
      have ht0 : t < 0 := ht0
      have hbig : y + t • ν x ∈ Metric.ball x (r x) :=
        Metric.ball_subset_ball (by linarith) ht
      have hval : ⟪y + t • ν x, ν x⟫ - g x (y + t • ν x) = t := by
        have h1 := dom_zero hopen (hg x hxf) (hs x hxf) hy hyr
        rw [hinv x hxf y t, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hν x hxf]
        linarith
      have hin : y + t • ν x ∈ Ω := by
        have h1 : y + t • ν x ∈ Ω ∩ Metric.ball x (r x) := by
          rw [hs x hxf]
          exact ⟨hbig, by linarith⟩
        exact h1.1
      have hPle : P (y + t • ν x) ≤ t := by
        have h1 : χ x (y + t • ν x) = 1 := (χ x).one_of_mem_closedBall (by
          rw [hχin x hx]
          exact Metric.ball_subset_closedBall ht)
        have h2 : P (y + t • ν x) ≤ χ x (y + t • ν x) *
            (⟪y + t • ν x, ν x⟫ - g x (y + t • ν x)) := by
          have h3 := Finset.add_sum_erase F (fun z => χ z (y + t • ν x) *
            (⟪y + t • ν x, ν z⟫ - g z (y + t • ν x))) hx
          have h4 : ∑ z ∈ F.erase x, χ z (y + t • ν x) *
              (⟪y + t • ν x, ν z⟫ - g z (y + t • ν x)) ≤ 0 :=
            Finset.sum_nonpos fun z hz => hneg _ hin z (Finset.mem_of_mem_erase hz)
          simp only [P]
          linarith
        rwa [h1, one_mul, hval] at h2
      have hρle : ρ (y + t • ν x) ≤ t := by
        have h1 := ha0 (y + t • ν x)
        have h2 := hc1 _ (subset_closure hin)
        simp only [ρ]
        linarith
      rw [zero_add, zero_smul, add_zero, hy0, sub_zero, smul_eq_mul, ← div_eq_inv_mul,
        le_div_iff_of_neg ht0, one_mul]
      exact hρle
    have h01 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim hle
    linarith
  exact ⟨⟨Ω, ρ, hρ.of_le (by norm_num), hcar, hbdd, hconn, hder⟩, rfl, hρ⟩

end

/-! ### The trace inequality -/

section

variable {Ω : Set (E 2)}

/-- The value at an endpoint is bounded by the integral over an interval. -/
private theorem trc_one {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (hc : Continuous f')
    {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) : ENNReal.ofReal (f 0 ^ 2) ≤
      ENNReal.ofReal (2 / τ) * ∫⁻ s in Ioc 0 τ, ENNReal.ofReal (f s ^ 2 + f' s ^ 2) := by
  have hf0 : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  have hf2 : Continuous fun s => f s ^ 2 := hf0.pow 2
  have hF : Continuous fun s => f s ^ 2 + f' s ^ 2 := by fun_prop
  have hI : ∀ a b, IntervalIntegrable (fun s => f s ^ 2 + f' s ^ 2) volume a b := fun a b =>
    hF.intervalIntegrable a b
  set T := ∫ s in (0 : ℝ)..τ, (f s ^ 2 + f' s ^ 2) with hT
  have h1 : ∀ s ∈ Icc 0 τ, f 0 ^ 2 ≤ f s ^ 2 + T := by
    intro s hs
    have e1 : ∫ r in (0 : ℝ)..s, 2 * f r * f' r = f s ^ 2 - f 0 ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => by simpa using (hf r).fun_pow 2)
        ((by fun_prop : Continuous fun r => 2 * f r * f' r).intervalIntegrable _ _)
    have e2 : -∫ r in (0 : ℝ)..s, 2 * f r * f' r ≤ ∫ r in (0 : ℝ)..s, (f r ^ 2 + f' r ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_mono_on hs.1
        ((by fun_prop : Continuous fun r => -(2 * f r * f' r)).intervalIntegrable _ _) (hI _ _)
        fun r _ => ?_
      nlinarith [sq_nonneg (f r + f' r)]
    have e3 : ∫ r in (0 : ℝ)..s, (f r ^ 2 + f' r ^ 2) ≤ T :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (ae_of_all _ fun r => by positivity) (hI _ _)
    linarith
  have h2 : τ * f 0 ^ 2 ≤ 2 * T := by
    have e1 : ∫ _ in (0 : ℝ)..τ, f 0 ^ 2 ≤ ∫ s in (0 : ℝ)..τ, (f s ^ 2 + T) :=
      intervalIntegral.integral_mono_on hτ.le (by simp)
        ((hf2.add continuous_const).intervalIntegrable _ _) h1
    have e2 : ∫ s in (0 : ℝ)..τ, f s ^ 2 ≤ T :=
      intervalIntegral.integral_mono_on hτ.le (hf2.intervalIntegrable _ _) (hI _ _)
        fun s _ => by nlinarith [sq_nonneg (f' s)]
    have e3 : 0 ≤ T := intervalIntegral.integral_nonneg hτ.le fun s _ => by positivity
    rw [intervalIntegral.integral_add (hf2.intervalIntegrable _ _) (by simp)] at e1
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at e1
    nlinarith
  rw [intervalIntegral.integral_of_le hτ.le] at hT
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).1 (hI 0 τ))
    (ae_of_all _ fun s => by positivity), ← ENNReal.ofReal_mul (by positivity), ← hT]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
  linarith

/-- Integration in the coordinates of an orthonormal basis. -/
private theorem trc_coord (b : OrthonormalBasis (Fin 2) ℝ (E 2)) {F : E 2 → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ t : ℝ, ∫⁻ u : ℝ, F (t • b 0 + u • b 1) = ∫⁻ x, F x := by
  have h1 : MeasurePreserving (fun z : ℝ × ℝ => b.repr.symm (WithLp.toLp 2 ![z.1, z.2])) :=
    b.measurePreserving_repr_symm.comp ((PiLp.volume_preserving_toLp (Fin 2)).comp
      (volume_preserving_finTwoArrow ℝ).symm)
  have h2 : ∀ z : ℝ × ℝ, b.repr.symm (WithLp.toLp 2 ![z.1, z.2]) = z.1 • b 0 + z.2 • b 1 := by
    intro z
    rw [← b.sum_repr_symm, Fin.sum_univ_two]
    simp
  rw [← h1.lintegral_comp hF]
  simp only [h2]
  exact (lintegral_prod _ (hF.comp (by fun_prop :
    Measurable fun z : ℝ × ℝ => z.1 • b 0 + z.2 • b 1)).aemeasurable).symm

/-- The trace inequality near a boundary point. -/
private theorem trc_local (hΩ : HasBoundaryOfClass 3 Ω) {x : E 2} (hx : x ∈ frontier Ω) :
    ∃ δ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      Measure.hausdorffMeasure 1 (frontier Ω ∩ Metric.ball x δ) < ⊤ ∧
      ∀ η : E 2 → ℝ, IsTestFunctionOn univ η →
        ∫⁻ y in frontier Ω ∩ Metric.ball x δ, ENNReal.ofReal (η y ^ 2)
          ∂(Measure.hausdorffMeasure 1) ≤
        C * ∫⁻ y in Ω, ENNReal.ofReal (η y ^ 2 + ∑ i, partialDeriv i η y ^ 2) := by
  obtain ⟨hop, hb⟩ := hΩ
  obtain ⟨r, hr, ν, hν, g, hg, hgν, hΩr⟩ := hb x hx
  obtain ⟨b, hb1⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (ι := Fin 2)
    (𝕜 := ℝ) (E := E 2) (by simp) (v := fun _ => ν) (s := {1})
    ⟨fun _ => hν, fun i j hij => absurd (Subtype.ext (i.2.trans j.2.symm)) hij⟩
  have hb1 : b 1 = ν := hb1 1 rfl
  subst hb1
  have h01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by decide)
  have hdec : ∀ y : E 2, y = ⟪b 0, y⟫ • b 0 + ⟪b 1, y⟫ • b 1 := fun y => by
    conv_lhs => rw [← b.sum_repr' y, Fin.sum_univ_two]
  have hn : ∀ u : ℝ, ∀ i, ‖u • b i‖ = |u| := fun u i => by
    rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
  -- the frontier is the graph
  have hfr : ∀ y ∈ frontier Ω, y ∈ Metric.ball x r → ⟪b 1, y⟫ = g y := by
    intro y hy hyr
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · have hc : ContinuousAt g y := hg.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hyr)
      have h1 : ∀ᶠ z in 𝓝 y, g z < ⟪b 1, z⟫ :=
        hc.eventually_lt (by fun_prop : Continuous fun z : E 2 => ⟪b 1, z⟫).continuousAt hlt
      obtain ⟨z, hz, hzΩ⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hy) _
        (h1.and (Metric.isOpen_ball.mem_nhds hyr))
      have h2 : z ∈ Ω ∩ Metric.ball x r := ⟨hzΩ, hz.2⟩
      rw [hΩr] at h2
      have h3 := h2.2
      rw [real_inner_comm] at h3
      exact lt_asymm hz.1 h3
    · have h2 : y ∈ Ω ∩ Metric.ball x r := by
        rw [hΩr]
        exact ⟨hyr, by rw [real_inner_comm]; exact hlt⟩
      rw [hop.frontier_eq] at hy
      exact hy.2 h2.1
  have hxr := Metric.mem_ball_self (x := x) hr
  have hgx : ContDiffAt ℝ 1 g x :=
    ((hg x hxr).contDiffAt (Metric.isOpen_ball.mem_nhds hxr)).of_le (by norm_num)
  obtain ⟨K, U, hU, hK⟩ := hgx.exists_lipschitzOnWith
  obtain ⟨ρ', hρ', hUρ⟩ := Metric.mem_nhds_iff.1 hU
  set ρ := min r ρ' with hρd
  have hρ : 0 < ρ := lt_min hr hρ'
  have hρU : Metric.ball x ρ ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hUρ
  have hρr : Metric.ball x ρ ⊆ Metric.ball x r := Metric.ball_subset_ball (min_le_left _ _)
  set c := ⟪b 1, x⟫ with hc
  set a := ⟪b 0, x⟫ with ha
  have hxd : x = a • b 0 + c • b 1 := hdec x
  set δ := ρ / (2 * (1 + K)) with hδd
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hδ : 0 < δ := by positivity
  have hδρ : (1 + K) * δ = ρ / 2 := by rw [hδd]; field_simp
  have hδρ' : δ < ρ := by nlinarith [mul_nonneg hK0 hδ.le]
  set I := Ioo (a - δ) (a + δ) with hI
  have hIab : ∀ t ∈ I, |t - a| < δ := fun t ht => abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set G : ℝ → ℝ := fun t => g (t • b 0 + c • b 1) with hG
  have hGg : ∀ t s : ℝ, g (t • b 0 + s • b 1) = G t := fun t s => by
    have := hgν (t • b 0 + c • b 1) (s - c)
    change _ = g (t • b 0 + c • b 1)
    rw [← this]
    congr 1
    module
  have hmem : ∀ t ∈ I, t • b 0 + c • b 1 ∈ Metric.ball x ρ := fun t ht => by
    rw [mem_ball_iff_norm]
    have : t • b 0 + c • b 1 - x = (t - a) • b 0 := by
      conv_lhs => rw [hxd]
      module
    rw [this, hn]
    exact (hIab t ht).trans hδρ'
  have hGL : ∀ t ∈ I, ∀ t' ∈ I, |G t - G t'| ≤ K * |t - t'| := fun t ht t' ht' => by
    have := hK.dist_le_mul _ (hρU (hmem t ht)) _ (hρU (hmem t' ht'))
    rwa [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub, ← sub_smul, hn] at this
  have haI : a ∈ I := ⟨by linarith, by linarith⟩
  have hGa : G a = c := by
    rw [← hGg a c, ← hxd]
    exact (hfr x hx hxr).symm
  set γ : ℝ → E 2 := fun t => t • b 0 + G t • b 1 with hγ
  have hγL : LipschitzOnWith (1 + K) γ I := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
    have e : γ t - γ t' = (t - t') • b 0 + (G t - G t') • b 1 := by rw [hγ]; module
    rw [dist_eq_norm, e, Real.dist_eq]
    refine (norm_add_le _ _).trans ?_
    rw [hn, hn, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
    exact add_le_add le_rfl (hGL t ht t' ht')
  set A := frontier Ω ∩ Metric.ball x δ with hA
  have hAγ : A ⊆ γ '' I := by
    rintro y ⟨hy, hyδ⟩
    refine ⟨⟪b 0, y⟫, ?_, ?_⟩
    · have : |⟪b 0, y⟫ - a| < δ := by
        rw [ha, ← inner_sub_right]
        refine lt_of_le_of_lt (abs_real_inner_le_norm _ _) ?_
        rw [b.orthonormal.1 0, one_mul]
        exact mem_ball_iff_norm.1 hyδ
      exact ⟨by linarith [(abs_lt.1 this).1], by linarith [(abs_lt.1 this).2]⟩
    · have h1 := hfr y hy (hρr (Metric.ball_subset_ball hδρ'.le hyδ))
      have h2 : g y = G ⟪b 0, y⟫ := by
        conv_lhs => rw [hdec y]
        exact hGg _ _
      rw [hγ]
      dsimp only
      rw [← h2, ← h1]
      exact (hdec y).symm
  have hγm : AEMeasurable γ (volume.restrict I) :=
    hγL.continuousOn.aemeasurable measurableSet_Ioo
  have hle : (Measure.hausdorffMeasure 1).restrict A ≤
      ((1 + K : ℝ≥0) : ℝ≥0∞) • (volume.restrict I).map γ := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul,
      Measure.map_apply_of_aemeasurable hγm hs]
    have h1 : s ∩ A ⊆ γ '' (I ∩ γ ⁻¹' s) := by
      rintro y ⟨hys, hyA⟩
      obtain ⟨t, ht, rfl⟩ := hAγ hyA
      exact ⟨t, ⟨ht, hys⟩, rfl⟩
    refine (measure_mono h1).trans (((hγL.mono inter_subset_left).hausdorffMeasure_image_le
      zero_le_one).trans ?_)
    rw [ENNReal.rpow_one, hausdorffMeasure_real, inter_comm]
    exact mul_le_mul_right (Measure.le_restrict_apply _ _) _
  set τ := min 1 (ρ / 2) with hτd
  have hτ : 0 < τ := lt_min one_pos (by linarith)
  have hin : ∀ t ∈ I, ∀ s ∈ Ioc 0 τ, s < τ → t • b 0 + (G t - s) • b 1 ∈ Ω := by
    intro t ht s hs hsτ
    have h1 : t • b 0 + (G t - s) • b 1 ∈ Metric.ball x r := by
      refine hρr (mem_ball_iff_norm.2 ?_)
      have e : t • b 0 + (G t - s) • b 1 - x = (t - a) • b 0 + (G t - c - s) • b 1 := by
        conv_lhs => rw [hxd]
        module
      rw [e]
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [hn, hn]
      have e1 := hGL t ht a haI
      rw [hGa] at e1
      have e2 : |G t - c - s| ≤ |G t - c| + |s| := abs_sub _ _
      rw [abs_of_pos hs.1] at e2
      have e3 := hIab t ht
      have e4 : τ ≤ ρ / 2 := min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_left e3.le hK0]
    have h2 : t • b 0 + (G t - s) • b 1 ∈ Ω ∩ Metric.ball x r := by
      rw [hΩr]
      refine ⟨h1, ?_⟩
      rw [hGg, inner_add_left, inner_smul_left, inner_smul_left, h01,
        real_inner_self_eq_norm_sq, b.orthonormal.1 1]
      simpa using hs.1
    exact h2.1
  refine ⟨δ, hδ, ((1 + K : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (2 / τ),
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ?_, fun η hη => ?_⟩
  · have := hle univ
    rw [Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
      Measure.map_apply_of_aemeasurable hγm MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, hI, Real.volume_Ioo] at this
    exact this.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  · set F : E 2 → ℝ := fun y => η y ^ 2 + ∑ i, partialDeriv i η y ^ 2 with hF
    have hηc : Continuous η := hη.1.continuous
    have hFc : Continuous F := (hηc.pow 2).add
      (continuous_finsetSum _ fun i _ => (vs_partial_cont hη i).1.pow 2)
    set F' : E 2 → ℝ≥0∞ := Ω.indicator fun y => ENNReal.ofReal (F y) with hF'
    have hF'm : Measurable F' := (hFc.measurable.ennreal_ofReal).indicator hop.measurableSet
    have hpt : ∀ t ∈ I, ENNReal.ofReal (η (γ t) ^ 2) ≤
        ENNReal.ofReal (2 / τ) * ∫⁻ u : ℝ, F' (t • b 0 + u • b 1) := by
      intro t ht
      have hd : ∀ s, HasDerivAt (fun s : ℝ => η (t • b 0 + (G t - s) • b 1))
          (fderiv ℝ η (t • b 0 + (G t - s) • b 1) (-b 1)) s := fun s => by
        have h1 : HasDerivAt (fun s : ℝ => t • b 0 + (G t - s) • b 1) (-b 1) s := by
          simpa using ((HasDerivAt.const_sub (G t) (hasDerivAt_id s)).smul_const (b 1)).const_add
            (t • b 0)
        exact ((hη.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h1
      have hdc : Continuous fun s : ℝ => fderiv ℝ η (t • b 0 + (G t - s) • b 1) (-b 1) :=
        ((hη.1.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
      have h2 := trc_one hd hdc hτ (min_le_left _ _)
      rw [sub_zero] at h2
      refine h2.trans (mul_le_mul_right ?_ _)
      rw [← lintegral_sub_left_eq_self (fun u : ℝ => F' (t • b 0 + u • b 1)) (G t),
        ← restrict_Ioo_eq_restrict_Ioc]
      refine le_trans (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_)
        (setLIntegral_le_lintegral _ _)
      rw [hF', indicator_of_mem (hin t ht s ⟨hs.1, hs.2.le⟩ hs.2)]
      refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ((vs_fderiv_sq η _ _).trans ?_))
      rw [norm_neg, b.orthonormal.1 1, one_pow, one_mul]
    calc ∫⁻ y in A, ENNReal.ofReal (η y ^ 2) ∂(Measure.hausdorffMeasure 1)
        ≤ ∫⁻ y, ENNReal.ofReal (η y ^ 2) ∂(((1 + K : ℝ≥0) : ℝ≥0∞) •
            (volume.restrict I).map γ) := lintegral_mono' hle le_rfl
      _ ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) * ∫⁻ t in I, ENNReal.ofReal (η (γ t) ^ 2) := by
          rw [lintegral_smul_measure, smul_eq_mul]
          gcongr
          exact lintegral_map_le _ hγm
      _ ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) * ∫⁻ t in I,
            ENNReal.ofReal (2 / τ) * ∫⁻ u : ℝ, F' (t • b 0 + u • b 1) := by
          exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hpt) _
      _ ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal (2 / τ) *
            ∫⁻ t : ℝ, ∫⁻ u : ℝ, F' (t • b 0 + u • b 1)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact Measure.restrict_le_self
      _ = _ := by rw [trc_coord b hF'm, lintegral_indicator hop.measurableSet, mul_assoc]

/-- The boundary has finite length and the trace inequality holds. -/
private theorem trc (hΩ : IsBoundedC3Domain Ω) : IsFiniteMeasure (surfaceMeasure Ω) ∧
    ∃ C : ℝ, ∀ η : E 2 → ℝ, IsTestFunctionOn univ η →
      ∫ x, η x ^ 2 ∂(surfaceMeasure Ω) ≤
        C * ∫ x in Ω, (η x ^ 2 + ∑ i, partialDeriv i η x ^ 2) := by
  obtain ⟨-, hbd, hbc⟩ := hΩ
  have hcp : IsCompact (frontier Ω) :=
    hbd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨C, hC, hfin, hη⟩ : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      Measure.hausdorffMeasure 1 (frontier Ω) < ⊤ ∧
      ∀ η : E 2 → ℝ, IsTestFunctionOn univ η →
        ∫⁻ y in frontier Ω, ENNReal.ofReal (η y ^ 2) ∂(Measure.hausdorffMeasure 1) ≤
        C * ∫⁻ y in Ω, ENNReal.ofReal (η y ^ 2 + ∑ i, partialDeriv i η y ^ 2) := by
    refine hcp.induction_on (p := fun s => ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      Measure.hausdorffMeasure 1 s < ⊤ ∧ ∀ η : E 2 → ℝ, IsTestFunctionOn univ η →
        ∫⁻ y in s, ENNReal.ofReal (η y ^ 2) ∂(Measure.hausdorffMeasure 1) ≤
        C * ∫⁻ y in Ω, ENNReal.ofReal (η y ^ 2 + ∑ i, partialDeriv i η y ^ 2)) ?_ ?_ ?_ ?_
    · exact ⟨0, ENNReal.zero_ne_top, by simp, fun η _ => by simp⟩
    · rintro s t hst ⟨C, hC, h1, h2⟩
      exact ⟨C, hC, (measure_mono hst).trans_lt h1, fun η hη =>
        (lintegral_mono_set hst).trans (h2 η hη)⟩
    · rintro s t ⟨C, hC, h1, h2⟩ ⟨C', hC', h1', h2'⟩
      refine ⟨C + C', ENNReal.add_ne_top.2 ⟨hC, hC'⟩,
        (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h1, h1'⟩), fun η hη => ?_⟩
      rw [add_mul]
      exact (lintegral_union_le _ _ _).trans (add_le_add (h2 η hη) (h2' η hη))
    · intro x hx
      obtain ⟨δ, hδ, h⟩ := trc_local hbc hx
      exact ⟨_, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hδ), h⟩
  have hS : surfaceMeasure Ω = (volume (Metric.ball (0 : E (2 - 1)) 1) / 2 ^ (2 - 1)) •
      (Measure.hausdorffMeasure 1).restrict (frontier Ω) := by
    rw [surfaceMeasure]
    norm_num
  set κ := volume (Metric.ball (0 : E (2 - 1)) 1) / 2 ^ (2 - 1) with hκ
  have hκt : κ ≠ ⊤ := (ENNReal.div_lt_top measure_ball_lt_top.ne (by simp)).ne
  have hSf : IsFiniteMeasure (surfaceMeasure Ω) := ⟨by
    rw [hS, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.mul_lt_top hκt.lt_top hfin⟩
  refine ⟨hSf, (κ * C).toReal, fun η hηt => ?_⟩
  have hFc : Continuous fun y => η y ^ 2 + ∑ i, partialDeriv i η y ^ 2 :=
    (hηt.1.continuous.pow 2).add
      (continuous_finsetSum _ fun i _ => (vs_partial_cont hηt i).1.pow 2)
  have hFs : HasCompactSupport fun y => η y ^ 2 + ∑ i, partialDeriv i η y ^ 2 := by
    refine hηt.2.1.mono' fun y hy => ?_
    by_contra h
    refine hy ?_
    have h0 : η =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h
    have h1 : ∀ i, partialDeriv i η y = 0 := fun i => by
      rw [partialDeriv, h0.fderiv_eq]; simp
    simp [h1, h0.self_of_nhds]
  have hFi : Integrable (fun y => η y ^ 2 + ∑ i, partialDeriv i η y ^ 2) (volume.restrict Ω) :=
    (hFc.integrable_of_hasCompactSupport hFs).restrict
  have hF0 : ∀ y, 0 ≤ η y ^ 2 + ∑ i, partialDeriv i η y ^ 2 := fun y => by positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => sq_nonneg _)
      (hηt.1.continuous.pow 2).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFc.aestronglyMeasurable,
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hκt hC)
    hFi.lintegral_lt_top.ne) ?_
  rw [hS, lintegral_smul_measure, smul_eq_mul, mul_assoc]
  gcongr
  exact hη η hηt

end

/-! ### The space `H¹(Ω)` of a `C³` domain -/

section

variable [CompleteSpace V]

/-- The trace inequality in the space whose norm contains the trace. -/
private theorem spa_tr {D : C2Domain 2} {S : Measure (E 2)} [IsFiniteMeasure S] {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (h : VS D S W) {C : ℝ}
    (hS : ∀ η : E 2 → ℝ, IsTestFunctionOn univ η → ∫ x, η x ^ 2 ∂S ≤
        C * ∫ x in D.carrier, (η x ^ 2 + ∑ i, partialDeriv i η x ^ 2)) (v : W) :
    ‖h.Tr v‖ ^ 2 ≤ C * (‖h.J v‖ ^ 2 + ∑ i, ‖h.G i v‖ ^ 2) := by
  have hcl : IsClosed {v : W | ‖h.Tr v‖ ^ 2 ≤ C * (‖h.J v‖ ^ 2 + ∑ i, ‖h.G i v‖ ^ 2)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine hcl.closure_subset_iff.2 ?_ (h.dense v)
  rintro w ⟨η, hη, h1, h2, h3⟩
  have e1 := lp_norm_sq h3
  have e2 := lp_norm_sq h1
  have e3 := fun i => lp_norm_sq (h2 i)
  have h4 := hS η hη
  change ‖h.Tr w‖ ^ 2 ≤ C * (‖h.J w‖ ^ 2 + ∑ i, ‖h.G i w‖ ^ 2)
  rw [e1, e2, Finset.sum_congr rfl fun i _ => e3 i, ← integral_finsetSum _ fun i _ =>
    (test_partial_memLp hη i).integrable_sq, ← integral_add (test_memLp' hη).integrable_sq
    (integrable_finsetSum _ fun i _ => (test_partial_memLp hη i).integrable_sq)]
  exact h4

/-- A test function that is one near a bounded set. -/
private theorem spa_cut (D : C2Domain 2) : ∃ η : E 2 → ℝ, IsTestFunctionOn univ η ∧
    (∀ x ∈ closure D.carrier, η x = 1) ∧ ∀ x ∈ D.carrier, ∀ i, partialDeriv i η x = 0 := by
  obtain ⟨R, hR0, hR⟩ := D.isBounded.closure.subset_ball_lt 0 (0 : E 2)
  let f : ContDiffBump (0 : E 2) := ⟨R, R + 1, hR0, by linarith⟩
  have h1 : ∀ x ∈ Metric.ball (0 : E 2) R, f x = 1 := fun x hx =>
    f.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  refine ⟨f, ⟨f.contDiff, f.hasCompactSupport, subset_univ _⟩, fun x hx => h1 x (hR hx),
    fun x hx i => ?_⟩
  have h2 : (f : E 2 → ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (hR (subset_closure hx))] with y hy
    exact h1 y hy
  rw [partialDeriv, h2.fderiv_eq]
  simp

private theorem spa_exists (D : C2Domain 2) (hD : IsBoundedC3Domain D.carrier) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V),
      Nonempty (H1 D.carrier V) := by
  obtain ⟨hfin, C, hC⟩ := trc hD
  have hfin : IsFiniteMeasure D.surface := hfin
  obtain ⟨W, _, _, _, ⟨k⟩⟩ := exists_VS D D.surface ⟨C, hC⟩
  obtain ⟨V, _, _, _, ⟨h⟩⟩ := exists_VS D (0 : Measure (E 2)) ⟨0, fun η _ => by simp⟩
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have key : ∀ v : V, ∃ w : W, k.J w = h.J v ∧ ∀ i, k.G i w = h.G i v := fun v => by
    obtain ⟨w, h1, h2⟩ := k.full (h.J v) (fun i => h.G i v) (Lp.memLp _) (fun i => Lp.memLp _)
      (h.weak v)
    exact ⟨w, Lp.ext h1, fun i => Lp.ext (h2 i)⟩
  choose e he hg using key
  have hz : ∀ y : Lp ℝ 2 (0 : Measure (E 2)), y = 0 := fun y =>
    Lp.ext (by rw [ae_zero]; exact Filter.eventually_bot)
  have hin : ∀ v w : V, ⟪v, w⟫ = ⟪h.J v, h.J w⟫ + ∑ i, ⟪h.G i v, h.G i w⟫ := fun v w => by
    rw [h.inner_eq, hz (h.Tr v), inner_zero_left, add_zero]
  have hnm : ∀ v : V, ‖v‖ ^ 2 = ‖h.J v‖ ^ 2 + ∑ i, ‖h.G i v‖ ^ 2 := fun v => by
    simp only [← real_inner_self_eq_norm_sq, hin]
  let t : V →ₗ[ℝ] W :=
    { toFun := e
      map_add' := fun a b => k.inj (by simp only [map_add, he])
      map_smul' := fun c a => k.inj (by simp only [map_smul, he, RingHom.id_apply]) }
  have htb : ∀ v, ‖k.Tr (e v)‖ ≤ √|C| * ‖v‖ := fun v => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hC0, hnm]
    refine (spa_tr k hC (e v)).trans ?_
    rw [he, Finset.sum_congr rfl fun i _ => by rw [hg]]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  let Tr : V →L[ℝ] Lp ℝ 2 D.surface :=
    (k.Tr.toLinearMap.comp t).mkContinuous (√|C|) htb
  have hTr : ∀ v, Tr v = k.Tr (e v) := fun v => rfl
  have htest : ∀ (η : E 2 → ℝ) (v : V), IsTestFunctionOn univ η →
      h.J v =ᵐ[volume.restrict D.carrier] η → Tr v =ᵐ[D.surface] η := fun η v hη hv => by
    obtain ⟨w, h1, -, h3⟩ := k.test η hη
    have : w = e v := k.inj (by rw [he]; exact Lp.ext (h1.trans hv.symm))
    rw [hTr, ← this]
    exact h3
  obtain ⟨η, hη, hη1, hη2⟩ := spa_cut D
  obtain ⟨o, o1, o2, -⟩ := h.test η hη
  have hmem : ∀ᵐ x ∂(volume.restrict D.carrier), x ∈ D.carrier :=
    ae_restrict_mem D.isOpen.measurableSet
  have hsf : ∀ᵐ x ∂D.surface, x ∈ frontier D.carrier := by
    rw [C2Domain.surface]
    exact Measure.ae_smul_measure (ae_restrict_mem isClosed_frontier.measurableSet) _
  have hfull : ∀ (f : E 2 → ℝ) (g : Fin 2 → E 2 → ℝ), MemLp f 2 (volume.restrict D.carrier) →
      (∀ i, MemLp (g i) 2 (volume.restrict D.carrier)) →
      (∀ i, IsWeakPartialDerivOn D.carrier i f (g i)) →
      ∃ v, h.J v =ᵐ[volume.restrict D.carrier] f ∧
        ∀ i, h.G i v =ᵐ[volume.restrict D.carrier] g i := h.full
  exact ⟨V, _, _, ‹_›, ⟨{
    J := h.J
    G := h.G
    Tr := Tr
    one := o
    inner_eq := hin
    compact := h.compact
    denseRange := h.denseRange
    inj := h.inj
    weak := h.weak
    test := fun η hη => by
      obtain ⟨v, h1, h2, -⟩ := h.test η hη
      exact ⟨v, h1, h2, htest η v hη h1⟩
    dense := by
      refine h.dense.mono ?_
      rintro v ⟨η, hη, h1, h2, -⟩
      exact ⟨η, hη, h1, h2, htest η v hη h1⟩
    full := hfull
    one_J := by
      filter_upwards [o1, hmem] with x h1 h2
      rw [h1, hη1 x (subset_closure h2)]
    one_G := fun i => Lp.ext (by
      filter_upwards [o2 i, hmem, Lp.coeFn_zero ℝ 2 (volume.restrict D.carrier)] with x h1 h2 h3
      rw [h1, hη2 x h2 i, h3, Pi.zero_apply])
    one_Tr := by
      filter_upwards [htest η o hη o1, hsf] with x h1 h2
      exact h1.trans (hη1 x (frontier_subset_closure h2)) }⟩⟩

omit [CompleteSpace V] in
private theorem spa_h2 (D : C2Domain 2) (h : H1 D.carrier V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : V) (F : L2 D.carrier), (∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪F, h.J ζ⟫) →
      ∃ g : Fin 2 → V, Reg2 h u g ∧ ∀ i, ‖g i‖ ≤ C * (‖F‖ + ‖h.J u‖) := by
  obtain ⟨V', _, _, _, ⟨h'⟩⟩ := exists_VS D (0 : Measure (E 2)) ⟨0, fun η _ => by simp⟩
  obtain ⟨C, hC⟩ :=
    NeumannToolkit.h2_neumann D h'
  have hC0 : 0 ≤ |C| := abs_nonneg C
  refine ⟨√(1 + 2 * |C|), by positivity, fun u F hF => ?_⟩
  have h1 := hC (h.J u) F (fun i => h.G i u) (Lp.memLp _) (Lp.memLp _)
    (fun i => ⟨Lp.memLp _, h.weak u i⟩) (fun η hη => by
      obtain ⟨z, h1, h2, -⟩ := h.test η hη
      have h3 := hF z
      rw [inner_toFun (Filter.EventuallyEq.refl _ (F : E 2 → ℝ)) h1] at h3
      have h4 : ∀ i ∈ Finset.univ, Integrable (fun x => h.G i u x * partialDeriv i η x)
          (volume.restrict D.carrier) := fun i _ =>
        (Lp.memLp (h.G i u)).integrable_mul (test_partial_memLp hη i)
      rw [← h3, integral_finsetSum _ h4]
      exact Finset.sum_congr rfl fun i _ =>
        (inner_toFun (Filter.EventuallyEq.refl _ (h.G i u : E 2 → ℝ)) (h2 i)).symm)
  choose g hg1 hg2 hg3 using h1
  have h2 : ∀ i, ∃ w : V, h.J w = h.G i u ∧
      ∀ j, h.G j w =ᵐ[volume.restrict D.carrier] g i j := fun i => by
    obtain ⟨w, h3, h4⟩ := h.full (h.G i u) (g i) (Lp.memLp _) (hg1 i) (hg2 i)
    exact ⟨w, Lp.ext h3, h4⟩
  choose w hw1 hw2 using h2
  refine ⟨w, hw1, fun i => ?_⟩
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have e1 : ‖w i‖ ^ 2 = ‖h.G i u‖ ^ 2 + ∑ j, ∫ x in D.carrier, g i j x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, h.inner_eq, hw1, real_inner_self_eq_norm_sq]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [real_inner_self_eq_norm_sq, lp_norm_sq (hw2 i j)]
  have e2 : ∫ x in D.carrier, (F x ^ 2 + h.J u x ^ 2) = ‖F‖ ^ 2 + ‖h.J u‖ ^ 2 := by
    rw [integral_add (Lp.memLp F).integrable_sq (Lp.memLp (h.J u)).integrable_sq,
      lp_norm_sq (Filter.EventuallyEq.refl _ (F : E 2 → ℝ)),
      lp_norm_sq (Filter.EventuallyEq.refl _ (h.J u : E 2 → ℝ))]
  have e3 : ‖h.G i u‖ ^ 2 ≤ ‖F‖ * ‖h.J u‖ := by
    have h5 := hF u
    simp only [real_inner_self_eq_norm_sq] at h5
    calc ‖h.G i u‖ ^ 2 ≤ ∑ i, ‖h.G i u‖ ^ 2 :=
          Finset.single_le_sum (f := fun i => ‖h.G i u‖ ^ 2) (fun _ _ => by positivity)
            (Finset.mem_univ i)
      _ ≤ _ := h5 ▸ real_inner_le_norm _ _
  have e4 : ∀ j, ∫ x in D.carrier, g i j x ^ 2 ≤ |C| * (‖F‖ ^ 2 + ‖h.J u‖ ^ 2) := fun j => by
    refine (hg3 i j).trans ?_
    rw [e2]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  rw [e1, mul_pow, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  have h6 : 0 ≤ ‖F‖ * ‖h.J u‖ := by positivity
  nlinarith [e4 0, e4 1, sq_nonneg ‖F‖, sq_nonneg ‖h.J u‖, mul_nonneg hC0 h6]

private theorem exists_H1 (hΩ : IsBoundedC3Domain Ω) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V),
      Nonempty (H1 Ω V) := by
  obtain ⟨D, rfl, -⟩ := exists_C2Domain hΩ
  exact spa_exists D hΩ

private theorem h2_reg (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : V) (F : L2 Ω), (∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪F, h.J ζ⟫) →
      ∃ g : Fin 2 → V, Reg2 h u g ∧ ∀ i, ‖g i‖ ≤ C * (‖F‖ + ‖h.J u‖) := by
  obtain ⟨D, rfl, -⟩ := exists_C2Domain hΩ
  have _ : CompleteSpace V := inferInstance
  exact spa_h2 D h

private theorem finite_measures (hΩ : IsBoundedC3Domain Ω) : IsFiniteMeasure (volume.restrict Ω) ∧
    IsFiniteMeasure (surfaceMeasure Ω) ∧ IsOpen Ω ∧ MeasurableSet Ω := by
  have hs := (trc hΩ).1
  obtain ⟨D, rfl, -⟩ := exists_C2Domain hΩ
  exact ⟨inferInstance, hs, D.isOpen, D.isOpen.measurableSet⟩

end

/-! ### Products, compositions and the Neumann problem -/

section

variable [CompleteSpace V]

/-- The product of a square integrable function and a bounded continuous one. -/
private theorem prd_bdd {m : Measure (E 2)} {a g : E 2 → ℝ} (ha : MemLp a 2 m) (hg : Continuous g)
    (hc : HasCompactSupport g) : MemLp (fun x => a x * g x) 2 m := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hg
  have h1 : MemLp g ⊤ m := memLp_top_of_bound hg.aestronglyMeasurable B (.of_forall hB)
  exact ha.mul h1 (r := 2) |>.congr_norm (ha.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun x => by simp)

private theorem prd_int {m : Measure (E 2)} {a b : E 2 → ℝ} (ha : MemLp a 2 m) (hb : MemLp b 2 m) :
    Integrable (fun x => a x * b x) m := ha.integrable_mul hb

private theorem prd_partial_cont {φ : E 2 → ℝ} {U : Set (E 2)} (hφ : IsTestFunctionOn U φ)
    (i : Fin 2) :
    Continuous (partialDeriv i φ) ∧ HasCompactSupport (partialDeriv i φ) :=
  ⟨(hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const,
    hφ.2.1.fderiv_apply (𝕜 := ℝ) _⟩

private theorem prd_test_partial {m : Measure (E 2)} [IsFiniteMeasureOnCompacts m] {η : E 2 → ℝ}
    (hη : IsTestFunctionOn univ η) (i : Fin 2) : MemLp (partialDeriv i η) 2 m :=
  (prd_partial_cont hη i).1.memLp_of_hasCompactSupport (prd_partial_cont hη i).2

omit [CompleteSpace V] in
/-- The weak product rule. -/
private theorem prd_weak (h : H1 Ω V) (u v : V) (i : Fin 2) :
    IsWeakPartialDerivOn Ω i (fun x => h.J u x * h.J v x)
      (fun x => h.J u x * h.G i v x + h.J v x * h.G i u x) := by
  intro φ hφ
  have hA := prd_bdd (Lp.memLp (h.J v)) (prd_partial_cont hφ i).1 (prd_partial_cont hφ i).2
  have hB := prd_bdd (Lp.memLp (h.G i v)) hφ.1.continuous hφ.2.1
  have hC := prd_bdd (Lp.memLp (h.J v)) hφ.1.continuous hφ.2.1
  have key (u : V) : (∫ x in Ω, h.J u x * h.J v x * partialDeriv i φ x) +
      ∫ x in Ω, (h.J u x * h.G i v x + h.J v x * h.G i u x) * φ x =
      ⟪h.J u, hA.toLp _⟫ + ⟪h.J u, hB.toLp _⟫ + ⟪h.G i u, hC.toLp _⟫ := by
    rw [inner_toFun .rfl hA.coeFn_toLp, inner_toFun .rfl hB.coeFn_toLp,
      inner_toFun .rfl hC.coeFn_toLp, add_assoc,
      ← integral_add (prd_int (Lp.memLp (h.J u)) hB)
        (prd_int (Lp.memLp (h.G i u)) hC)]
    congr 1
    · exact integral_congr_ae (.of_forall fun x => by ring)
    · exact integral_congr_ae (.of_forall fun x => by ring)
  have h0 : (fun u : V => ⟪h.J u, hA.toLp _⟫ + ⟪h.J u, hB.toLp _⟫ + ⟪h.G i u, hC.toLp _⟫) =
      fun _ => (0 : ℝ) := by
    refine Continuous.ext_on h.dense (by fun_prop) continuous_const ?_
    rintro w ⟨η, hη, h1, h2, -⟩
    simp only
    rw [← key w]
    have hψ : IsTestFunctionOn Ω (fun x => η x * φ x) :=
      ⟨hη.1.mul hφ.1, hφ.2.1.mul_left, (tsupport_mul_subset_right).trans hφ.2.2⟩
    have h3 := h.weak v i _ hψ
    have h4 (x : E 2) : partialDeriv i (fun x => η x * φ x) x =
        η x * partialDeriv i φ x + φ x * partialDeriv i η x := by
      simp only [partialDeriv]
      rw [fderiv_fun_mul (hη.1.differentiable (by simp) x) (hφ.1.differentiable (by simp) x)]
      simp
    have h5 := prd_partial_cont hη i
    have i1 := prd_int (Lp.memLp (h.J v))
      (prd_bdd (test_memLp' (μ := volume.restrict Ω) hη) (prd_partial_cont hφ i).1
        (prd_partial_cont hφ i).2)
    have i2 := prd_int (Lp.memLp (h.J v))
      (prd_bdd (prd_test_partial hη i) hφ.1.continuous hφ.2.1)
    have i3 := prd_int (Lp.memLp (h.G i v))
      (prd_bdd (test_memLp' (μ := volume.restrict Ω) hη) hφ.1.continuous hφ.2.1)
    have e1 : ∫ x in Ω, h.J w x * h.J v x * partialDeriv i φ x =
        ∫ x in Ω, h.J v x * (η x * partialDeriv i φ x) :=
      integral_congr_ae (h1.mono fun x hx => by simp only [hx]; ring)
    have e2 : ∫ x in Ω, (h.J w x * h.G i v x + h.J v x * h.G i w x) * φ x =
        (∫ x in Ω, h.G i v x * (η x * φ x)) +
          ∫ x in Ω, h.J v x * (partialDeriv i η x * φ x) := by
      rw [← integral_add i3 i2]
      refine integral_congr_ae ?_
      filter_upwards [h1, h2 i] with x hx hx'
      simp only [hx, hx']; ring
    have e3 : ∫ x in Ω, h.J v x * partialDeriv i (fun x => η x * φ x) x =
        (∫ x in Ω, h.J v x * (η x * partialDeriv i φ x)) +
          ∫ x in Ω, h.J v x * (partialDeriv i η x * φ x) := by
      rw [← integral_add i1 i2]
      exact integral_congr_ae (.of_forall fun x => by simp only [h4]; ring)
    rw [e1, e2]
    rw [e3] at h3
    linarith
  have h1 := key u
  rw [congrFun h0 u] at h1
  linarith

omit [CompleteSpace V] in
private theorem h1_mul (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (u v : V)
    (hp : MemLp (fun x => h.J u x * h.J v x) 2 (volume.restrict Ω))
    (hd : ∀ i, MemLp (fun x => h.J u x * h.G i v x + h.J v x * h.G i u x) 2
      (volume.restrict Ω)) :
    ∃ w : V, h.J w =ᵐ[volume.restrict Ω] (fun x => h.J u x * h.J v x) ∧
      ∀ i, h.G i w =ᵐ[volume.restrict Ω] fun x => h.J u x * h.G i v x + h.J v x * h.G i u x := by
  have _ := hΩ
  exact h.full _ _ hp hd fun i => prd_weak h u v i

omit [CompleteSpace V] in
/-- The weak chain rule for functions with compact support. -/
private theorem prd_chain (hf : IsFiniteMeasure (volume.restrict Ω)) (h : H1 Ω V) {f : ℝ → ℝ}
    (hfd : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (u : V) (i : Fin 2) :
    IsWeakPartialDerivOn Ω i (fun x => f (h.J u x)) (fun x => deriv f (h.J u x) * h.G i u x) := by
  intro φ hφ
  have hf0 : Continuous f := hfd.continuous
  have hf1 : Continuous (deriv f) := hfd.continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf0
  obtain ⟨B', hB'⟩ := hfc.deriv.exists_bound_of_continuous hf1
  obtain ⟨u₁, hu₁, hlim⟩ := mem_closure_iff_seq_limit.1 (h.dense u)
  have hJ : Tendsto (fun n => h.J (u₁ n)) atTop (𝓝 (h.J u)) := (h.J.continuous.tendsto u).comp hlim
  have hG : Tendsto (fun n => h.G i (u₁ n)) atTop (𝓝 (h.G i u)) :=
    ((h.G i).continuous.tendsto u).comp hlim
  obtain ⟨ψ, hψ, hae⟩ := ae_sub ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hJ)
  have hGψ := hG.comp hψ.tendsto_atTop
  choose η hη h1 h2 _ using hu₁
  -- the identity for the smooth functions
  have hsm (n : ℕ) : ∫ x in Ω, f (h.J (u₁ n) x) * partialDeriv i φ x =
      -∫ x in Ω, deriv f (h.J (u₁ n) x) * h.G i (u₁ n) x * φ x := by
    rw [integral_congr_ae ((h1 n).mono fun x hx => by simp only [hx] :
        (fun x => f (h.J (u₁ n) x) * partialDeriv i φ x) =ᵐ[volume.restrict Ω]
          fun x => f (η n x) * partialDeriv i φ x),
      integral_congr_ae (((h1 n).and (h2 n i)).mono fun x hx => by simp only [hx.1, hx.2] :
        (fun x => deriv f (h.J (u₁ n) x) * h.G i (u₁ n) x * φ x) =ᵐ[volume.restrict Ω]
          fun x => deriv f (η n x) * partialDeriv i (η n) x * φ x)]
    have hd : Differentiable ℝ (η n) := (hη n).1.differentiable (by simp)
    have hdf : Differentiable ℝ f := hfd.differentiable one_ne_zero
    have hD (x : E 2) : fderiv ℝ (fun y => f (η n y)) x (EuclideanSpace.single i 1) =
        deriv f (η n x) * partialDeriv i (η n) x := by
      have hc : HasFDerivAt (fun y => f (η n y)) (deriv f (η n x) • fderiv ℝ (η n) x) x :=
        (hdf (η n x)).hasDerivAt.comp_hasFDerivAt x (hd x).hasFDerivAt
      rw [hc.fderiv]
      simp [partialDeriv]
    have hz (x : E 2) (hx : x ∉ Ω) : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [partialDeriv, fderiv_of_notMem_tsupport ℝ (hz x hx)],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport (hz x hx)]]
    have c0 : Continuous fun x => f (η n x) := hf0.comp (hη n).1.continuous
    have c1 : Continuous fun x => deriv f (η n x) * partialDeriv i (η n) x :=
      (hf1.comp (hη n).1.continuous).mul (prd_partial_cont (hη n) i).1
    have c2 := prd_partial_cont hφ i
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun x => f (η n x)) (g := φ) (v := EuclideanSpace.single i 1)
      (by
        simp only [hD]
        exact (c1.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
      ((c0.mul c2.1).integrable_of_hasCompactSupport c2.2.mul_left)
      ((c0.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
      (fun x _ => (hdf (η n x)).comp x (hd x)) (fun x _ => (hφ.1.differentiable (by simp)) x)
    simp only [hD] at this
    exact this
  have hφ2 : MemLp φ 2 (volume.restrict Ω) :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hφd : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
    (prd_partial_cont hφ i).1.memLp_of_hasCompactSupport (prd_partial_cont hφ i).2
  have m0 (w : V) : AEStronglyMeasurable (fun x => f (h.J w x)) (volume.restrict Ω) :=
    hf0.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have m1 (w : V) : AEStronglyMeasurable (fun x => deriv f (h.J w x)) (volume.restrict Ω) :=
    hf1.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have l0 : Tendsto (fun n => ∫ x in Ω, f (h.J (u₁ (ψ n)) x) * partialDeriv i φ x) atTop
      (𝓝 (∫ x in Ω, f (h.J u x) * partialDeriv i φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => B * ‖partialDeriv i φ x‖)
      (fun n => (m0 _).mul hφd.aestronglyMeasurable)
      ((hφd.integrable (by norm_num)).norm.const_mul B)
      (fun n => .of_forall fun x => ?_) (hae.mono fun x hx => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    · exact ((hf0.tendsto _).comp hx).mul_const _
  have l1 := ws_lim (μ := volume.restrict Ω) (A := fun n x => deriv f (h.J (u₁ (ψ n)) x))
    (A₀ := fun x => deriv f (h.J u x)) (χ := fun n => h.G i (u₁ (ψ n))) (χ₀ := h.G i u)
    (M := B') (C := (⨆ n, ‖h.G i (u₁ (ψ n))‖) ^ 2) (fun n => m1 _) (m1 _)
    (fun n => .of_forall fun x => hB' _)
    (hae.mono fun x hx => (hf1.tendsto _).comp hx) (fun n => Lp.memLp _)
    (fun n => by
      have e : ∫ x in Ω, h.G i (u₁ (ψ n)) x ^ 2 = ‖h.G i (u₁ (ψ n))‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_toFun .rfl .rfl]
        exact integral_congr_ae (.of_forall fun x => by ring)
      rw [e]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_ciSup (f := fun n => ‖h.G i (u₁ (ψ n))‖)
        (hGψ.norm.bddAbove_range) n) 2)
    (fun k hk => by
      have e (w : V) : ∫ x in Ω, k x * h.G i w x = ⟪hk.toLp k, h.G i w⟫ :=
        (inner_toFun hk.coeFn_toLp .rfl).symm
      simp only [e]
      exact tendsto_const_nhds.inner hGψ) hφ2
  have e2 (w : V) : ∫ x in Ω, deriv f (h.J w x) * h.G i w x * φ x =
      ∫ x in Ω, φ x * (deriv f (h.J w x) * h.G i w x) :=
    integral_congr_ae (.of_forall fun x => by ring)
  rw [e2]
  refine tendsto_nhds_unique l0 (l1.neg.congr fun n => ?_)
  rw [hsm, e2]

omit [CompleteSpace V] in
private theorem h1_comp (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (u : V) {R : ℝ} (hR : ∀ᵐ x ∂(volume.restrict Ω), |h.J u x| ≤ R) :
    ∃ w : V, h.J w =ᵐ[volume.restrict Ω] (fun x => f (h.J u x)) ∧
      ∀ i, h.G i w =ᵐ[volume.restrict Ω] fun x => deriv f (h.J u x) * h.G i u x := by
  have hfin := (finite_measures hΩ).1
  have hc0 := hf.continuous
  have hc1 : Continuous (deriv f) := hf.continuous_deriv le_rfl
  let χ : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hχ {t : ℝ} (ht : |t| ≤ R) : χ =ᶠ[𝓝 t] 1 := by
    refine χ.eventuallyEq_one_of_mem_ball ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact lt_of_le_of_lt (ht.trans (le_abs_self R)) (lt_add_one _)
  have hg : ContDiff ℝ 1 (fun t => χ t * f t) := χ.contDiff.mul hf
  have hgc : HasCompactSupport (fun t => χ t * f t) := χ.hasCompactSupport.mul_right
  have e0 : (fun x => χ (h.J u x) * f (h.J u x)) =ᵐ[volume.restrict Ω]
      fun x => f (h.J u x) :=
    hR.mono fun x hx => by simp only [(hχ hx).self_of_nhds, Pi.one_apply, one_mul]
  have e1 (i : Fin 2) : (fun x => deriv (fun t => χ t * f t) (h.J u x) * h.G i u x)
      =ᵐ[volume.restrict Ω] fun x => deriv f (h.J u x) * h.G i u x :=
    hR.mono fun x hx => by
      have : (fun t => χ t * f t) =ᶠ[𝓝 (h.J u x)] f :=
        (hχ hx).mono fun t ht => by simp only [ht, Pi.one_apply, one_mul]
      simp only [this.deriv_eq]
  have m0 : AEStronglyMeasurable (fun x => f (h.J u x)) (volume.restrict Ω) :=
    hc0.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have m1 : AEStronglyMeasurable (fun x => deriv f (h.J u x)) (volume.restrict Ω) :=
    hc1.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hc0.continuousOn
  obtain ⟨B', hB'⟩ :=
    (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hc1.continuousOn
  refine h.full _ _ (MemLp.of_bound m0 B (hR.mono fun x hx => hB _ (abs_le.1 hx))) (fun i => ?_)
    fun i => weak_congr (prd_chain hfin h hg hgc u i) e0 (e1 i)
  exact MemLp.mul (p := ⊤) (q := 2) (r := 2)
    (memLp_top_of_bound m1 B' (hR.mono fun x hx => hB' _ (abs_le.1 hx))) (Lp.memLp (h.G i u))
omit [CompleteSpace V] in
/-- The mean of a function is its inner product with the constant one. -/
private theorem prd_mean (h : H1 Ω V) (a : L2 Ω) : ∫ x in Ω, a x = ⟪h.J h.one, a⟫ := by
  rw [inner_toFun h.one_J .rfl]
  exact integral_congr_ae (.of_forall fun x => (one_mul _).symm)

omit [CompleteSpace V] in
/-- A function with vanishing gradient and mean is zero. -/
private theorem prd_const (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (u : V) (hG : ∀ i, h.G i u = 0)
    (hm : ⟪h.J h.one, h.J u⟫ = 0) : h.J u = 0 := by
  obtain ⟨hfin, -, hO, hOm⟩ := finite_measures hΩ
  obtain ⟨D, hD, -⟩ := exists_C2Domain hΩ
  have hbd : ∀ p ∈ frontier Ω, ∃ ρ : E 2 → ℝ, ContDiffAt ℝ 1 ρ p ∧ fderiv ℝ ρ p ≠ 0 ∧
      ∀ᶠ x in 𝓝 p, x ∈ Ω ↔ ρ x < 0 := by
    intro p hp
    have hc := D.contDiff_ρ.continuous
    have e : Ω = {x | D.ρ x < 0} := hD ▸ D.carrier_eq
    refine ⟨D.ρ, D.contDiff_ρ.contDiffAt.of_le (by norm_num), D.fderiv_ne_zero p ?_,
      .of_forall fun x => by rw [e]; rfl⟩
    have h1 : p ∈ frontier {x | D.ρ x < 0} := e ▸ hp
    exact frontier_lt_subset_eq hc continuous_const h1
  obtain ⟨-, k, hk⟩ := MathlibExt.Analysis.PDE.DivergenceFormUniqueness.ae_const_of_weak_neumann
    hO hΩ.2.1 hΩ.1.isPreconnected hbd (u := h.J u) (J := 0) (G := 0) one_pos (Lp.memLp _)
    MemLp.zero MemLp.zero (fun i => weak_congr (h.weak u i) .rfl
      (by rw [hG i]; exact Lp.coeFn_zero _ _ _)) (fun φ _ => by simp) (by simp)
  have h1 : (0 : ℝ) = k * (volume.restrict Ω).real univ := by
    rw [← hm, ← prd_mean, integral_congr_ae hk, integral_const, smul_eq_mul, mul_comm]
  have h2 : 0 < (volume.restrict Ω).real univ := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [Measure.restrict_apply_univ]
    exact (hO.measure_pos volume hΩ.1.nonempty).ne'
  have h3 : k = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact h
    · exact absurd h h2.ne'
  refine Lp.ext ?_
  filter_upwards [hk, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx hx'
  rw [hx, hx', h3, Pi.zero_apply]

/-- The Poincaré inequality with the mean written as an inner product. -/
private theorem prd_poincare (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : V, ‖h.J u‖ ≤ C * (∑ i, ‖h.G i u‖ + |⟪h.J h.one, h.J u⟫|) := by
  by_contra hcon
  push Not at hcon
  have hcon' (n : ℕ) : ∃ u : V, ‖h.J u‖ = 1 ∧
      ∑ i, ‖h.G i u‖ + |⟪h.J h.one, h.J u⟫| ≤ 1 / ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨u, hu⟩ := hcon ((n : ℝ) + 1) hn.le
    have hs : 0 ≤ ∑ i, ‖h.G i u‖ + |⟪h.J h.one, h.J u⟫| := by positivity
    have h0 : 0 < ‖h.J u‖ := lt_of_le_of_lt (by positivity) hu
    refine ⟨‖h.J u‖⁻¹ • u, ?_, ?_⟩
    · rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · simp only [map_smul, norm_smul, norm_inv, norm_norm, inner_smul_right, abs_mul, abs_inv,
        abs_norm]
      rw [← Finset.mul_sum, ← mul_add, inv_mul_le_iff₀ h0, mul_one_div, le_div_iff₀ hn, mul_comm]
      exact hu.le
  choose u hu1 hu2 using hcon'
  have hb (n : ℕ) : ‖u n‖ ^ 2 ≤ 3 := by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    have h2 (i : Fin 2) : ‖h.G i (u n)‖ ≤ 1 := by
      have := Finset.single_le_sum (f := fun i => ‖h.G i (u n)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
      linarith [hu2 n, abs_nonneg ⟪h.J h.one, h.J (u n)⟫]
    rw [← real_inner_self_eq_norm_sq, h.inner_eq]
    simp only [real_inner_self_eq_norm_sq, Fin.sum_univ_two, hu1]
    nlinarith [h2 0, h2 1, norm_nonneg (h.G 0 (u n)), norm_nonneg (h.G 1 (u n))]
  obtain ⟨ψ, hψ, z, hz⟩ := wk_sub_H hb
  have hK := h.compact.isCompact_closure_image_closedBall (𝕜₁ := ℝ) 2
  obtain ⟨y, -, θ, hθ, hy⟩ := hK.tendsto_subseq (x := fun n => h.J (u (ψ n))) fun n =>
    subset_closure ⟨u (ψ n), mem_closedBall_zero_iff.2 (by
      nlinarith [hb (ψ n), norm_nonneg (u (ψ n))]), rfl⟩
  have hweak {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (A : V →L[ℝ] H) {a : H} (ha : Tendsto (fun n => A (u (ψ (θ n)))) atTop (𝓝 a)) :
      A z = a := by
    refine ext_inner_right ℝ fun w => ?_
    have h1 := (hz (ContinuousLinearMap.adjoint A w)).comp hθ.tendsto_atTop
    simp only [Function.comp_def, ContinuousLinearMap.adjoint_inner_right] at h1
    exact tendsto_nhds_unique h1 (ha.inner tendsto_const_nhds)
  have hlim : Tendsto (fun n => 1 / (((ψ (θ n) : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hψ.comp hθ).tendsto_atTop
  have hJz : h.J z = y := hweak h.J hy
  have hGz (i : Fin 2) : h.G i z = 0 := by
    refine hweak (h.G i) (squeeze_zero_norm (fun n => ?_) hlim)
    have := Finset.single_le_sum (f := fun i => ‖h.G i (u (ψ (θ n)))‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith [hu2 (ψ (θ n)), abs_nonneg ⟪h.J h.one, h.J (u (ψ (θ n)))⟫]
  have hmz : ⟪h.J h.one, h.J z⟫ = 0 := by
    rw [hJz]
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := h.J h.one)).inner hy)
      (squeeze_zero_norm (fun n => ?_) hlim)
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (h.G i (u (ψ (θ n))))
    rw [Real.norm_eq_abs]
    linarith! [hu2 (ψ (θ n))]
  have h0 := prd_const hΩ h z hGz hmz
  have h1 : ‖y‖ = 1 := tendsto_nhds_unique hy.norm (by simp [hu1])
  rw [← hJz, h0, norm_zero] at h1
  exact zero_ne_one h1

private theorem poincare (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : V, ‖h.J u‖ ≤ C * (∑ i, ‖h.G i u‖ + |∫ x in Ω, h.J u x|) := by
  obtain ⟨C, hC, hu⟩ := prd_poincare hΩ h
  exact ⟨C, hC, fun u => by rw [prd_mean h]; exact hu u⟩

/-- The solution operator of the Neumann problem in an abstract Hilbert space. -/
private theorem prd_abs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : V →L[ℝ] H) (G : Fin 2 → V →L[ℝ] H) (o : V)
    (hin : ∀ v w, ⟪v, w⟫ = ⟪J v, J w⟫ + ∑ i, ⟪G i v, G i w⟫) (ho : ∀ i, G i o = 0)
    (hvol : 0 < ⟪J o, J o⟫) {C : ℝ}
    (hP : ∀ u, ‖J u‖ ≤ C * (∑ i, ‖G i u‖ + |⟪J o, J u⟫|)) :
    ∃ N : (H × (Fin 2 → H)) →L[ℝ] V, ∀ (γ : H) (F : Fin 2 → H),
      ⟪J o, J (N (γ, F))⟫ = 0 ∧ (⟪J o, γ⟫ = 0 → ∀ ζ, ∑ i, ⟪G i (N (γ, F)), G i ζ⟫ =
        ⟪γ, J ζ⟫ + ∑ i, ⟪F i, G i ζ⟫) := by
  let e₀ : V := ContinuousLinearMap.adjoint J (J o)
  let A : V →L[ℝ] V := ∑ i, (ContinuousLinearMap.adjoint (G i)).comp (G i) +
    (innerSL ℝ e₀).smulRight e₀
  have hA (u v : V) : ⟪A u, v⟫ = ∑ i, ⟪G i u, G i v⟫ +
      ⟪J o, J u⟫ * ⟪J o, J v⟫ := by
    simp only [A, e₀, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left, sum_inner,
      inner_smul_left, ContinuousLinearMap.adjoint_inner_left, conj_trivial]
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp A
  have hB : IsCoercive B := by
    refine ⟨(3 * C ^ 2 + 1)⁻¹, by positivity, fun u => ?_⟩
    change _ ≤ ⟪A u, u⟫
    rw [hA, mul_assoc, inv_mul_le_iff₀ (by positivity), ← real_inner_self_eq_norm_mul_norm,
      hin]
    simp only [real_inner_self_eq_norm_sq, Fin.sum_univ_two]
    have h1 := hP u
    simp only [Fin.sum_univ_two] at h1
    set a := ‖G 0 u‖
    set b := ‖G 1 u‖
    set m := ⟪J o, J u⟫
    have h2 : ‖J u‖ ^ 2 ≤ (C * (a + b + |m|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (a + b + |m|) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + m ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - |m|), sq_nonneg (b - |m|), sq_abs m]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg C), sq_nonneg m]
  let e := hB.continuousLinearEquivOfBilin
  have he (u v : V) : ⟪e u, v⟫ = ⟪A u, v⟫ := hB.continuousLinearEquivOfBilin_apply u v
  -- the projection onto the functions of mean zero
  let P : H →L[ℝ] H := ContinuousLinearMap.id ℝ (H) -
    (⟪J o, J o⟫⁻¹ • innerSL ℝ (J o)).smulRight (J o)
  have hP1 (γ : H) : P γ = γ -
      (⟪J o, J o⟫⁻¹ * ⟪J o, γ⟫) • J o := by
    simp [P]
  let R : (H × (Fin 2 → H)) →L[ℝ] V :=
    ((ContinuousLinearMap.adjoint J).comp P).comp (ContinuousLinearMap.fst ℝ _ _) +
      ∑ i, ((ContinuousLinearMap.adjoint (G i)).comp (ContinuousLinearMap.proj i)).comp
        (ContinuousLinearMap.snd ℝ _ _)
  have hR (γ : H) (F : Fin 2 → H) (ζ : V) :
      ⟪R (γ, F), ζ⟫ = ⟪P γ, J ζ⟫ + ∑ i, ⟪F i, G i ζ⟫ := by
    simp only [R, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      inner_add_left, sum_inner, ContinuousLinearMap.adjoint_inner_left]
  refine ⟨(e.symm : V →L[ℝ] V).comp R, fun γ F => ?_⟩
  set p := ((e.symm : V →L[ℝ] V).comp R) (γ, F) with hp
  have heq (ζ : V) : ∑ i, ⟪G i p, G i ζ⟫ + ⟪J o, J p⟫ * ⟪J o, J ζ⟫ =
      ⟪P γ, J ζ⟫ + ∑ i, ⟪F i, G i ζ⟫ := by
    rw [← hA, ← he, ← hR, hp]
    simp
  have hm : ⟪J o, J p⟫ = 0 := by
    have h1 := heq o
    have h2 : ⟪P γ, J o⟫ = 0 := by
      rw [hP1, inner_sub_left, inner_smul_left, conj_trivial, real_inner_comm γ]
      field_simp
      ring
    rw [h2] at h1
    simp only [ho, inner_zero_right, Finset.sum_const_zero, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_right hvol.ne'
  refine ⟨hm, fun hγ ζ => ?_⟩
  have h1 := heq ζ
  rw [hm, zero_mul, add_zero, hP1, hγ, mul_zero, zero_smul, sub_zero] at h1
  exact h1

/-- The solution operator of the Neumann problem `-Δ p = γ - div F`. -/
private theorem neumann_solver (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) :
    ∃ N : (L2 Ω × (Fin 2 → L2 Ω)) →L[ℝ] V, ∀ (γ : L2 Ω) (F : Fin 2 → L2 Ω),
      (∫ x in Ω, h.J (N (γ, F)) x = 0) ∧
      ((∫ x in Ω, γ x = 0) → ∀ ζ, ∑ i, ⟪h.G i (N (γ, F)), h.G i ζ⟫ =
        ⟪γ, h.J ζ⟫ + ∑ i, ⟪F i, h.G i ζ⟫) := by
  obtain ⟨C, -, hP⟩ := prd_poincare hΩ h
  have hvol : 0 < ⟪h.J h.one, h.J h.one⟫ := by
    rw [← prd_mean, integral_congr_ae h.one_J, integral_const, smul_eq_mul, mul_one]
    have := (finite_measures hΩ).1
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [Measure.restrict_apply_univ]
    exact ((finite_measures hΩ).2.2.1.measure_pos volume hΩ.1.nonempty).ne'
  obtain ⟨N, hN⟩ := prd_abs h.J h.G h.one h.inner_eq h.one_G hvol hP
  exact ⟨N, fun γ F => ⟨by rw [prd_mean h]; exact (hN γ F).1,
    fun hγ => (hN γ F).2 (by rw [← prd_mean h, hγ])⟩⟩

end

/-! ### Sobolev inequalities -/

section

private theorem sob_gns : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E 2 → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
    ∫ x, u x ^ 2 ≤ (C * ∫ x, ‖fderiv ℝ u x‖) ^ 2 := by
  refine ⟨(eLpNormLESNormFDerivOneConst (volume : Measure (E 2)) 2 : ℝ), by positivity, ?_⟩
  intro u hu hc
  have hp : NNReal.HolderConjugate (Module.finrank ℝ (E 2) : ℝ≥0) 2 := by
    have : Module.finrank ℝ (E 2) = 2 := by simp
    rw [this]
    exact NNReal.HolderConjugate.two_two
  have h1 := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure (E 2)) hu hc hp
  have hum : MemLp u 2 (volume : Measure (E 2)) := hu.continuous.memLp_of_hasCompactSupport hc
  have hd : Integrable (fderiv ℝ u) (volume : Measure (E 2)) :=
    (hu.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ))
  have h2 : (eLpNorm u 2 (volume : Measure (E 2))).toReal ^ 2 = ∫ x, u x ^ 2 := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      hum.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x => sq_nonneg _)]
    norm_num
  rw [← h2]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
  have h3 := ENNReal.toReal_mono (by
    refine ENNReal.mul_ne_top (by simp) ?_
    exact (memLp_one_iff_integrable.2 hd).eLpNorm_ne_top) h1
  rw [ENNReal.toReal_mul] at h3
  refine h3.trans (le_of_eq ?_)
  rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hd.1]
  simp

/-- The norm of the derivative is comparable with the partial derivatives. -/
private theorem sob_norm_fderiv (f : E 2 → ℝ) (x : E 2) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ ∑ i, partialDeriv i f x ^ 2 := by
  have h0 : 0 ≤ ∑ i, partialDeriv i f x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : ‖fderiv ℝ f x‖ ≤ √(∑ i, partialDeriv i f x ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w => ?_
    have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; fin_cases j <;> simp [Fin.sum_univ_two]
    have h1 : fderiv ℝ f x w = ∑ i, w i * partialDeriv i f x := by
      conv_lhs => rw [hw]
      simp [partialDeriv]
    rw [h1, EuclideanSpace.norm_eq, ← Real.sqrt_mul h0, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => w i) (fun i => partialDeriv i f x)
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  calc _ ≤ √(∑ i, partialDeriv i f x ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := Real.sq_sqrt h0

private theorem sob_partial_le (f : E 2 → ℝ) (x : E 2) (i : Fin 2) :
    |partialDeriv i f x| ≤ ‖fderiv ℝ f x‖ := by
  have := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
  simpa [partialDeriv] using this

/-- The cutoff derivative is concentrated in a layer. -/
private theorem sob_st_deriv {r : ℝ} (hr : deriv Real.smoothTransition r ≠ 0) : 0 < r ∧ r < 1 := by
  constructor
  · by_contra h
    refine hr (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_))
    rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 h)]
    exact Real.smoothTransition.nonneg y
  · by_contra h
    refine hr (IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_))
    rw [Real.smoothTransition.one_of_one_le (not_lt.1 h)]
    exact Real.smoothTransition.le_one y

/-- The integral of the layer term. -/
private theorem sob_layer (D : C2Domain 2) (hD3 : ContDiff ℝ 3 D.ρ) : ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧
    ∀ f : E 2 → ℝ, ContDiff ℝ 1 f → (∀ x, 0 ≤ f x) → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∫ x, ‖fderiv ℝ (fun y => f y * Real.smoothTransition (-(D.ρ y / ε))) x‖ ≤
        C * ∫ x in D.carrier, (f x + ‖fderiv ℝ f x‖) := by
  have hK : IsCompact (closure D.carrier) := D.isBounded.isCompact_closure
  have hρc : Continuous D.ρ := hD3.continuous
  have hdc : Continuous (fderiv ℝ D.ρ) := hD3.continuous_fderiv (by norm_num)
  have hcl : ∀ x ∈ closure D.carrier, D.ρ x ≤ 0 := by
    intro x hx
    have : closure D.carrier ⊆ {x | D.ρ x ≤ 0} :=
      closure_minimal (fun y hy => by rw [D.carrier_eq] at hy; exact le_of_lt (mem_ofPred.1 hy))
        (isClosed_le hρc continuous_const)
    exact this hx
  have hne : (closure D.carrier).Nonempty := D.isConnected.nonempty.closure
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
    (f := fun x => ‖fderiv ℝ D.ρ x‖ ^ 2 - D.ρ x) (by fun_prop)
  set m := ‖fderiv ℝ D.ρ x₀‖ ^ 2 - D.ρ x₀ with hm
  have hm0 : 0 < m := by
    rcases (hcl x₀ hx₀).lt_or_eq with h | h
    · have := sq_nonneg ‖fderiv ℝ D.ρ x₀‖; linarith
    · have := norm_pos_iff.2 (D.fderiv_ne_zero x₀ h)
      rw [hm, h, sub_zero]; positivity
  have hpc : ∀ i, ContDiff ℝ 1 (partialDeriv i D.ρ) := by
    intro i
    have : ContDiff ℝ 1 (fderiv ℝ D.ρ) := hD3.fderiv_right (by norm_num)
    exact this.clm_apply contDiff_const
  have hp2 : ∀ i, Continuous (partialDeriv i (partialDeriv i D.ρ)) := fun i =>
    ((hpc i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨R₁, hR₁⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ D.ρ) hdc.continuousOn
  have hR₂ : ∀ i, ∃ R, ∀ x ∈ closure D.carrier, ‖partialDeriv i (partialDeriv i D.ρ) x‖ ≤ R :=
    fun i => hK.exists_bound_of_continuousOn (hp2 i).continuousOn
  choose R₂ hR₂ using hR₂
  set c := √(m / 2) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  set R := |R₁| + ∑ i, |R₂ i| with hR
  have hR0 : 0 ≤ R := by positivity
  refine ⟨1 + 2 * R / c, m / 2, by positivity, by positivity, ?_⟩
  intro f hf hf0 ε hε hε₀
  set H : E 2 → ℝ := fun y => Real.smoothTransition (-(D.ρ y / ε)) with hH
  have hst : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  have hin : ContDiff ℝ 1 (fun y => -(D.ρ y / ε)) :=
    ((hD3.of_le (by norm_num)).div_const ε).neg
  have hHc : ContDiff ℝ 1 H := hst.comp hin
  have hH0 : ∀ x, 0 ≤ H x := fun x => Real.smoothTransition.nonneg _
  have hH1 : ∀ x, H x ≤ 1 := fun x => Real.smoothTransition.le_one _
  have hHz : ∀ x, x ∉ D.carrier → H x = 0 := by
    intro x hx
    rw [D.carrier_eq] at hx
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : 0 ≤ D.ρ x := not_lt.1 hx
    have := div_nonneg this hε.le
    linarith
  have hHs : HasCompactSupport H := HasCompactSupport.intro hK fun x hx =>
    hHz x fun h' => hx (subset_closure h')
  set s : E 2 → ℝ := fun x => deriv Real.smoothTransition (-(D.ρ x / ε)) / ε with hs
  have hs0 : ∀ x, 0 ≤ s x := fun x => div_nonneg Real.smoothTransition.monotone.deriv_nonneg hε.le
  have hfd : ∀ x, fderiv ℝ H x = -(s x) • fderiv ℝ D.ρ x := by
    intro x
    have h1 : HasFDerivAt (fun y => -(D.ρ y / ε)) (-(ε⁻¹ • fderiv ℝ D.ρ x)) x := by
      have := (((hD3.differentiable (by norm_num)) x).hasFDerivAt.const_mul ε⁻¹).neg
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp [div_eq_inv_mul]
    have h2 := ((hst.differentiable one_ne_zero) (-(D.ρ x / ε))).hasDerivAt.comp_hasFDerivAt x h1
    have h3 : fderiv ℝ H x = _ := h2.fderiv
    rw [h3, hs]
    ext w
    simp [div_eq_mul_inv, mul_assoc]
  have hlay : ∀ x, s x * ‖fderiv ℝ D.ρ x‖ ≤ s x * (c⁻¹ * ∑ i, partialDeriv i D.ρ x ^ 2) := by
    intro x
    by_cases hx : s x = 0
    · simp [hx]
    · have h1 : deriv Real.smoothTransition (-(D.ρ x / ε)) ≠ 0 := fun h => hx (by simp [hs, h])
      obtain ⟨h2, h3⟩ := sob_st_deriv h1
      have h4 : D.ρ x < 0 := by
        by_contra h
        have := div_nonneg (not_lt.1 h) hε.le
        linarith
      have h5 : -D.ρ x < ε := by
        have : -D.ρ x / ε < 1 := by rwa [neg_div]
        rwa [div_lt_one hε] at this
      have hxm : x ∈ closure D.carrier := subset_closure (by rw [D.carrier_eq]; exact h4)
      have h6 : m ≤ ‖fderiv ℝ D.ρ x‖ ^ 2 - D.ρ x := hmin hxm
      have h7 : c ≤ ‖fderiv ℝ D.ρ x‖ := by
        rw [hc]
        exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, by linarith⟩
      refine mul_le_mul_of_nonneg_left ?_ (hs0 x)
      calc ‖fderiv ℝ D.ρ x‖ = c⁻¹ * (c * ‖fderiv ℝ D.ρ x‖) := by field_simp
        _ ≤ c⁻¹ * (‖fderiv ℝ D.ρ x‖ * ‖fderiv ℝ D.ρ x‖) := by gcongr
        _ ≤ _ := by
          rw [← sq]
          exact mul_le_mul_of_nonneg_left (sob_norm_fderiv _ _) (by positivity)
  have hfi : IntegrableOn (fun x => f x + ‖fderiv ℝ f x‖) D.carrier := by
    refine IntegrableOn.mono_set (t := closure D.carrier) ?_ subset_closure
    exact (Continuous.continuousOn (by
      have := hf.continuous
      have := hf.continuous_fderiv one_ne_zero
      fun_prop)).integrableOn_compact hK
  have hmeas : MeasurableSet D.carrier := by
    rw [D.carrier_eq]; exact (isOpen_lt hρc continuous_const).measurableSet
  -- integration by parts
  have hparts : ∀ i, ∫ x, (f x * partialDeriv i D.ρ x) * fderiv ℝ H x (EuclideanSpace.single i 1) =
      -∫ x, partialDeriv i (fun y => f y * partialDeriv i D.ρ y) x * H x := by
    intro i
    have hg : ContDiff ℝ 1 (fun y => f y * partialDeriv i D.ρ y) := hf.mul (hpc i)
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
    · exact (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hHc.continuous).integrable_of_hasCompactSupport hHs.mul_left
    · refine (hg.continuous.mul ((hHc.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.mul_left ?_
      exact (hHs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E 2 →L[ℝ] ℝ =>
        L (EuclideanSpace.single i 1)) (by simp)
    · exact (hg.continuous.mul hHc.continuous).integrable_of_hasCompactSupport hHs.mul_left
    · exact fun x _ => (hg.differentiable one_ne_zero) x
    · exact fun x _ => (hHc.differentiable one_ne_zero) x
  have hcs : HasCompactSupport s := by
    refine HasCompactSupport.intro hK fun x hx => ?_
    by_contra h
    have h1 : deriv Real.smoothTransition (-(D.ρ x / ε)) ≠ 0 := fun h' => h (by simp [hs, h'])
    obtain ⟨h2, h3⟩ := sob_st_deriv h1
    refine hx (subset_closure ?_)
    rw [D.carrier_eq]
    by_contra h4
    have := div_nonneg (not_lt.1 h4) hε.le
    linarith
  have hsc : Continuous s := by
    have h1 : Continuous (deriv Real.smoothTransition) := hst.continuous_deriv le_rfl
    exact (h1.comp hin.continuous).div_const ε
  have hfc := hf.continuous
  have hfdc := hf.continuous_fderiv one_ne_zero
  have hpcc : ∀ i, Continuous (partialDeriv i D.ρ) := fun i => (hpc i).continuous
  -- the layer term
  have hterm : ∫ x, f x * (s x * ∑ i, partialDeriv i D.ρ x ^ 2) ≤
      2 * R * ∫ x in D.carrier, (f x + ‖fderiv ℝ f x‖) := by
    have h1 : ∀ i, Integrable (fun x =>
        (f x * partialDeriv i D.ρ x) * fderiv ℝ H x (EuclideanSpace.single i 1)) := by
      intro i
      have hg : ContDiff ℝ 1 (fun y => f y * partialDeriv i D.ρ y) := hf.mul (hpc i)
      refine (hg.continuous.mul ((hHc.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.mul_left ?_
      exact (hHs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E 2 →L[ℝ] ℝ =>
        L (EuclideanSpace.single i 1)) (by simp)
    have h2 : ∀ i, Integrable (fun x =>
        partialDeriv i (fun y => f y * partialDeriv i D.ρ y) x * H x) := by
      intro i
      have hg : ContDiff ℝ 1 (fun y => f y * partialDeriv i D.ρ y) := hf.mul (hpc i)
      exact (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hHc.continuous).integrable_of_hasCompactSupport hHs.mul_left
    have h3 : ∫ x, f x * (s x * ∑ i, partialDeriv i D.ρ x ^ 2) =
        ∫ x, ∑ i, partialDeriv i (fun y => f y * partialDeriv i D.ρ y) x * H x := by
      rw [integral_finsetSum _ fun i _ => h2 i]
      have : ∀ i, ∫ x, partialDeriv i (fun y => f y * partialDeriv i D.ρ y) x * H x =
          ∫ x, -((f x * partialDeriv i D.ρ x) * fderiv ℝ H x (EuclideanSpace.single i 1)) := by
        intro i; rw [integral_neg, hparts i, neg_neg]
      simp_rw [this]
      have h1' : ∀ i, Integrable (fun x =>
          -((f x * partialDeriv i D.ρ x) * fderiv ℝ H x (EuclideanSpace.single i 1))) :=
        fun i => (h1 i).neg
      rw [← integral_finsetSum _ fun i _ => h1' i]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hfd]
      simp only [Fin.sum_univ_two, partialDeriv, _root_.smul_apply, smul_eq_mul,
        neg_smul, _root_.neg_apply]
      ring
    rw [h3, ← integral_const_mul, ← integral_indicator hmeas]
    refine integral_mono (integrable_finsetSum _ fun i _ => h2 i)
      ((integrable_indicator_iff hmeas).2 (hfi.const_mul _)) fun x => ?_
    by_cases hx : x ∈ D.carrier
    · rw [indicator_of_mem hx]
      have hxc := subset_closure hx
      have hb : ∀ i, partialDeriv i (fun y => f y * partialDeriv i D.ρ y) x * H x ≤
          R * (f x + ‖fderiv ℝ f x‖) := by
        intro i
        have e : partialDeriv i (fun y => f y * partialDeriv i D.ρ y) x =
            f x * partialDeriv i (partialDeriv i D.ρ) x +
              partialDeriv i D.ρ x * partialDeriv i f x := by
          have := fderiv_fun_mul ((hf.differentiable one_ne_zero) x)
            (((hpc i).differentiable one_ne_zero) x)
          rw [partialDeriv, this]
          simp [partialDeriv]
        have a1 : |partialDeriv i (partialDeriv i D.ρ) x| ≤ R := by
          refine (hR₂ i x hxc).trans ((le_abs_self _).trans ?_)
          have := Finset.single_le_sum (f := fun i => |R₂ i|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ i)
          have := abs_nonneg R₁
          simp only [hR]; linarith
        have a2 : |partialDeriv i D.ρ x| ≤ R := by
          refine (sob_partial_le _ _ _).trans ((hR₁ x hxc).trans ((le_abs_self _).trans ?_))
          have : 0 ≤ ∑ i, |R₂ i| := by positivity
          simp only [hR]; linarith
        have a3 := sob_partial_le f x i
        have a4 : |partialDeriv i (fun y => f y * partialDeriv i D.ρ y) x| ≤
            R * (f x + ‖fderiv ℝ f x‖) := by
          rw [e]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hf0 x)]
          have b1 := mul_le_mul_of_nonneg_left a1 (hf0 x)
          have b2 := mul_le_mul a2 a3 (abs_nonneg _) hR0
          linarith
        have a5 : 0 ≤ R * (f x + ‖fderiv ℝ f x‖) := (abs_nonneg _).trans a4
        calc _ ≤ |partialDeriv i (fun y => f y * partialDeriv i D.ρ y) x| * H x :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (hH0 x)
          _ ≤ (R * (f x + ‖fderiv ℝ f x‖)) * 1 := mul_le_mul a4 (hH1 x) (hH0 x) a5
          _ = _ := mul_one _
      rw [Fin.sum_univ_two]
      have := hb 0
      have := hb 1
      linarith
    · rw [indicator_of_notMem hx]
      simp [hHz x hx]
  have hInt1 : Integrable (fun x => D.carrier.indicator (fun x => f x + ‖fderiv ℝ f x‖) x) :=
    (integrable_indicator_iff hmeas).2 hfi
  have hInt2 : Integrable (fun x => f x * (s x * ∑ i, partialDeriv i D.ρ x ^ 2)) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hcs.mul_right).mul_left
  have hprod : ContDiff ℝ 1 (fun y => f y * H y) := hf.mul hHc
  have hInt3 : Integrable (fun x => ‖fderiv ℝ (fun y => f y * H y) x‖) :=
    (Continuous.integrable_of_hasCompactSupport (hprod.continuous_fderiv one_ne_zero)
      ((hHs.mul_left).fderiv (𝕜 := ℝ))).norm
  have hpt : ∀ x, ‖fderiv ℝ (fun y => f y * H y) x‖ ≤
      D.carrier.indicator (fun x => f x + ‖fderiv ℝ f x‖) x +
        c⁻¹ * (f x * (s x * ∑ i, partialDeriv i D.ρ x ^ 2)) := by
    intro x
    rw [fderiv_fun_mul ((hf.differentiable one_ne_zero) x) ((hHc.differentiable one_ne_zero) x)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hfd x, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (hf0 x), abs_of_nonneg (hs0 x),
      abs_of_nonneg (hH0 x)]
    have h1 := mul_le_mul_of_nonneg_left (hlay x) (hf0 x)
    have h2 : H x * ‖fderiv ℝ f x‖ ≤ D.carrier.indicator (fun x => f x + ‖fderiv ℝ f x‖) x := by
      by_cases hx : x ∈ D.carrier
      · rw [indicator_of_mem hx]
        have := mul_le_mul_of_nonneg_right (hH1 x) (norm_nonneg (fderiv ℝ f x))
        have := hf0 x
        linarith
      · rw [indicator_of_notMem hx, hHz x hx, zero_mul]
    have h3 : f x * (s x * (c⁻¹ * ∑ i, partialDeriv i D.ρ x ^ 2)) =
      c⁻¹ * (f x * (s x * ∑ i, partialDeriv i D.ρ x ^ 2)) := by ring
    linarith
  calc _ ≤ ∫ x, (D.carrier.indicator (fun x => f x + ‖fderiv ℝ f x‖) x +
        c⁻¹ * (f x * (s x * ∑ i, partialDeriv i D.ρ x ^ 2))) :=
      integral_mono hInt3 (hInt1.add (hInt2.const_mul _)) hpt
    _ = (∫ x in D.carrier, (f x + ‖fderiv ℝ f x‖)) +
        c⁻¹ * ∫ x, f x * (s x * ∑ i, partialDeriv i D.ρ x ^ 2) := by
      rw [integral_add hInt1 (hInt2.const_mul _), integral_const_mul, integral_indicator hmeas]
    _ ≤ (∫ x in D.carrier, (f x + ‖fderiv ℝ f x‖)) +
        c⁻¹ * (2 * R * ∫ x in D.carrier, (f x + ‖fderiv ℝ f x‖)) := by gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring

end

section

variable [CompleteSpace V]

omit [CompleteSpace V] in
private theorem sob_cs {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h1 := NeumannToolkit.inner_toLp hf hg
  have h2 := NeumannToolkit.norm_toLp_sq hf
  have h3 := NeumannToolkit.norm_toLp_sq hg
  rw [← h1, ← h2, ← h3, ← mul_pow]
  exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)

private theorem sob_base (D : C2Domain 2) (hD3 : ContDiff ℝ 3 D.ρ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : E 2 → ℝ, ContDiff ℝ 1 f → (∀ x, 0 ≤ f x) →
      ∫ x in D.carrier, f x ^ 2 ≤ (C * ∫ x in D.carrier, (f x + ‖fderiv ℝ f x‖)) ^ 2 := by
  obtain ⟨Cg, hCg, hg⟩ := sob_gns
  obtain ⟨Cl, ε₀, hCl, hε₀, hl⟩ := sob_layer D hD3
  refine ⟨Cg * Cl, by positivity, fun f hf hf0 => ?_⟩
  have hK : IsCompact (closure D.carrier) := D.isBounded.isCompact_closure
  have hρc : Continuous D.ρ := hD3.continuous
  have hmeas : MeasurableSet D.carrier := by
    rw [D.carrier_eq]; exact (isOpen_lt hρc continuous_const).measurableSet
  set ε : ℕ → ℝ := fun n => ε₀ / (n + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεle : ∀ n, ε n ≤ ε₀ := fun n => div_le_self hε₀.le (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε₀
    simpa [hε, div_eq_mul_inv] using this
  set u : ℕ → E 2 → ℝ := fun n y => f y * Real.smoothTransition (-(D.ρ y / ε n)) with hu
  have hHz : ∀ n x, x ∉ D.carrier → Real.smoothTransition (-(D.ρ x / ε n)) = 0 := by
    intro n x hx
    rw [D.carrier_eq] at hx
    refine Real.smoothTransition.zero_of_nonpos ?_
    have := div_nonneg (not_lt.1 hx) (hεpos n).le
    linarith
  have huc : ∀ n, ContDiff ℝ 1 (u n) := fun n =>
    hf.mul ((Real.smoothTransition.contDiff (n := 1)).comp
      ((hD3.of_le (by norm_num)).div_const (ε n)).neg)
  have hus : ∀ n, HasCompactSupport (u n) := fun n => HasCompactSupport.intro hK fun x hx => by
    simp only [hu]
    rw [hHz n x fun h' => hx (subset_closure h'), mul_zero]
  have hb : ∀ n, ∫ x in D.carrier, u n x ^ 2 ≤
      (Cg * Cl * ∫ x in D.carrier, (f x + ‖fderiv ℝ f x‖)) ^ 2 := by
    intro n
    have h1 : Integrable (fun x => u n x ^ 2) := by
      refine ((huc n).continuous.pow 2).integrable_of_hasCompactSupport ?_
      exact (hus n).comp_left (g := fun r : ℝ => r ^ 2) (by simp)
    calc _ ≤ ∫ x, u n x ^ 2 :=
          setIntegral_le_integral h1 (Eventually.of_forall fun x => sq_nonneg _)
      _ ≤ _ := hg (u n) (huc n) (hus n)
      _ ≤ _ := by
        refine pow_le_pow_left₀ (mul_nonneg hCg (integral_nonneg fun x => norm_nonneg _)) ?_ 2
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hl f hf hf0 (ε n) (hεpos n) (hεle n)) hCg
  refine le_of_tendsto (x := atTop) ?_ (Eventually.of_forall hb)
  have hfi : IntegrableOn (fun x => f x ^ 2) D.carrier :=
    ((hf.continuous.pow 2).continuousOn.integrableOn_compact hK).mono_set subset_closure
  refine tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
    (fun n => ((huc n).continuous.pow 2).aestronglyMeasurable) hfi
    (fun n => Eventually.of_forall fun x => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hu]
    dsimp only
    rw [mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _))
  · filter_upwards [ae_restrict_mem hmeas] with x hx
    have hx' : D.ρ x < 0 := by rw [D.carrier_eq] at hx; exact hx
    refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ n in atTop, ε n < -D.ρ x := hε0.eventually (gt_mem_nhds (by linarith))
    filter_upwards [this] with n hn
    have : 1 ≤ -(D.ρ x / ε n) := by
      rw [← neg_div, one_le_div (hεpos n)]; exact hn.le
    simp only [hu]
    rw [Real.smoothTransition.one_of_one_le this, mul_one]

/-- The basic step: a bound of `∫ η ^ (2 m)` by `∫ η ^ (2 m - 2)`. -/
private theorem sob_step (D : C2Domain 2) (hD3 : ContDiff ℝ 3 D.ρ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ m : ℕ, 2 ≤ m → ∀ η : E 2 → ℝ, ContDiff ℝ 1 η →
      ∫ x in D.carrier, η x ^ (2 * m) ≤ C * (∫ x in D.carrier, η x ^ (2 * (m - 1))) *
        (2 * (m : ℝ) ^ 2 * ∫ x in D.carrier, (η x ^ 2 + ‖fderiv ℝ η x‖ ^ 2)) := by
  obtain ⟨C, hC, hb⟩ := sob_base D hD3
  refine ⟨C ^ 2, by positivity, fun m hm η hη => ?_⟩
  have hK : IsCompact (closure D.carrier) := D.isBounded.isCompact_closure
  have hint : ∀ f : E 2 → ℝ, Continuous f → IntegrableOn f D.carrier := fun f hf =>
    (hf.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hmR : (1 : ℝ) < ((m : ℝ≥0) : ℝ) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [NNReal.coe_natCast]; linarith
  have hmN : (1 : ℝ≥0) < (m : ℝ≥0) := by exact_mod_cast hmR
  set f : E 2 → ℝ := fun x => ‖η x‖ ^ ((m : ℝ≥0) : ℝ) with hf
  have hfc : ContDiff ℝ 1 f := hη.norm_rpow hmR
  have hf0 : ∀ x, 0 ≤ f x := fun x => by positivity
  have hfe : ∀ x, f x = |η x| ^ (m - 1) * |η x| := by
    intro x
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    simp [hf]
  have hfs : ∀ x, f x ^ 2 = η x ^ (2 * m) := by
    intro x
    simp only [hf, NNReal.coe_natCast, Real.rpow_natCast, Real.norm_eq_abs]
    rw [← pow_mul, mul_comm m 2, pow_mul, sq_abs, ← pow_mul]
  have hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ |η x| ^ (m - 1) * (m * ‖fderiv ℝ η x‖) := by
    intro x
    have h1 := nnNorm_fderiv_norm_rPow_le (hη.differentiable one_ne_zero) (x := x) hmN
    have h2 : ‖fderiv ℝ f x‖ ≤ (m : ℝ≥0) * ‖η x‖ ^ (((m : ℝ≥0) : ℝ) - 1) * ‖fderiv ℝ η x‖ := by
      exact_mod_cast h1
    refine h2.trans (le_of_eq ?_)
    have h3 : ‖η x‖ ^ (((m : ℝ≥0) : ℝ) - 1) = |η x| ^ (m - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega)]
      simp
    rw [h3]
    simp only [NNReal.coe_natCast]
    ring
  have hdc : Continuous (fderiv ℝ η) := hη.continuous_fderiv one_ne_zero
  have hηc := hη.continuous
  set a : E 2 → ℝ := fun x => |η x| ^ (m - 1) with ha
  set b : E 2 → ℝ := fun x => |η x| + m * ‖fderiv ℝ η x‖ with hb'
  have hac : Continuous a := by fun_prop
  have hbc : Continuous b := by fun_prop
  have h1 : ∫ x in D.carrier, (f x + ‖fderiv ℝ f x‖) ≤ ∫ x in D.carrier, a x * b x := by
    refine integral_mono (hint _ ?_) (hint _ (by fun_prop)) fun x => ?_
    · exact hfc.continuous.add (hfc.continuous_fderiv one_ne_zero).norm
    · have := hfd x
      have := hfe x
      simp only [ha, hb', mul_add]
      linarith
  have h2 : (∫ x in D.carrier, a x * b x) ^ 2 ≤
      (∫ x in D.carrier, a x ^ 2) * ∫ x in D.carrier, b x ^ 2 :=
    sob_cs ((memLp_two_iff_integrable_sq hac.aestronglyMeasurable).2 (hint _ (by fun_prop)))
      ((memLp_two_iff_integrable_sq hbc.aestronglyMeasurable).2 (hint _ (by fun_prop)))
  have h3 : ∫ x in D.carrier, a x ^ 2 = ∫ x in D.carrier, η x ^ (2 * (m - 1)) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ha]
    rw [← pow_mul, mul_comm (m - 1) 2, pow_mul, sq_abs, ← pow_mul]
  have h4 : ∫ x in D.carrier, b x ^ 2 ≤
      2 * (m : ℝ) ^ 2 * ∫ x in D.carrier, (η x ^ 2 + ‖fderiv ℝ η x‖ ^ 2) := by
    rw [← integral_const_mul]
    refine integral_mono (hint _ (by fun_prop)) (hint _ (by fun_prop)) fun x => ?_
    simp only [hb']
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have e1 : |η x| ≤ m * |η x| := le_mul_of_one_le_left (abs_nonneg _) hm1
    have e2 : (|η x| + m * ‖fderiv ℝ η x‖) ^ 2 ≤ (m * |η x| + m * ‖fderiv ℝ η x‖) ^ 2 := by
      gcongr
    have e3 := sq_nonneg (m * |η x| - m * ‖fderiv ℝ η x‖)
    have e4 : |η x| ^ 2 = η x ^ 2 := sq_abs _
    nlinarith
  have h0 : 0 ≤ ∫ x in D.carrier, a x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h5 : 0 ≤ ∫ x in D.carrier, (f x + ‖fderiv ℝ f x‖) :=
    integral_nonneg fun x => add_nonneg (hf0 x) (norm_nonneg _)
  calc ∫ x in D.carrier, η x ^ (2 * m) = ∫ x in D.carrier, f x ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun x => (hfs x).symm)
    _ ≤ (C * ∫ x in D.carrier, (f x + ‖fderiv ℝ f x‖)) ^ 2 := hb f hfc hf0
    _ = C ^ 2 * (∫ x in D.carrier, (f x + ‖fderiv ℝ f x‖)) ^ 2 := by ring
    _ ≤ C ^ 2 * (∫ x in D.carrier, a x * b x) ^ 2 := by gcongr
    _ ≤ C ^ 2 * ((∫ x in D.carrier, a x ^ 2) * ∫ x in D.carrier, b x ^ 2) := by gcongr
    _ ≤ C ^ 2 * ((∫ x in D.carrier, a x ^ 2) *
          (2 * (m : ℝ) ^ 2 * ∫ x in D.carrier, (η x ^ 2 + ‖fderiv ℝ η x‖ ^ 2))) := by gcongr
    _ = _ := by rw [h3]; ring

omit [CompleteSpace V] in
private theorem sob_norm_sq {μ : Measure (E 2)} {a : Lp ℝ 2 μ} {f : E 2 → ℝ} (hf : a =ᵐ[μ] f) :
    ‖a‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  simp [hx, sq]

omit [CompleteSpace V] in
/-- Bounds for test functions pass to all elements of the space. -/
private theorem sob_lim (h : H1 Ω V) (m : ℕ) (hm : 1 ≤ m) (B : V → ℝ) (hB : Continuous B)
    (hb : ∀ (v : V) (η : E 2 → ℝ), IsTestFunctionOn univ η → h.J v =ᵐ[volume.restrict Ω] η →
      (∀ i, h.G i v =ᵐ[volume.restrict Ω] partialDeriv i η) →
      Integrable (fun x => η x ^ (2 * m)) (volume.restrict Ω) ∧
        ∫ x in Ω, η x ^ (2 * m) ≤ B v) (u : V) :
    MemLp (h.J u) (2 * m : ℕ) (volume.restrict Ω) ∧ ∫ x in Ω, h.J u x ^ (2 * m) ≤ B u := by
  obtain ⟨v, hv, hvu⟩ := mem_closure_iff_seq_limit.1 (h.dense u)
  have h1 : Tendsto (fun n => h.J (v n)) atTop (𝓝 (h.J u)) := (h.J.continuous.tendsto u).comp hvu
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h1
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h2).exists_seq_tendsto_ae
  have ev : ∀ y : ℝ, 0 ≤ y ^ (2 * m) := fun y => by rw [pow_mul]; positivity
  have hsm : ∀ w : V, AEStronglyMeasurable (fun x => h.J w x ^ (2 * m)) (volume.restrict Ω) :=
    fun w => (Lp.aestronglyMeasurable (h.J w)).pow _
  have hn : ∀ n, ∫⁻ x in Ω, ENNReal.ofReal (h.J (v (ns n)) x ^ (2 * m)) ≤
      ENNReal.ofReal (B (v (ns n))) := by
    intro n
    obtain ⟨η, hη, e1, e2, -⟩ := hv (ns n)
    obtain ⟨g1, g2⟩ := hb _ η hη e1 e2
    have e3 : ∫⁻ x in Ω, ENNReal.ofReal (h.J (v (ns n)) x ^ (2 * m)) =
        ∫⁻ x in Ω, ENNReal.ofReal (η x ^ (2 * m)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [e1] with x hx
      rw [hx]
    rw [e3, ← ofReal_integral_eq_lintegral_ofReal g1 (Eventually.of_forall fun x => ev _)]
    exact ENNReal.ofReal_le_ofReal g2
  have hF : ∫⁻ x in Ω, ENNReal.ofReal (h.J u x ^ (2 * m)) ≤ ENNReal.ofReal (B u) := by
    calc _ = ∫⁻ x in Ω, liminf (fun n => ENNReal.ofReal (h.J (v (ns n)) x ^ (2 * m))) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with x hx
          exact ((ENNReal.continuous_ofReal.tendsto _).comp (hx.pow _)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x in Ω, ENNReal.ofReal (h.J (v (ns n)) x ^ (2 * m))) atTop :=
          lintegral_liminf_le' fun n => (hsm _).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (B (v (ns n)))) atTop :=
          liminf_le_liminf (Eventually.of_forall hn)
      _ = _ := by
          refine Tendsto.liminf_eq ?_
          exact (ENNReal.continuous_ofReal.tendsto _).comp
            ((hB.tendsto u).comp (hvu.comp hns.tendsto_atTop))
  have hI : Integrable (fun x => h.J u x ^ (2 * m)) (volume.restrict Ω) := by
    refine ⟨hsm u, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => ev _)).2 ?_⟩
    exact hF.trans_lt ENNReal.ofReal_lt_top
  have hB0 : 0 ≤ B u := by
    refine ge_of_tendsto ((hB.tendsto u).comp hvu) (Eventually.of_forall fun n => ?_)
    obtain ⟨η, hη, e1, e2, -⟩ := hv n
    exact (integral_nonneg fun x => ev _).trans (hb _ η hη e1 e2).2
  constructor
  · rw [← integrable_norm_rpow_iff (Lp.aestronglyMeasurable _) (by simp; omega)
      (ENNReal.natCast_ne_top _)]
    refine hI.congr (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs]
    rw [pow_mul, pow_mul, sq_abs]
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => ev _) (hsm u)]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hF

omit [CompleteSpace V] in
private theorem sob_J_le (h : H1 Ω V) (v : V) : ‖h.J v‖ ≤ ‖v‖ := by
  have h1 := h.inner_eq v v
  simp only [real_inner_self_eq_norm_sq] at h1
  have h2 : 0 ≤ ∑ i, ‖h.G i v‖ ^ 2 := by positivity
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (by linarith)

omit [CompleteSpace V] in
/-- The integrals of a test function and its derivative are bounded by the norm in `H¹(Ω)`. -/
private theorem sob_test_norm (h : H1 Ω V) {v : V} {η : E 2 → ℝ} (hη : IsTestFunctionOn univ η)
    (hJ : h.J v =ᵐ[volume.restrict Ω] η)
    (hG : ∀ i, h.G i v =ᵐ[volume.restrict Ω] partialDeriv i η) :
    ∫ x in Ω, (η x ^ 2 + ‖fderiv ℝ η x‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  have h1 := h.inner_eq v v
  simp only [real_inner_self_eq_norm_sq] at h1
  have i1 : Integrable (fun x => η x ^ 2) (volume.restrict Ω) :=
    (((Lp.memLp (h.J v)).ae_eq hJ).integrable_sq)
  have i2 : ∀ i, Integrable (fun x => partialDeriv i η x ^ 2) (volume.restrict Ω) := fun i =>
    (((Lp.memLp (h.G i v)).ae_eq (hG i)).integrable_sq)
  have i3 : Integrable (fun x => partialDeriv 0 η x ^ 2 + partialDeriv 1 η x ^ 2)
      (volume.restrict Ω) := (i2 0).add (i2 1)
  rw [h1, sob_norm_sq hJ, Fin.sum_univ_two, sob_norm_sq (hG 0), sob_norm_sq (hG 1),
    ← integral_add (i2 0) (i2 1), ← integral_add i1 i3]
  have hd : Continuous (fderiv ℝ η) := hη.1.continuous_fderiv (by simp)
  have hle : ∀ x, η x ^ 2 + ‖fderiv ℝ η x‖ ^ 2 ≤
      η x ^ 2 + (partialDeriv 0 η x ^ 2 + partialDeriv 1 η x ^ 2) := by
    intro x
    have := sob_norm_fderiv η x
    rw [Fin.sum_univ_two] at this
    linarith
  refine integral_mono (Integrable.mono' (i1.add ((i2 0).add (i2 1))) ?_
    (Eventually.of_forall fun x => ?_)) (i1.add ((i2 0).add (i2 1))) hle
  · have := hη.1.continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle x

omit [CompleteSpace V] in
private theorem sob_gn_smooth (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : V) (η : E 2 → ℝ), IsTestFunctionOn univ η →
      h.J v =ᵐ[volume.restrict Ω] η → (∀ i, h.G i v =ᵐ[volume.restrict Ω] partialDeriv i η) →
      Integrable (fun x => η x ^ (2 * m)) (volume.restrict Ω) ∧
        ∫ x in Ω, η x ^ (2 * m) ≤ C * ‖v‖ ^ (2 * m) := by
  obtain ⟨D, rfl, hD3⟩ := exists_C2Domain hΩ
  obtain ⟨C, hC, hs⟩ := sob_step D hD3
  have hK : IsCompact (closure D.carrier) := D.isBounded.isCompact_closure
  have hint : ∀ f : E 2 → ℝ, Continuous f → IntegrableOn f D.carrier := fun f hf =>
    (hf.continuousOn.integrableOn_compact hK).mono_set subset_closure
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨1, zero_le_one, fun v η hη hJ hG => ⟨hint _ (hη.1.continuous.pow _), ?_⟩⟩
    rw [one_mul, mul_one, ← sob_norm_sq hJ]
    exact pow_le_pow_left₀ (norm_nonneg _) (sob_J_le h v) 2
  | succ m hm ih =>
    obtain ⟨C', hC', ih⟩ := ih
    refine ⟨C * C' * (2 * ((m + 1 : ℕ) : ℝ) ^ 2), by positivity, fun v η hη hJ hG =>
      ⟨hint _ (hη.1.continuous.pow _), ?_⟩⟩
    have h1 := hs (m + 1) (by omega) η (hη.1.of_le (by simp))
    have h2 := (ih v η hη hJ hG).2
    have h3 := sob_test_norm h hη hJ hG
    have h4 : 0 ≤ ∫ x in D.carrier, η x ^ (2 * m) :=
      integral_nonneg fun x => by rw [pow_mul]; positivity
    have h5 : 0 ≤ ∫ x in D.carrier, (η x ^ 2 + ‖fderiv ℝ η x‖ ^ 2) :=
      integral_nonneg fun x => by positivity
    rw [Nat.add_sub_cancel] at h1
    calc _ ≤ _ := h1
      _ ≤ C * (C' * ‖v‖ ^ (2 * m)) * (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * ‖v‖ ^ 2) := by gcongr
      _ = _ := by ring

omit [CompleteSpace V] in
private theorem gn_pow (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : V, MemLp (h.J u) (2 * m : ℕ) (volume.restrict Ω) ∧
      ∫ x in Ω, h.J u x ^ (2 * m) ≤ C * ‖u‖ ^ (2 * m) := by
  obtain ⟨C, hC, hs⟩ := sob_gn_smooth hΩ h m hm
  exact ⟨C, hC, fun u => sob_lim h m hm (fun v => C * ‖v‖ ^ (2 * m)) (by fun_prop) hs u⟩

omit [CompleteSpace V] in
private theorem lady (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : V, ∫ x in Ω, h.J u x ^ 4 ≤ C * ‖h.J u‖ ^ 2 * ‖u‖ ^ 2 := by
  obtain ⟨D, rfl, hD3⟩ := exists_C2Domain hΩ
  obtain ⟨C, hC, hs⟩ := sob_step D hD3
  have hK : IsCompact (closure D.carrier) := D.isBounded.isCompact_closure
  refine ⟨C * 8, by positivity, fun u => ?_⟩
  refine (sob_lim h 2 one_le_two (fun v => C * 8 * ‖h.J v‖ ^ 2 * ‖v‖ ^ 2) (by fun_prop) ?_ u).2
  intro v η hη hJ hG
  refine ⟨((hη.1.continuous.pow _).continuousOn.integrableOn_compact hK).mono_set
    subset_closure, ?_⟩
  have h1 := hs 2 le_rfl η (hη.1.of_le (by simp))
  have h3 := sob_test_norm h hη hJ hG
  have h5 : 0 ≤ ∫ x in D.carrier, (η x ^ 2 + ‖fderiv ℝ η x‖ ^ 2) :=
    integral_nonneg fun x => by positivity
  have h6 := sob_norm_sq hJ
  calc _ ≤ _ := h1
    _ = C * 8 * ‖h.J v‖ ^ 2 * ∫ x in D.carrier, (η x ^ 2 + ‖fderiv ℝ η x‖ ^ 2) := by
      rw [h6]; push_cast; ring
    _ ≤ _ := by gcongr

omit [CompleteSpace V] in
private theorem sob_hup (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) :
    ∀ (a : ℕ), 1 ≤ a → ∀ u : V, MemLp (fun x => h.J u x ^ a) 2 (volume.restrict Ω) := by
  intro a ha u
  obtain ⟨C, -, hC⟩ := gn_pow hΩ h a ha
  have hm : AEStronglyMeasurable (fun x => h.J u x ^ a) (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable (h.J u)).pow _
  rw [memLp_two_iff_integrable_sq hm]
  have := (hC u).1.integrable_norm_pow (by omega)
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs]
  rw [pow_mul, sq_abs, ← pow_mul, ← pow_mul, mul_comm]

omit [CompleteSpace V] in
private theorem sob_hug (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∀ (a : ℕ), 1 ≤ a → ∀ u g : V,
    Integrable (fun x => h.J u x ^ a * h.J g x ^ 2) (volume.restrict Ω) := fun a ha u g =>
  (sob_hup hΩ h a ha u).integrable_mul (sob_hup hΩ h 2 one_le_two g)

omit [CompleteSpace V] in
private theorem sob_hug2 (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∀ (a : ℕ), 1 ≤ a → ∀ u g : V,
    MemLp (fun x => h.J u x ^ a * h.J g x) 2 (volume.restrict Ω) := by
  intro a ha u g
  have hm : AEStronglyMeasurable (fun x => h.J u x ^ a * h.J g x) (volume.restrict Ω) :=
    ((Lp.aestronglyMeasurable (h.J u)).pow _).mul (Lp.aestronglyMeasurable (h.J g))
  rw [memLp_two_iff_integrable_sq hm]
  refine (sob_hug hΩ h (2 * a) (by omega) u g).congr (Eventually.of_forall fun x => ?_)
  simp only [mul_pow]
  rw [← pow_mul, mul_comm 2 a]

omit [CompleteSpace V] in
/-- Iteration of the Cauchy–Schwarz inequality. -/
private theorem sob_hit (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) :
    ∀ (j : ℕ) (u g : V), (∫ x in Ω, h.J u x ^ 2 * h.J g x ^ 2) ^ 2 ^ j ≤
    ‖h.J g‖ ^ (2 * (2 ^ j - 1)) * ∫ x in Ω, h.J u x ^ (2 * 2 ^ j) * h.J g x ^ 2 := by
  intro j u g
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : 1 ≤ 2 * 2 ^ j := by have := Nat.one_le_two_pow (n := j); omega
    have h1 := sob_cs (sob_hug2 hΩ h (2 * 2 ^ j) hj' u g)
      (Lp.memLp (h.J g))
    have h2 : ∫ x in Ω, h.J u x ^ (2 * 2 ^ j) * h.J g x * h.J g x =
        ∫ x in Ω, h.J u x ^ (2 * 2 ^ j) * h.J g x ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    have h3 : ∫ x in Ω, (h.J u x ^ (2 * 2 ^ j) * h.J g x) ^ 2 =
        ∫ x in Ω, h.J u x ^ (2 * 2 ^ (j + 1)) * h.J g x ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x => by
        simp only [mul_pow]; rw [← pow_mul]; ring_nf)
    rw [h2, h3, ← sob_norm_sq (a := h.J g) (Eventually.of_forall fun x => rfl)] at h1
    have h0 : 0 ≤ ∫ x in Ω, h.J u x ^ 2 * h.J g x ^ 2 := integral_nonneg fun x => by positivity
    calc (∫ x in Ω, h.J u x ^ 2 * h.J g x ^ 2) ^ 2 ^ (j + 1) =
          ((∫ x in Ω, h.J u x ^ 2 * h.J g x ^ 2) ^ 2 ^ j) ^ 2 := by rw [← pow_mul, pow_succ]
      _ ≤ (‖h.J g‖ ^ (2 * (2 ^ j - 1)) *
            ∫ x in Ω, h.J u x ^ (2 * 2 ^ j) * h.J g x ^ 2) ^ 2 := by gcongr
      _ = ‖h.J g‖ ^ (2 * (2 * (2 ^ j - 1))) *
            (∫ x in Ω, h.J u x ^ (2 * 2 ^ j) * h.J g x ^ 2) ^ 2 := by
          rw [mul_pow, ← pow_mul]; ring_nf
      _ ≤ ‖h.J g‖ ^ (2 * (2 * (2 ^ j - 1))) *
            ((∫ x in Ω, h.J u x ^ (2 * 2 ^ (j + 1)) * h.J g x ^ 2) * ‖h.J g‖ ^ 2) := by gcongr
      _ = ‖h.J g‖ ^ (2 * (2 * (2 ^ j - 1)) + 2) *
            ∫ x in Ω, h.J u x ^ (2 * 2 ^ (j + 1)) * h.J g x ^ 2 := by rw [pow_add]; ring
      _ = _ := by
          congr 2
          have := Nat.one_le_two_pow (n := j)
          rw [pow_succ]; omega

/-- Comparison of powers with the exponents `1 - ε` and `ε`. -/
private theorem sob_pow_cmp {ε : ℝ} {j : ℕ} (hKN : 2 ≤ 2 ^ j)
    (hKε : 1 ≤ (2 : ℝ) ^ j * ε) {x y : ℝ} (hx0 : 0 ≤ x) (hle : x ≤ y) :
    x ^ (2 * (2 ^ j - 1)) * y ^ 2 ≤ (x ^ (1 - ε) * y ^ ε) ^ (2 * 2 ^ j) := by
  have hy0 := hx0.trans hle
  rcases hx0.eq_or_lt with hz | hpos
  · rw [← hz, zero_pow (by omega), zero_mul]
    positivity
  · have hgp : 0 < y := hpos.trans_le hle
    rw [mul_pow, ← Real.rpow_natCast (x ^ (1 - ε)), ← Real.rpow_natCast (y ^ ε),
      ← Real.rpow_mul hpos.le, ← Real.rpow_mul hgp.le, ← Real.rpow_natCast x,
      ← Real.rpow_natCast y]
    have b1 : ((2 * (2 ^ j - 1) : ℕ) : ℝ) = 2 * 2 ^ j - 2 := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    have b2 : ((2 * 2 ^ j : ℕ) : ℝ) = 2 * 2 ^ j := by push_cast; ring
    rw [b1, b2]
    have b3 : (2 * 2 ^ j - 2 : ℝ) = (1 - ε) * (2 * 2 ^ j) + (2 * (2 ^ j * ε) - 2) := by ring
    have b4 : (ε * (2 * 2 ^ j) : ℝ) = (2 * (2 ^ j * ε) - 2) + ((2 : ℕ) : ℝ) := by push_cast; ring
    rw [b3, b4, Real.rpow_add hpos, Real.rpow_add hgp, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hpos.le _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hgp.le _)
    exact Real.rpow_le_rpow hpos.le hle (by linarith)

omit [CompleteSpace V] in
private theorem mul_l2 (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u g : V,
      MemLp (fun x => h.J u x * h.J g x) 2 (volume.restrict Ω) ∧
      ∫ x in Ω, (h.J u x * h.J g x) ^ 2 ≤
        (C * ‖u‖ * (‖h.J g‖ ^ (1 - ε) * ‖g‖ ^ ε)) ^ 2 := by
  -- the choice of the exponent
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / ε) (one_lt_two (α := ℝ))
  have hj1 : 1 ≤ j := by
    by_contra hj0
    have : j = 0 := by omega
    subst this
    rw [pow_zero, div_lt_one hε] at hj
    linarith
  have hKN : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
  have hKε : 1 ≤ (2 : ℝ) ^ j * ε := by
    rw [div_lt_iff₀ hε] at hj; exact hj.le
  obtain ⟨C₁, hC₁, h1⟩ := gn_pow hΩ h (2 * 2 ^ j) (by omega)
  obtain ⟨C₂, hC₂, h2⟩ := gn_pow hΩ h 2 one_le_two
  set C := max 1 (√(C₁ * C₂)) with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨C, by positivity, fun u g => ?_⟩
  have hsq : ∀ x, (h.J u x * h.J g x) ^ 2 = h.J u x ^ 2 * h.J g x ^ 2 := fun x => mul_pow _ _ _
  refine ⟨by simpa using sob_hug2 hΩ h 1 le_rfl u g, ?_⟩
  simp_rw [hsq]
  have h0 : 0 ≤ ∫ x in Ω, h.J u x ^ 2 * h.J g x ^ 2 := integral_nonneg fun x => by positivity
  have hK0 : 2 ^ j ≠ 0 := by omega
  refine (pow_le_pow_iff_left₀ h0 (sq_nonneg _) hK0).1 ?_
  -- the last factor
  have h3 : ∫ x in Ω, h.J u x ^ (2 * 2 ^ j) * h.J g x ^ 2 ≤
      √(C₁ * C₂) * (‖u‖ ^ (2 * 2 ^ j) * ‖g‖ ^ 2) := by
    have a1 := sob_cs (sob_hup hΩ h (2 * 2 ^ j) (by omega) u) (sob_hup hΩ h 2 one_le_two g)
    have a2 : ∫ x in Ω, (h.J u x ^ (2 * 2 ^ j)) ^ 2 ≤ C₁ * ‖u‖ ^ (2 * (2 * 2 ^ j)) := by
      refine le_trans (le_of_eq ?_) (h1 u).2
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [← pow_mul]; ring_nf
    have a3 : ∫ x in Ω, (h.J g x ^ 2) ^ 2 ≤ C₂ * ‖g‖ ^ (2 * 2) := by
      refine le_trans (le_of_eq ?_) (h2 g).2
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [← pow_mul]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ _ := a1
      _ ≤ (C₁ * ‖u‖ ^ (2 * (2 * 2 ^ j))) * (C₂ * ‖g‖ ^ (2 * 2)) :=
          mul_le_mul a2 a3 (integral_nonneg fun x => sq_nonneg _) (by positivity)
      _ = _ := by
          rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, ← pow_mul]
          ring_nf
  have hle := sob_J_le h g
  have h4 := sob_pow_cmp hKN hKε (norm_nonneg (h.J g)) hle
  have h5 : √(C₁ * C₂) ≤ C ^ (2 * 2 ^ j) :=
    (le_max_right _ _).trans (le_self_pow₀ hC1 (by omega))
  have h6 := sob_hit hΩ h j u g
  generalize (∫ x in Ω, h.J u x ^ 2 * h.J g x ^ 2) ^ 2 ^ j = X at h6 ⊢
  generalize ∫ x in Ω, h.J u x ^ (2 * 2 ^ j) * h.J g x ^ 2 = Z at h3 h6
  have h7 : 0 ≤ ‖h.J g‖ ^ (2 * (2 ^ j - 1)) := pow_nonneg (norm_nonneg _) _
  have h8 : 0 ≤ ‖u‖ ^ (2 * 2 ^ j) := pow_nonneg (norm_nonneg _) _
  have e : (C * ‖u‖ * (‖h.J g‖ ^ (1 - ε) * ‖g‖ ^ ε)) ^ 2 =
      C ^ 2 * ‖u‖ ^ 2 * (‖h.J g‖ ^ (1 - ε) * ‖g‖ ^ ε) ^ 2 := by ring
  rw [e, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  generalize (‖h.J g‖ ^ (1 - ε) * ‖g‖ ^ ε) ^ (2 * 2 ^ j) = W at h4 ⊢
  generalize ‖h.J g‖ ^ (2 * (2 ^ j - 1)) = P at h4 h6 h7
  generalize ‖u‖ ^ (2 * 2 ^ j) = U at h3 h8 ⊢
  generalize C ^ (2 * 2 ^ j) = Q at h5 ⊢
  have h9 : 0 ≤ √(C₁ * C₂) := Real.sqrt_nonneg _
  have h10 : 0 ≤ P * ‖g‖ ^ 2 := mul_nonneg h7 (sq_nonneg _)
  calc X ≤ P * Z := h6
    _ ≤ P * (√(C₁ * C₂) * (U * ‖g‖ ^ 2)) := mul_le_mul_of_nonneg_left h3 h7
    _ = √(C₁ * C₂) * U * (P * ‖g‖ ^ 2) := by ring
    _ ≤ Q * U * W := mul_le_mul (mul_le_mul_of_nonneg_right h5 h8) h4 h10
        (mul_nonneg (h9.trans h5) h8)

end

/-! ### The supremum bound -/

section

open scoped Topology ContDiff ENNReal RealInnerProductSpace
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

private noncomputable def sup_P (a : E 2) (δ τ : ℝ) (k : E 2 → ℝ≥0∞) (x : E 2) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 τ, ∫⁻ w in Metric.ball a δ, k (x + s • w)

variable {a : E 2} {δ τ : ℝ}

local notation "mΩ" => volume.restrict Ω
local notation "𝔹" => Metric.ball a δ
local notation "ℙ" => sup_P a δ τ
local notation "ofR" => ENNReal.ofReal

private theorem sup_scale {B U : Set (E 2)} (hB : MeasurableSet B) (hU : MeasurableSet U)
    {k : E 2 → ℝ≥0∞} (hk : Measurable k) {s : ℝ} (hs : 0 < s) {x : E 2}
    (hx : ∀ w ∈ B, x + s • w ∈ U) :
    ∫⁻ w in B, k (x + s • w) ≤ ofR (s ^ 2)⁻¹ * ∫⁻ y in U, k y := by
  have hkU : Measurable (U.indicator k) := hk.indicator hU
  calc ∫⁻ w in B, k (x + s • w) = ∫⁻ w in B, (U.indicator k) (x + s • w) := by
        refine setLIntegral_congr_fun hB fun w hw => ?_
        simp only [indicator_of_mem (hx w hw)]
    _ ≤ ∫⁻ w, (U.indicator k) (x + s • w) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, (U.indicator k) (x + y) ∂(Measure.map (fun w : E 2 => s • w) volume) := by
        exact (lintegral_map (hkU.comp (measurable_const_add x)) (measurable_const_smul s)).symm
    _ = ofR (s ^ 2)⁻¹ * ∫⁻ y in U, k y := by
        rw [Measure.map_addHaar_smul volume hs.ne', lintegral_smul_measure,
          lintegral_add_left_eq_self (μ := volume) (U.indicator k) x, lintegral_indicator hU]
        have : Module.finrank ℝ (E 2) = 2 := by simp
        rw [this, abs_of_pos (by positivity), smul_eq_mul]

private theorem sup_P_meas {k : E 2 → ℝ≥0∞} (hk : Measurable k) :
    Measurable (ℙ k) := by
  unfold sup_P
  refine Measurable.lintegral_prod_right' (f := fun q : E 2 × ℝ =>
    ∫⁻ w in 𝔹, k (q.1 + q.2 • w)) ?_
  refine Measurable.lintegral_prod_right' (f := fun q : (E 2 × ℝ) × E 2 =>
    k (q.1.1 + q.1.2 • q.2)) ?_
  exact hk.comp (by fun_prop)

private theorem sup_P_add {k k' : E 2 → ℝ≥0∞} (hk : Measurable k) (x : E 2) :
    ℙ (fun y => k y + k' y) x = ℙ k x + ℙ k' x := by
  unfold sup_P
  rw [← lintegral_add_left]
  · refine lintegral_congr fun s => ?_
    rw [lintegral_add_left]
    exact hk.comp (by fun_prop)
  · refine Measurable.lintegral_prod_right' (f := fun q : ℝ × E 2 => k (x + q.1 • q.2)) ?_
    exact hk.comp (by fun_prop)

private theorem sup_P_mono {k k' : E 2 → ℝ≥0∞} (h : ∀ y, k y ≤ k' y) (x : E 2) :
    ℙ k x ≤ ℙ k' x :=
  lintegral_mono fun _ => lintegral_mono fun _ => h _

private theorem sup_P_int {S U : Set (E 2)} (hS : MeasurableSet S)
    (hU : MeasurableSet U)
    (hc : ∀ x ∈ S, ∀ w ∈ 𝔹, ∀ t ∈ Ioc (0 : ℝ) τ, x + t • w ∈ U)
    {k : E 2 → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ x in S, ℙ k x ≤
      volume (𝔹) * ofR τ * ∫⁻ y in U, k y := by
  unfold sup_P
  have hm : Measurable fun q : E 2 × ℝ => ∫⁻ w in 𝔹, k (q.1 + q.2 • w) :=
    Measurable.lintegral_prod_right' (f := fun q : (E 2 × ℝ) × E 2 =>
      k (q.1.1 + q.1.2 • q.2)) (hk.comp (by fun_prop))
  rw [lintegral_lintegral_swap (f := fun x s => ∫⁻ w in 𝔹, k (x + s • w))
    hm.aemeasurable]
  have h1 : ∀ s ∈ Ioc (0 : ℝ) τ, ∫⁻ x in S, ∫⁻ w in 𝔹, k (x + s • w) ≤
      volume (𝔹) * ∫⁻ y in U, k y := by
    intro s hs
    rw [lintegral_lintegral_swap (f := fun x w => k (x + s • w))
      (hk.comp (by fun_prop : Measurable fun q : E 2 × E 2 => q.1 + s • q.2)).aemeasurable]
    calc ∫⁻ w in 𝔹, ∫⁻ x in S, k (x + s • w)
        ≤ ∫⁻ _w in 𝔹, ∫⁻ y in U, k y := by
          refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
          calc ∫⁻ x in S, k (x + s • w) = ∫⁻ x in S, (U.indicator k) (x + s • w) := by
                refine setLIntegral_congr_fun hS fun x hx => ?_
                simp only [indicator_of_mem (hc x hx w hw s hs)]
            _ ≤ ∫⁻ x, (U.indicator k) (x + s • w) := setLIntegral_le_lintegral _ _
            _ = ∫⁻ y in U, k y := by
                rw [lintegral_add_right_eq_self (μ := volume) (U.indicator k) (s • w),
                  lintegral_indicator hU]
      _ = _ := by rw [setLIntegral_const, mul_comm]
  calc ∫⁻ s in Ioc 0 τ, ∫⁻ x in S, ∫⁻ w in 𝔹, k (x + s • w)
      ≤ ∫⁻ _s in Ioc 0 τ, volume (𝔹) * ∫⁻ y in U, k y :=
        setLIntegral_mono' measurableSet_Ioc h1
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        ring

private theorem sup_P_hold {U : Set (E 2)} (hU : MeasurableSet U) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : E 2 → ℝ≥0∞), Measurable k → ∀ x : E 2,
      (∀ w ∈ 𝔹, ∀ t ∈ Ioc (0 : ℝ) τ, x + t • w ∈ U) →
      ℙ k x ≤ C * (∫⁻ y in U, k y ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  have hB : volume (𝔹) ≠ ⊤ := measure_ball_lt_top.ne
  have hI : ∫⁻ s in Ioc (0 : ℝ) τ, (ofR (s ^ 2)⁻¹) ^ (1 / 4 : ℝ) ≠ ⊤ := by
    rcases le_or_gt τ 0 with hτ | hτ
    · simp [Ioc_eq_empty (not_lt.2 hτ)]
    have h1 : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (Ioc 0 τ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine ne_top_of_le_ne_top h1.2.ne (setLIntegral_mono' measurableSet_Ioc fun s hs => ?_)
    have hs0 : (0 : ℝ) < s := hs.1
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.eNorm_of_nonneg (by positivity)]
    refine le_of_eq (congrArg _ ?_)
    change ((s ^ 2)⁻¹) ^ (1 / 4 : ℝ) = s ^ (-(1 / 2) : ℝ)
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le,
      ← Real.rpow_neg hs0.le]
    norm_num
  refine ⟨volume (𝔹) ^ (3 / 4 : ℝ) *
    ∫⁻ s in Ioc (0 : ℝ) τ, (ofR (s ^ 2)⁻¹) ^ (1 / 4 : ℝ),
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB) hI, fun k hk x hx => ?_⟩
  have h1 : ∀ s ∈ Ioc (0 : ℝ) τ, ∫⁻ w in 𝔹, k (x + s • w) ≤
      volume (𝔹) ^ (3 / 4 : ℝ) * (∫⁻ y in U, k y ^ (4 : ℝ)) ^ (1 / 4 : ℝ) *
        (ofR (s ^ 2)⁻¹) ^ (1 / 4 : ℝ) := by
    intro s hs
    have hkm : Measurable fun w : E 2 => k (x + s • w) := hk.comp (by fun_prop)
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (𝔹))
      (p := 4) (q := 4 / 3) (by constructor <;> norm_num) hkm.aemeasurable
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, one_mul] at hh
    have h2 := sup_scale (B := 𝔹) measurableSet_ball hU (hk.pow_const (4 : ℝ)) hs.1
      (x := x) (fun w hw => hx w hw s hs)
    calc _ ≤ _ := hh
      _ ≤ (ofR (s ^ 2)⁻¹ * ∫⁻ y in U, k y ^ (4 : ℝ)) ^ (1 / 4 : ℝ) *
          volume (𝔹) ^ (1 / (4 / 3) : ℝ) := by gcongr
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          norm_num
          ring
  calc ℙ k x ≤ ∫⁻ s in Ioc 0 τ, volume (𝔹) ^ (3 / 4 : ℝ) *
        (∫⁻ y in U, k y ^ (4 : ℝ)) ^ (1 / 4 : ℝ) * (ofR (s ^ 2)⁻¹) ^ (1 / 4 : ℝ) :=
        setLIntegral_mono' measurableSet_Ioc h1
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop)]
        ring

private theorem sup_smooth (hτ : 0 < τ) {η : E 2 → ℝ}
    (hη : IsTestFunctionOn univ η) (x : E 2) :
    volume (𝔹) * ‖η x‖ₑ ≤ (∫⁻ w in 𝔹, ‖η (x + τ • w)‖ₑ) +
      ofR (‖a‖ + δ) *
        ℙ (fun y => ∑ i, ‖partialDeriv i η y‖ₑ) x := by
  have hd : ContDiff ℝ 1 η := hη.1.of_le (by simp)
  have hpc : ∀ i, Continuous (partialDeriv i η) := fun i =>
    (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hkm : Measurable fun y => ∑ i, ‖partialDeriv i η y‖ₑ :=
    Finset.measurable_sum _ fun i _ => (hpc i).measurable.eNorm
  have hder : ∀ y w : E 2, w ∈ 𝔹 → ‖fderiv ℝ η y w‖ₑ ≤
      ofR (‖a‖ + δ) * ∑ i, ‖partialDeriv i η y‖ₑ := by
    intro y w hw
    have hwR : ‖w‖ ≤ ‖a‖ + δ := by
      have h1 : ‖w - a‖ < δ := by simpa [dist_eq_norm] using hw
      have h2 := norm_add_le a (w - a)
      rw [add_sub_cancel] at h2
      linarith
    have hws : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      fin_cases j <;> simp [Fin.sum_univ_two]
    have he : fderiv ℝ η y w = ∑ i, w i * partialDeriv i η y := by
      conv_lhs => rw [hws]
      simp only [map_sum, map_smul, smul_eq_mul, partialDeriv]
    rw [he, Finset.mul_sum]
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [eNorm_mul]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((PiLp.norm_apply_le w i).trans hwR)
  have hw1 : ∀ w ∈ 𝔹, ‖η x‖ₑ ≤ ‖η (x + τ • w)‖ₑ + ∫⁻ s in Ioc 0 τ,
      ofR (‖a‖ + δ) * ∑ i, ‖partialDeriv i η (x + s • w)‖ₑ := by
    intro w hw
    have hdiff : ∀ s ∈ uIcc 0 τ, HasDerivAt (fun s : ℝ => η (x + s • w))
        (fderiv ℝ η (x + s • w) w) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => x + s • w) w s := by
        simpa using ((hasDerivAt_id s).smul_const w).const_add x
      exact ((hd.differentiable (by simp)) (x + s • w)).hasFDerivAt.comp_hasDerivAt s h1
    have hcont : Continuous fun s : ℝ => fderiv ℝ η (x + s • w) w :=
      ((hd.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff
      (hcont.intervalIntegrable 0 τ)
    rw [zero_smul, add_zero, intervalIntegral.integral_of_le hτ.le] at hF
    have h2 : η x = η (x + τ • w) - ∫ s in Ioc 0 τ, fderiv ℝ η (x + s • w) w := by
      rw [hF]; ring
    calc ‖η x‖ₑ ≤ ‖η (x + τ • w)‖ₑ + ‖∫ s in Ioc 0 τ, fderiv ℝ η (x + s • w) w‖ₑ := by
          conv_lhs => rw [h2]
          exact eNorm_sub_le
      _ ≤ _ := by
          gcongr
          refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => ?_)
          exact hder _ w hw
  have hηm : Measurable fun w : E 2 => ‖η (x + τ • w)‖ₑ :=
    (hd.continuous.comp (by fun_prop)).measurable.eNorm
  calc volume (𝔹) * ‖η x‖ₑ = ∫⁻ _w in 𝔹, ‖η x‖ₑ := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ w in 𝔹, (‖η (x + τ • w)‖ₑ + ∫⁻ s in Ioc 0 τ,
        ofR (‖a‖ + δ) * ∑ i, ‖partialDeriv i η (x + s • w)‖ₑ) :=
        setLIntegral_mono' measurableSet_ball hw1
    _ = _ := by
        rw [lintegral_add_left hηm]
        congr 1
        rw [lintegral_lintegral_swap (f := fun (w : E 2) (s : ℝ) =>
          ofR (‖a‖ + δ) * ∑ i, ‖partialDeriv i η (x + s • w)‖ₑ)
          (((hkm.comp (by fun_prop : Measurable fun q : E 2 × ℝ => x + q.2 • q.1))).const_mul
            _).aemeasurable]
        unfold sup_P
        rw [← lintegral_const_mul]
        · refine lintegral_congr fun s => ?_
          exact lintegral_const_mul _ (hkm.comp (by fun_prop : Measurable fun w : E 2 =>
            x + s • w))
        · exact Measurable.lintegral_prod_right' (f := fun q : ℝ × E 2 =>
            ∑ i, ‖partialDeriv i η (x + q.1 • q.2)‖ₑ) (hkm.comp (by fun_prop))

private theorem sup_l1 [IsFiniteMeasure mΩ] : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ F : L2 Ω, ∫⁻ x in Ω, ‖F x‖ₑ ≤ C * ‖F‖ₑ := by
  refine ⟨mΩ univ ^ (1 / 2 : ℝ),
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _), fun F => ?_⟩
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := mΩ) (p := 1) (q := 2)
    (by norm_num) (Lp.aestronglyMeasurable F)
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable F)] at h1
  refine h1.trans (le_of_eq ?_)
  rw [mul_comm, Lp.eNorm_def]
  norm_num

private theorem sup_approx (h : H1 Ω V) [IsFiniteMeasure mΩ] (u : V) :
    ∃ η : ℕ → E 2 → ℝ, (∀ n, IsTestFunctionOn univ (η n)) ∧
      Tendsto (fun n => ∫⁻ y in Ω, ‖η n y - h.J u y‖ₑ) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => ∫⁻ y in Ω, ‖partialDeriv i (η n) y - h.G i u y‖ₑ) atTop (𝓝 0) := by
  obtain ⟨C₂, hC₂, hL⟩ := sup_l1 (Ω := Ω)
  obtain ⟨vn, hvn, hvlim⟩ := mem_closure_iff_seq_limit.1 (h.dense u)
  choose η hη hJ hG _ using hvn
  have hlim : Tendsto (fun n => ‖vn n - u‖ₑ) atTop (𝓝 0) := by
    have h1 := (hvlim.sub_const u).eNorm
    simpa using h1
  have hgen : ∀ (A : V →L[ℝ] L2 Ω) (f : ℕ → E 2 → ℝ),
      (∀ n, A (vn n) =ᵐ[mΩ] f n) →
      Tendsto (fun n => ∫⁻ y in Ω, ‖f n y - A u y‖ₑ) atTop (𝓝 0) := by
    intro A f hf
    have hle : ∀ n, ∫⁻ y in Ω, ‖f n y - A u y‖ₑ ≤ C₂ * ‖A‖ₑ * ‖vn n - u‖ₑ := by
      intro n
      calc ∫⁻ y in Ω, ‖f n y - A u y‖ₑ = ∫⁻ y in Ω, ‖A (vn n - u) y‖ₑ := by
            refine lintegral_congr_ae ?_
            rw [map_sub]
            filter_upwards [Lp.coeFn_sub (A (vn n)) (A u), hf n] with y h1 h2
            rw [h1, Pi.sub_apply, h2]
        _ ≤ C₂ * ‖A (vn n - u)‖ₑ := hL _
        _ ≤ C₂ * (‖A‖ₑ * ‖vn n - u‖ₑ) := by gcongr; exact A.le_opENorm _
        _ = _ := by rw [mul_assoc]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) hle
    have h1 := ENNReal.Tendsto.const_mul (a := C₂ * ‖A‖ₑ) hlim
      (Or.inr (ENNReal.mul_ne_top hC₂ eNorm_ne_top))
    simpa using h1
  exact ⟨η, hη, hgen h.J η hJ, fun i => hgen (h.G i) _ fun n => hG n i⟩

private theorem sup_err {S : Set (E 2)} (hS : MeasurableSet S) (hO : MeasurableSet Ω)
    (hvS : volume S ≠ ⊤) (hSΩ : S ⊆ Ω)
    (hc : ∀ x ∈ S, ∀ w ∈ 𝔹, ∀ t ∈ Ioc (0 : ℝ) τ, x + t • w ∈ Ω)
    {q c R : ℝ≥0∞} (hqt : q ≠ ⊤) (hct : c ≠ ⊤) (hRt : R ≠ ⊤) {k₀ k₁ : ℕ → E 2 → ℝ≥0∞}
    (h0m : ∀ n, Measurable (k₀ n)) (h1m : ∀ n, Measurable (k₁ n))
    (h0 : Tendsto (fun n => ∫⁻ y in Ω, k₀ n y) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫⁻ y in Ω, k₁ n y) atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume.restrict S), liminf (fun n => q * k₀ n x + (c * (∫⁻ y in Ω, k₀ n y) +
      R * ℙ (k₁ n) x)) atTop = 0 := by
  have hm : ∀ n, Measurable fun x => q * k₀ n x + (c * (∫⁻ y in Ω, k₀ n y) + R * ℙ (k₁ n) x) :=
    fun n => ((h0m n).const_mul q).add (measurable_const.add ((sup_P_meas (h1m n)).const_mul R))
  have hl : Tendsto (fun n => ∫⁻ x in S, (q * k₀ n x + (c * (∫⁻ y in Ω, k₀ n y) +
      R * ℙ (k₁ n) x))) atTop (𝓝 0) := by
    have hle : ∀ n, ∫⁻ x in S, (q * k₀ n x + (c * (∫⁻ y in Ω, k₀ n y) + R * ℙ (k₁ n) x)) ≤
        q * (∫⁻ y in Ω, k₀ n y) + (c * volume S * (∫⁻ y in Ω, k₀ n y) +
          R * (volume 𝔹 * ofR τ) * (∫⁻ y in Ω, k₁ n y)) := by
      intro n
      rw [lintegral_add_left ((h0m n).const_mul q), lintegral_const_mul _ (h0m n),
        lintegral_add_left measurable_const, setLIntegral_const,
        lintegral_const_mul _ (sup_P_meas (h1m n))]
      have e1 := lintegral_mono_set (μ := volume) (f := k₀ n) hSΩ
      have e2 := sup_P_int hS hO hc (h1m n)
      calc _ ≤ q * (∫⁻ y in Ω, k₀ n y) + (c * (∫⁻ y in Ω, k₀ n y) * volume S +
            R * (volume 𝔹 * ofR τ * (∫⁻ y in Ω, k₁ n y))) := by gcongr
        _ = _ := by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) hle
    simpa using (ENNReal.Tendsto.const_mul (a := q) h0 (Or.inr hqt)).add
      ((ENNReal.Tendsto.const_mul (a := c * volume S) h0
        (Or.inr (ENNReal.mul_ne_top hct hvS))).add
      (ENNReal.Tendsto.const_mul (a := R * (volume 𝔹 * ofR τ)) h1 (Or.inr
        (ENNReal.mul_ne_top hRt
          (ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top)))))
  have e1 := (lintegral_liminf_le (μ := volume.restrict S) hm).trans (le_of_eq hl.liminf_eq)
  exact (lintegral_eq_zero_iff (Measurable.liminf hm)).1 (le_antisymm e1 zero_le)

private theorem sup_tri (a b : ℝ) : ‖a‖ₑ ≤ ‖b‖ₑ + ‖a - b‖ₑ := by
  simpa using eNorm_add_le b (a - b)

private theorem sup_local (h : H1 Ω V) (hO : MeasurableSet Ω) [IsFiniteMeasure mΩ]
    {S : Set (E 2)} (hS : MeasurableSet S) (hSΩ : S ⊆ Ω) (hδ : 0 < δ) (hτ : 0 < τ)
    (hc : ∀ x ∈ S, ∀ w ∈ 𝔹, ∀ t ∈ Ioc (0 : ℝ) τ, x + t • w ∈ Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : V, ∀ᵐ x ∂(volume.restrict S), ‖h.J u x‖ₑ ≤
      C * ((∫⁻ y in Ω, ‖h.J u y‖ₑ) +
        ∑ i, (∫⁻ y in Ω, ‖h.G i u y‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C₁, hC₁, hP⟩ := sup_P_hold (a := a) (δ := δ) (τ := τ) hO
  obtain ⟨q, hq⟩ : ∃ q, q = volume 𝔹 := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := hq ▸ (Metric.measure_ball_pos volume a hδ).ne'
  have hqt : q ≠ ⊤ := hq ▸ measure_ball_lt_top.ne
  obtain ⟨c, hcc⟩ : ∃ c, c = ofR (τ ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ofR (‖a‖ + δ) := ⟨_, rfl⟩
  have hct : c ≠ ⊤ := hcc ▸ ENNReal.ofReal_ne_top
  have hRt : R ≠ ⊤ := hR ▸ ENNReal.ofReal_ne_top
  have hvS : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by simpa using measure_ne_top mΩ univ) (measure_mono hSΩ)
  refine ⟨q⁻¹ * (c + R * C₁), ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hq0)
    (ENNReal.add_ne_top.2 ⟨hct, ENNReal.mul_ne_top hRt hC₁⟩), fun u => ?_⟩
  obtain ⟨η, hη, h0, h1⟩ := sup_approx h u
  have hmJ : Measurable (h.J u : E 2 → ℝ) := (Lp.stronglyMeasurable (h.J u)).measurable
  have hmG : ∀ i, Measurable (h.G i u : E 2 → ℝ) := fun i =>
    (Lp.stronglyMeasurable (h.G i u)).measurable
  have hmη : ∀ n, Measurable (η n) := fun n => (hη n).1.continuous.measurable
  have hmp : ∀ n i, Measurable (partialDeriv i (η n)) := fun n i =>
    (((hη n).1.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
  have hκ₀m : ∀ n, Measurable fun y => ‖η n y - h.J u y‖ₑ := fun n => ((hmη n).sub hmJ).eNorm
  have hκ : ∀ n i, Measurable fun y => ‖partialDeriv i (η n) y - h.G i u y‖ₑ := fun n i =>
    ((hmp n i).sub (hmG i)).eNorm
  have hκ₁m : ∀ n, Measurable fun y => ∑ i, ‖partialDeriv i (η n) y - h.G i u y‖ₑ := fun n =>
    Finset.measurable_sum _ fun i _ => hκ n i
  have hKm : Measurable fun y => ∑ i, ‖h.G i u y‖ₑ :=
    Finset.measurable_sum _ fun i _ => (hmG i).eNorm
  have h1' : Tendsto (fun n => ∫⁻ y in Ω, ∑ i, ‖partialDeriv i (η n) y - h.G i u y‖ₑ) atTop
      (𝓝 0) := by
    simp only [Fin.sum_univ_two]
    simpa [lintegral_add_left (hκ _ 0)] using (h1 0).add (h1 1)
  filter_upwards [sup_err hS hO hvS hSΩ hc hqt hct hRt hκ₀m hκ₁m h0 h1',
    ae_restrict_mem hS] with x hx hxS
  have hkey : ∀ n, q * ‖h.J u x‖ₑ ≤ (c * (∫⁻ y in Ω, ‖h.J u y‖ₑ) +
      R * ℙ (fun y => ∑ i, ‖h.G i u y‖ₑ) x) + (q * ‖η n x - h.J u x‖ₑ +
      (c * (∫⁻ y in Ω, ‖η n y - h.J u y‖ₑ) +
      R * ℙ (fun y => ∑ i, ‖partialDeriv i (η n) y - h.G i u y‖ₑ) x)) := by
    intro n
    have h1 := sup_smooth (a := a) (δ := δ) hτ (hη n) x
    rw [← hq, ← hR] at h1
    have h2 : ∫⁻ w in 𝔹, ‖η n (x + τ • w)‖ₑ ≤
        c * ∫⁻ y in Ω, (‖h.J u y‖ₑ + ‖η n y - h.J u y‖ₑ) := by
      rw [hcc]
      refine (sup_scale measurableSet_ball hO (hmη n).eNorm hτ
        (fun w hw => hc x hxS w hw τ ⟨hτ, le_rfl⟩)).trans ?_
      gcongr with y
      exact sup_tri _ _
    rw [lintegral_add_left hmJ.eNorm] at h2
    have h3 : ℙ (fun y => ∑ i, ‖partialDeriv i (η n) y‖ₑ) x ≤ ℙ (fun y => ∑ i, ‖h.G i u y‖ₑ) x +
        ℙ (fun y => ∑ i, ‖partialDeriv i (η n) y - h.G i u y‖ₑ) x := by
      rw [← sup_P_add hKm]
      refine sup_P_mono (fun y => ?_) x
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => sup_tri _ _
    have h5 : ‖h.J u x‖ₑ ≤ ‖η n x - h.J u x‖ₑ + ‖η n x‖ₑ := by
      rw [eNorm_sub_rev, add_comm]; exact sup_tri _ _
    calc q * ‖h.J u x‖ₑ ≤ q * ‖η n x - h.J u x‖ₑ + q * ‖η n x‖ₑ := by rw [← mul_add]; gcongr
      _ ≤ q * ‖η n x - h.J u x‖ₑ + (c * ((∫⁻ y in Ω, ‖h.J u y‖ₑ) +
          ∫⁻ y in Ω, ‖η n y - h.J u y‖ₑ) + R * (ℙ (fun y => ∑ i, ‖h.G i u y‖ₑ) x +
          ℙ (fun y => ∑ i, ‖partialDeriv i (η n) y - h.G i u y‖ₑ) x)) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by ring
  have hfin : q * ‖h.J u x‖ₑ ≤ c * (∫⁻ y in Ω, ‖h.J u y‖ₑ) +
      R * ℙ (fun y => ∑ i, ‖h.G i u y‖ₑ) x := by
    have h1 := le_liminf_of_le (by isBoundedDefault)
        (Eventually.of_forall (f := atTop) fun n => tsub_le_iff_left.2 (hkey n))
    rw [hx] at h1
    exact tsub_eq_zero_iff_le.1 (le_antisymm h1 zero_le)
  have hb := (hP _ hKm x (hc x hxS)).trans (mul_le_mul_right (by
    simp only [Fin.sum_univ_two]
    exact ENNReal.lintegral_Lp_add_le (hmG 0).eNorm.aemeasurable (hmG 1).eNorm.aemeasurable
      (by norm_num : (1 : ℝ) ≤ 4)) C₁)
  rw [Fin.sum_univ_two]
  calc ‖h.J u x‖ₑ = q⁻¹ * (q * ‖h.J u x‖ₑ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 hqt, one_mul]
    _ ≤ q⁻¹ * ((c + R * C₁) * (∫⁻ y in Ω, ‖h.J u y‖ₑ) + (c + R * C₁) * _) := by
        gcongr q⁻¹ * ?_
        refine hfin.trans (add_le_add (by gcongr; exact le_self_add) ?_)
        exact (mul_le_mul_right hb R).trans (by rw [← mul_assoc]; gcongr; exact le_add_self)
    _ = _ := by rw [← mul_add, mul_assoc]

private theorem sup_morrey (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : V, ∀ᵐ x ∂mΩ, ‖h.J u x‖ₑ ≤
      C * ((∫⁻ y in Ω, ‖h.J u y‖ₑ) +
        ∑ i, (∫⁻ y in Ω, ‖h.G i u y‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) := by
  obtain ⟨hf, -, -, hO⟩ := finite_measures hΩ
  obtain ⟨D, hD, -⟩ := exists_C2Domain hΩ
  have hK : IsCompact (closure Ω) := hΩ.2.1.isCompact_closure
  have key : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : V, ∀ᵐ x ∂(volume.restrict (Ω ∩ closure Ω)), ‖h.J u x‖ₑ ≤
      C * ((∫⁻ y in Ω, ‖h.J u y‖ₑ) +
        ∑ i, (∫⁻ y in Ω, ‖h.G i u y‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) := by
    refine hK.induction_on (p := fun s => ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : V,
      ∀ᵐ x ∂(volume.restrict (Ω ∩ s)), ‖h.J u x‖ₑ ≤ C * ((∫⁻ y in Ω, ‖h.J u y‖ₑ) +
        ∑ i, (∫⁻ y in Ω, ‖h.G i u y‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ))) ⟨0, by simp, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨C, hC, hu⟩
      exact ⟨C, hC, fun u => ae_restrict_of_ae_restrict_of_subset
        (inter_subset_inter_right Ω hst) (hu u)⟩
    · rintro s t ⟨C, hC, hu⟩ ⟨C', hC', hu'⟩
      refine ⟨C + C', ENNReal.add_ne_top.2 ⟨hC, hC'⟩, fun u => ?_⟩
      rw [inter_union_distrib_left, ae_restrict_union_iff]
      refine ⟨(hu u).mono fun x hx => hx.trans ?_, (hu' u).mono fun x hx => hx.trans ?_⟩
      · gcongr; exact le_self_add
      · gcongr; exact le_add_self
    · intro b hb
      obtain ⟨r, hr, a, δ, hδ, τ, hτ, hcone⟩ :=
        dn_cone D
          (b := b) (by rwa [hD])
      rw [hD] at hcone
      refine ⟨Metric.ball b r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b hr), ?_⟩
      exact sup_local h hO (hO.inter measurableSet_ball) inter_subset_left hδ hτ
        fun x hx => hcone x (subset_closure hx.1) hx.2
  rwa [inter_eq_left.2 subset_closure] at key

private theorem sup_lint {μ : Measure (E 2)} {f : E 2 → ℝ} (hf : Integrable (fun x => f x ^ 4) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ) ∂μ = ofR (∫ x, f x ^ 4 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  congr 1
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs ⟨2, rfl⟩]

private theorem sup_real (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : V) (A : ℝ), 0 ≤ A → Integrable (fun y => h.J u y) mΩ →
      (∫ y in Ω, |h.J u y|) ≤ A →
      (∀ i, Integrable (fun y => h.G i u y ^ 4) mΩ) →
      (∀ i, ∫ y in Ω, h.G i u y ^ 4 ≤ A ^ 4) →
      ∀ᵐ x ∂mΩ, |h.J u x| ≤ C * A := by
  obtain ⟨C, hC, hM⟩ := sup_morrey hΩ h
  refine ⟨3 * C.toReal, by positivity, fun u A hA hi1 h1 hi2 h2 => ?_⟩
  have e1 : ∫⁻ y in Ω, ‖h.J u y‖ₑ ≤ ofR A := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hi1]
    exact ENNReal.ofReal_le_ofReal h1
  have e2 : ∀ i, (∫⁻ y in Ω, ‖h.G i u y‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ ofR A := by
    intro i
    rw [sup_lint (hi2 i)]
    calc ofR (∫ y in Ω, h.G i u y ^ 4) ^ (1 / 4 : ℝ)
        ≤ ofR (A ^ 4) ^ (1 / 4 : ℝ) := by
          gcongr
          exact h2 i
      _ = ofR A := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_natCast,
            ← Real.rpow_mul hA]
          norm_num
  filter_upwards [hM u] with x hx
  have e3 : ‖h.J u x‖ₑ ≤ ofR (3 * C.toReal * A) := by
    refine hx.trans ?_
    rw [Fin.sum_univ_two]
    calc _ ≤ C * (ofR A + (ofR A + ofR A)) := by
          gcongr
          · exact e2 0
          · exact e2 1
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_toReal hC]
          norm_num
          ring
  rw [Real.eNorm_eq_ofReal_abs] at e3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 e3

private theorem sta_mk {m : Measure (E 2)} {f : E 2 → ℝ} (hf : MemLp f 2 m) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫ x, f x ^ 2 ∂m ≤ B ^ 2) : ∃ F : Lp ℝ 2 m, F =ᵐ[m] f ∧ ‖F‖ ≤ B :=
  ⟨hf.toLp f, hf.coeFn_toLp,
    abs_le_of_sq_le_sq' (by rw [lp_norm_sq hf.coeFn_toLp]; exact h) hB |>.2⟩

private theorem sta_cs {m : Measure (E 2)} {a b : E 2 → ℝ} (ha : MemLp a 2 m) (hb : MemLp b 2 m)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : ∫ x, a x ^ 2 ∂m ≤ A ^ 2)
    (h2 : ∫ x, b x ^ 2 ∂m ≤ B ^ 2) :
    Integrable (fun x => a x * b x) m ∧ ∫ x, a x * b x ∂m ≤ A * B := by
  obtain ⟨a', ha', ha2⟩ := sta_mk ha hA h1
  obtain ⟨b', hb', hb2⟩ := sta_mk hb hB h2
  refine ⟨ha.integrable_mul hb, ?_⟩
  rw [← inner_toFun ha' hb']
  exact (real_inner_le_norm _ _).trans (mul_le_mul ha2 hb2 (norm_nonneg _) hA)

private theorem sup_pow (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : V, MemLp (fun x => h.J u x ^ k) 2 mΩ ∧
      ∫ x in Ω, (h.J u x ^ k) ^ 2 ≤ (C * ‖u‖ ^ k) ^ 2 := by
  obtain ⟨C, hC, hu⟩ := gn_pow hΩ h k hk
  refine ⟨√C, by positivity, fun u => ⟨sob_hup hΩ h k hk u, ?_⟩⟩
  rw [mul_pow, Real.sq_sqrt hC, ← pow_mul, mul_comm k 2]
  simpa only [← pow_mul, mul_comm k 2] using (hu u).2

private theorem sup_sum {W : Type*} [NormedAddCommGroup W] {u : W} (g : Fin 2 → W) (i : Fin 2) :
    ‖g i‖ ≤ ‖u‖ + ∑ i, ‖g i‖ :=
  (Finset.single_le_sum (f := fun i => ‖g i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _))

private theorem sup_abs [IsFiniteMeasure mΩ] {f : E 2 → ℝ} (hf : MemLp f 2 mΩ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫ x in Ω, f x ^ 2 ≤ B ^ 2) :
    Integrable f mΩ ∧ ∫ x in Ω, |f x| ≤ √((mΩ).real univ) * B := by
  have := sta_cs (memLp_const (μ := mΩ) (1 : ℝ)) hf.norm (A := √((mΩ).real univ)) (B := B)
    (by positivity) hB (by rw [Real.sq_sqrt (by positivity)]; simp) (by simpa using h)
  simp only [one_mul, Real.norm_eq_abs] at this
  exact ⟨hf.integrable (by norm_num), this.2⟩

private theorem sup_one (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : V) (g : Fin 2 → V), Reg2 h u g →
      ∀ᵐ x ∂mΩ, |h.J u x| ≤ C * (‖u‖ + ∑ i, ‖g i‖) := by
  obtain ⟨hf, -, -, hO⟩ := finite_measures hΩ
  obtain ⟨C, hC, hM⟩ := sup_real hΩ h
  obtain ⟨C₁, hC₁, h1⟩ := sup_pow hΩ h 1 le_rfl
  obtain ⟨C₂, hC₂, h2⟩ := sup_pow hΩ h 2 (by norm_num)
  set m₀ : ℝ := √((mΩ).real univ) with hm₀
  refine ⟨C * (m₀ * C₁ + √C₂ + 1), by positivity, fun u g hg => ?_⟩
  have hN : 0 ≤ ‖u‖ + ∑ i, ‖g i‖ := by positivity
  have hle := sup_sum (u := u) g
  have hu : ‖u‖ ≤ ‖u‖ + ∑ i, ‖g i‖ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  set N := ‖u‖ + ∑ i, ‖g i‖ with hNdef
  rw [mul_assoc]
  have e1 := sup_abs (B := C₁ * ‖u‖) (Lp.memLp (h.J u)) (by positivity) (by simpa using (h1 u).2)
  have e2 : ∀ i, Integrable (fun y => h.G i u y ^ 4) mΩ ∧
      ∫ y in Ω, h.G i u y ^ 4 ≤ (C₂ * ‖g i‖ ^ 2) ^ 2 := by
    intro i
    rw [← hg i]
    have h3 := h2 (g i)
    have h4 : (fun x => (h.J (g i) x ^ 2) ^ 2) = fun x => h.J (g i) x ^ 4 := by
      funext x; ring
    refine ⟨?_, ?_⟩
    · have h5 := h3.1.integrable_sq
      rwa [h4] at h5
    · have h5 := h3.2
      rwa [h4] at h5
  refine hM u _ (by positivity) e1.1 ?_ (fun i => (e2 i).1) fun i => (e2 i).2.trans ?_
  · refine e1.2.trans ?_
    calc m₀ * (C₁ * ‖u‖) ≤ m₀ * C₁ * N := by rw [mul_assoc]; gcongr
      _ ≤ _ := by gcongr; linarith [Real.sqrt_nonneg C₂]
  · calc (C₂ * ‖g i‖ ^ 2) ^ 2 = (√C₂ * ‖g i‖) ^ 4 := by
          rw [show (√C₂ * ‖g i‖) ^ 4 = (√C₂ ^ 2) ^ 2 * ‖g i‖ ^ 4 by ring, Real.sq_sqrt hC₂]
          ring
      _ ≤ _ := by
          gcongr
          · linarith [show 0 ≤ m₀ * C₁ by positivity]
          · exact hle i

variable [CompleteSpace V]

omit [CompleteSpace V] in
private theorem sup_powers (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : V) (g : Fin 2 → V), Reg2 h u g → ∀ᵐ x ∂mΩ,
      |h.J u x| ^ (n + 1) ≤ C * (‖u‖ ^ n * (‖u‖ + ∑ i, ‖g i‖)) := by
  obtain ⟨hf, -, -, hO⟩ := finite_measures hΩ
  obtain ⟨C, hC, hM⟩ := sup_real hΩ h
  obtain ⟨C₀, hC₀, h0⟩ := sup_one hΩ h
  obtain ⟨C₁, hC₁, h1⟩ := sup_pow hΩ h (n + 1) (by omega)
  obtain ⟨C₂, hC₂, h2⟩ := sup_pow hΩ h (4 * n) (by omega)
  obtain ⟨C₃, hC₃, h3⟩ := sup_pow hΩ h 4 (by norm_num)
  set m₀ : ℝ := √((mΩ).real univ) with hm₀
  set K : ℝ := m₀ * C₁ + (n + 1) * (C₂ * C₃ + 1) with hK
  refine ⟨C * K, by positivity, fun u g hg => ?_⟩
  have hN : 0 ≤ ‖u‖ + ∑ i, ‖g i‖ := by positivity
  have hle := sup_sum (u := u) g
  have hu : ‖u‖ ≤ ‖u‖ + ∑ i, ‖g i‖ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  set N := ‖u‖ + ∑ i, ‖g i‖ with hNdef
  obtain ⟨w, hw, hwG⟩ := h1_comp hΩ h (f := fun t => t ^ (n + 1)) (by fun_prop) u (h0 u g hg)
  have hd : ∀ t : ℝ, deriv (fun t => t ^ (n + 1)) t = (n + 1 : ℝ) * t ^ n := by
    intro t
    simp
  have e1 := sup_abs (h1 u).1 (by positivity) (h1 u).2
  have e2 : ∀ i, Integrable (fun y => h.G i w y ^ 4) mΩ ∧
      ∫ y in Ω, h.G i w y ^ 4 ≤ (n + 1) ^ 4 * ((C₂ * ‖u‖ ^ (4 * n)) * (C₃ * ‖g i‖ ^ 4)) := by
    intro i
    have hc := sta_cs (h2 u).1 (h3 (g i)).1 (by positivity) (by positivity) (h2 u).2 (h3 (g i)).2
    have hae : (fun y => h.G i w y ^ 4) =ᵐ[mΩ]
        fun x => (n + 1 : ℝ) ^ 4 * (h.J u x ^ (4 * n) * h.J (g i) x ^ 4) := by
      have h4 := hg i
      filter_upwards [hwG i] with x hx
      rw [hx, hd, h4]
      ring
    refine ⟨(hc.1.const_mul _).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_const_mul]
    gcongr
    exact hc.2
  have e3 : Integrable (fun y => h.J w y) mΩ :=
    e1.1.congr hw.symm
  have e4 : ∫ y in Ω, |h.J w y| ≤ m₀ * (C₁ * ‖u‖ ^ (n + 1)) := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) e1.2
    filter_upwards [hw] with x hx
    rw [hx]
  have h5 := hM w (K * (‖u‖ ^ n * N)) (by positivity) e3 (e4.trans ?_) (fun i => (e2 i).1)
    fun i => (e2 i).2.trans ?_
  · filter_upwards [h5, hw] with x hx hx'
    rw [hx', abs_pow] at hx
    rwa [mul_assoc]
  · calc m₀ * (C₁ * ‖u‖ ^ (n + 1)) = m₀ * C₁ * (‖u‖ ^ n * ‖u‖) := by ring
      _ ≤ K * (‖u‖ ^ n * N) := by
          gcongr
          have : 0 ≤ ((n : ℝ) + 1) * (C₂ * C₃ + 1) := by positivity
          linarith
  · have h6 : C₂ * C₃ ≤ (C₂ * C₃ + 1) ^ 4 := by
      have h7 : 0 ≤ C₂ * C₃ := by positivity
      nlinarith [sq_nonneg (C₂ * C₃), sq_nonneg (C₂ * C₃ + 1), pow_nonneg h7 3, pow_nonneg h7 4]
    have h8 : (n + 1 : ℝ) * (C₂ * C₃ + 1) ≤ K := by
      have : 0 ≤ m₀ * C₁ := by positivity
      linarith
    calc (n + 1 : ℝ) ^ 4 * ((C₂ * ‖u‖ ^ (4 * n)) * (C₃ * ‖g i‖ ^ 4))
        = (n + 1 : ℝ) ^ 4 * (C₂ * C₃) * (‖u‖ ^ n * ‖g i‖) ^ 4 := by
          rw [mul_pow (‖u‖ ^ n), ← pow_mul, mul_comm n 4]; ring
      _ ≤ (n + 1 : ℝ) ^ 4 * (C₂ * C₃ + 1) ^ 4 * (‖u‖ ^ n * N) ^ 4 := by
          gcongr
          exact hle i
      _ = ((n + 1 : ℝ) * (C₂ * C₃ + 1) * (‖u‖ ^ n * N)) ^ 4 := by ring
      _ ≤ (K * (‖u‖ ^ n * N)) ^ 4 := by gcongr

omit [CompleteSpace V] in
private theorem sup_bd (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : V) (g : Fin 2 → V), Reg2 h u g →
      ∀ᵐ x ∂(volume.restrict Ω), |h.J u x| ≤ C * (‖u‖ ^ (1 - ε) * (‖u‖ + ∑ i, ‖g i‖) ^ ε) := by
  have _ : 0 ≤ 1 - ε := sub_nonneg.2 hε1
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero] at hn
      exact absurd hn (not_lt.2 (by positivity))
    · exact h0
  have hnε : 1 ≤ ε * (n + 1 : ℕ) := by
    have h1 : 1 < n * ε := (div_lt_iff₀ hε).1 hn
    push_cast
    nlinarith
  obtain ⟨C, hC, hP⟩ := sup_powers hΩ h n hn1
  refine ⟨max 1 C, by positivity, fun u g hg => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 mΩ] with x hx
    rw [hx]
    simp only [Pi.zero_apply, abs_zero]
    positivity
  have hu : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hN : ‖u‖ ≤ ‖u‖ + ∑ i, ‖g i‖ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  filter_upwards [hP u g hg] with x hx
  set N := ‖u‖ + ∑ i, ‖g i‖ with hNdef
  have hNp : 0 < N := hu.trans_le hN
  refine le_of_pow_le_pow_left₀ (n := n + 1) (by omega) (by positivity) (hx.trans ?_)
  have h1 : ‖u‖ ^ n * N ≤ (‖u‖ ^ (1 - ε) * N ^ ε) ^ (n + 1) := by
    have h2 : 1 ≤ N / ‖u‖ := (one_le_div hu).2 hN
    have h3 : N / ‖u‖ ≤ (N / ‖u‖) ^ (ε * (n + 1 : ℕ)) := by
      conv_lhs => rw [← Real.rpow_one (N / ‖u‖)]
      exact Real.rpow_le_rpow_of_exponent_le h2 hnε
    have h4 : ‖u‖ ^ (1 - ε) * N ^ ε = ‖u‖ * (N / ‖u‖) ^ ε := by
      rw [Real.div_rpow hNp.le hu.le, Real.rpow_sub hu, Real.rpow_one]
      ring
    calc ‖u‖ ^ n * N = ‖u‖ ^ (n + 1) * (N / ‖u‖) := by
          rw [pow_succ]; field_simp
      _ ≤ ‖u‖ ^ (n + 1) * (N / ‖u‖) ^ (ε * (n + 1 : ℕ)) := by gcongr
      _ = _ := by rw [h4, mul_pow, Real.rpow_mul (by positivity), Real.rpow_natCast]
  calc C * (‖u‖ ^ n * N) ≤ max 1 C ^ (n + 1) * (‖u‖ ^ (1 - ε) * N ^ ε) ^ (n + 1) := by
        gcongr
        exact (le_max_right 1 C).trans (le_self_pow₀ (le_max_left 1 C) (by omega))
    _ = _ := (mul_pow _ _ _).symm

end

/-! ### The dissipation of the energy -/

section

variable [CompleteSpace V]

private theorem end_integrable {S : Measure (E 2)} (x y : Lp ℝ 2 S) :
    Integrable (fun a => x a * y a) S := by
  have := (Lp.memLp x).integrable_mul (Lp.memLp y)
  exact this

/-- Multiplication by a bounded function on `L²`. -/
private theorem end_bdm {S : Measure (E 2)} {a : E 2 → ℝ} (ha : AEStronglyMeasurable a S) {R : ℝ}
    (hR : ∀ x, |a x| ≤ R) (y : Lp ℝ 2 S) :
    ∃ z : Lp ℝ 2 S, z =ᵐ[S] (fun x => a x * y x) ∧ ‖z‖ ≤ R * ‖y‖ := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hm : MemLp (fun x => a x * y x) 2 S := by
    refine MemLp.of_le_mul (c := R) (Lp.memLp y) (ha.mul (Lp.aestronglyMeasurable y))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hR x) (abs_nonneg _)
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hR x) (abs_nonneg _)

private theorem end_bdm_lower {S : Measure (E 2)} {a : E 2 → ℝ} {a₀ : ℝ} (h0 : ∀ x, a₀ ≤ a x)
    {y z : Lp ℝ 2 S} (hz : z =ᵐ[S] fun x => a x * y x) : a₀ * ‖y‖ ^ 2 ≤ ⟪z, y⟫ := by
  have h1 : ⟪z, y⟫ = ∫ x, z x * y x ∂S := inner_toFun (ae_eq_refl _) (ae_eq_refl _)
  have h2 : ‖y‖ ^ 2 = ∫ x, y x * y x ∂S := by
    rw [← real_inner_self_eq_norm_sq]; exact inner_toFun (ae_eq_refl _) (ae_eq_refl _)
  rw [h1, h2, ← integral_const_mul]
  refine integral_mono_ae ((end_integrable y y).const_mul _) (end_integrable z y) ?_
  filter_upwards [hz] with x hx
  change a₀ * (y x * y x) ≤ z x * y x
  rw [hx]
  nlinarith [h0 x, mul_self_nonneg (y x), mul_le_mul_of_nonneg_right (h0 x) (mul_self_nonneg (y x))]

/-- A function of linear growth of two elements of `L²`. -/
private theorem end_lin {S : Measure (E 2)} {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {R : ℝ} (hR : ∀ a b, |F a b| ≤ R * (1 + |a| + |b|)) (o y z : Lp ℝ 2 S)
    (ho : o =ᵐ[S] fun _ => 1) :
    ∃ l : Lp ℝ 2 S, l =ᵐ[S] (fun x => F (y x) (z x)) ∧ ‖l‖ ≤ R * (‖o‖ + ‖y‖ + ‖z‖) := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans ((hR 0 0).trans_eq (by simp))
  have hms : AEStronglyMeasurable (fun x => F (y x) (z x)) S :=
    hF.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable y).prodMk (Lp.aestronglyMeasurable z))
  have hb : ∀ᵐ x ∂S, ‖F (y x) (z x)‖ ≤ R * ‖(|o| + |y| + |z| : Lp ℝ 2 S) x‖ := by
    filter_upwards [Lp.coeFn_add (|o| + |y|) |z|, Lp.coeFn_add |o| |y|, Lp.coeFn_abs o,
      Lp.coeFn_abs y, Lp.coeFn_abs z, ho] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5, h6, Real.norm_eq_abs]
    refine (hR _ _).trans (mul_le_mul_of_nonneg_left ?_ hR0)
    simpa using le_abs_self (1 + |y x| + |z x|)
  have hm : MemLp (fun x => F (y x) (z x)) 2 S := (Lp.memLp _).of_le_mul hms hb
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  have h1 : ‖hm.toLp _‖ ≤ R * ‖(|o| + |y| + |z| : Lp ℝ 2 S)‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hm.coeFn_toLp, hb] with x hx hx'
    rw [hx]; exact hx'
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hR0)
  calc ‖(|o| + |y| + |z| : Lp ℝ 2 S)‖ ≤ ‖|o|‖ + ‖|y|‖ + ‖|z|‖ := norm_add₃_le
    _ = _ := by rw [norm_abs_eq_norm, norm_abs_eq_norm, norm_abs_eq_norm]

omit [CompleteSpace V] in
/-- The product of two elements of `H¹(Ω)` as an element of `L²(Ω)`. -/
private theorem end_mul (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u g : V,
    ∃ z : L2 Ω, z =ᵐ[volume.restrict Ω] (fun x => h.J u x * h.J g x) ∧
      ‖z‖ ≤ C * ‖u‖ * ‖g‖ := by
  obtain ⟨C, hC, H⟩ := mul_l2 hΩ h one_pos le_rfl
  refine ⟨C, hC, fun u g => ?_⟩
  obtain ⟨h1, h2⟩ := H u g
  refine ⟨h1.toLp _, h1.coeFn_toLp, ?_⟩
  rw [← lp_norm_sq h1.coeFn_toLp] at h2
  have h3 := abs_le_of_sq_le_sq h2 (by positivity)
  simpa using (le_abs_self _).trans h3

omit [CompleteSpace V] in
/-- The square of an element of `H¹(Ω)` as an element of `L²(Ω)`. -/
private theorem end_sq (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : V)
    (z : L2 Ω), z =ᵐ[volume.restrict Ω] (fun x => h.J u x * h.J u x) →
      ‖z‖ ≤ C * ‖h.J u‖ * ‖u‖ := by
  obtain ⟨C, hC, H⟩ := lady hΩ h
  refine ⟨√C, by positivity, fun u z hz => ?_⟩
  have h2 : ‖z‖ ^ 2 ≤ (√C * ‖h.J u‖ * ‖u‖) ^ 2 := by
    rw [lp_norm_sq hz, mul_pow, mul_pow, Real.sq_sqrt hC]
    refine le_trans (le_of_eq ?_) (H u)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

omit [CompleteSpace V] in
private theorem end_mul_mem (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (u v : V) (gu gv : Fin 2 → V)
    (hu : Reg2 h u gu) (hv : Reg2 h v gv) :
    ∃ w : V, h.J w =ᵐ[volume.restrict Ω] (fun x => h.J u x * h.J v x) ∧
      ∀ i, h.G i w =ᵐ[volume.restrict Ω]
        fun x => h.J u x * h.G i v x + h.J v x * h.G i u x := by
  obtain ⟨C, hC, H⟩ := mul_l2 hΩ h one_pos le_rfl
  refine h1_mul hΩ h u v (H u v).1 fun i => ?_
  rw [← hu i, ← hv i]
  exact (H u (gv i)).1.add (H v (gu i)).1

end

section

variable [CompleteSpace V]

/-- The algebra of the convective terms. -/
private theorem end_conv_alg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {κ D : ℝ}
    {v a c f g₁ g₂ q : Fin 2 → H} (key : ∀ i, a i + c i = g₁ i + (D / 2) • g₂ i - f i)
    (hfv : ∀ i, f i = κ • v i + q i) :
    ∑ i, ⟪v i, a i⟫ + ∑ i, ⟪v i, c i⟫ = ∑ i, ⟪v i, g₁ i⟫ +
      D / 2 * ∑ i, ⟪v i, g₂ i⟫ - (κ * ∑ i, ‖v i‖ ^ 2 + ∑ i, ⟪v i, q i⟫) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_add_right, key i, hfv i, inner_sub_right, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]

/-- Cancellation in the equation of the pressure. -/
private theorem end_darcy_alg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {κ r : ℝ}
    (hκ : κ ≠ 0) {v f q z : Fin 2 → H} (hf : ∀ i, f i = κ • v i + q i)
    (h : ∑ i, ⟪q i, z i⟫ = κ * r + ∑ i, ⟪f i, z i⟫) : ∑ i, ⟪v i, z i⟫ = -r := by
  simp only [hf, inner_add_left, inner_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum,
    conj_trivial] at h
  have h4 : κ * (∑ i, ⟪v i, z i⟫ + r) = 0 := by linarith
  linarith [(mul_eq_zero.1 h4).resolve_left hκ]

/-- The final inequality of the duality argument. -/
private theorem end_press_alg {P κ g N A F q s₀ s₁ : ℝ} (hP : 0 ≤ P) (hκ : 0 ≤ κ) (hg : 0 ≤ g)
    (hN : 0 ≤ N) (hA : 0 ≤ A) (hF : 0 ≤ F) (h5 : P ^ 2 = κ * q + (s₀ + s₁))
    (h6 : q ≤ g * (N * P)) (h0 : |s₀| ≤ A * F * P) (h1 : |s₁| ≤ A * F * P) :
    P ≤ (N + 2 * A) * (κ * g + F) := by
  have e0 := (le_abs_self _).trans h0
  have e1 := (le_abs_self _).trans h1
  have e2 := mul_le_mul_of_nonneg_left h6 hκ
  have e3 : 0 ≤ P * (2 * A * (κ * g)) := by positivity
  have e4 : 0 ≤ P * (N * F) := by positivity
  have h7 : P * P ≤ P * ((N + 2 * A) * (κ * g + F)) := by nlinarith
  rcases hP.eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_left h7 h

omit [CompleteSpace V] in
/-- Darcy's law in terms of elements of `L²(Ω)`. -/
private theorem end_darcy {h : H1 Ω V} {K χ : ℝ} (hK : 0 < K) {γ : E 2 → ℝ}
    (hγ : MemLp γ 2 (volume.restrict Ω)) {φ μ σ p : V} {v : Fin 2 → L2 Ω}
    (hD : Darcy h K χ γ φ μ σ p v) :
    ∃ f : Fin 2 → L2 Ω,
      (∀ i, f i =ᵐ[volume.restrict Ω] fun x => (h.J μ x + χ * h.J σ x) * h.G i φ x) ∧
      (∀ i, f i = (1 / K) • v i + h.G i p) ∧
      (∀ ζ, ∑ i, ⟪h.G i p, h.G i ζ⟫ = 1 / K * ⟪hγ.toLp γ, h.J ζ⟫ + ∑ i, ⟪f i, h.G i ζ⟫) ∧
      ∀ ζ, ∑ i, ⟪v i, h.G i ζ⟫ = -⟪hγ.toLp γ, h.J ζ⟫ := by
  obtain ⟨hm, -, he, hv⟩ := hD
  have hf : ∀ i, (hm i).toLp _ =ᵐ[volume.restrict Ω]
    fun x => (h.J μ x + χ * h.J σ x) * h.G i φ x := fun i => (hm i).coeFn_toLp
  have h1 : ∀ i, (hm i).toLp _ = (1 / K) • v i + h.G i p := by
    intro i
    refine Lp.ext ?_
    filter_upwards [hf i, hv i, Lp.coeFn_add ((1 / K) • v i) (h.G i p),
      Lp.coeFn_smul (1 / K) (v i)] with x h1 h2 h3 h4
    rw [h1, h3, Pi.add_apply, h4, Pi.smul_apply, h2, smul_eq_mul]
    field_simp
    ring
  have h2 : ∀ ζ, ∑ i, ⟪h.G i p, h.G i ζ⟫ =
      1 / K * ⟪hγ.toLp γ, h.J ζ⟫ + ∑ i, ⟪(hm i).toLp _, h.G i ζ⟫ := by
    intro ζ
    rw [he ζ, inner_toFun hγ.coeFn_toLp (ae_eq_refl _), Fin.sum_univ_two,
      inner_toFun (hf 0) (ae_eq_refl _), inner_toFun (hf 1) (ae_eq_refl _), ← integral_const_mul]
    have i1 : Integrable (fun x => 1 / K * (γ x * h.J ζ x)) (volume.restrict Ω) :=
      (hγ.integrable_mul (Lp.memLp (h.J ζ))).const_mul _
    have i2 : ∀ i, Integrable (fun x => (h.J μ x + χ * h.J σ x) * h.G i φ x * h.G i ζ x)
      (volume.restrict Ω) := fun i => (hm i).integrable_mul (Lp.memLp (h.G i ζ))
    rw [← integral_add (i2 0) (i2 1)]
    refine Eq.trans ?_ (integral_add i1 ((i2 0).add (i2 1)))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Fin.sum_univ_two]
    ring
  exact ⟨fun i => (hm i).toLp _, hf, h1, h2, fun ζ =>
    end_darcy_alg (by positivity) h1 (h2 ζ)⟩

omit [CompleteSpace V] in
/-- The convective terms of the energy identity. -/
private theorem end_conv (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {K χ D : ℝ} {γ' : L2 Ω}
    {φ μ σ p : V} {v f a c : Fin 2 → L2 Ω} {gφ gμ gσ : Fin 2 → V}
    (hφ : Reg2 h φ gφ) (hμ : Reg2 h μ gμ) (hσ : Reg2 h σ gσ)
    (hf : ∀ i, f i =ᵐ[volume.restrict Ω] fun x => (h.J μ x + χ * h.J σ x) * h.G i φ x)
    (hfv : ∀ i, f i = (1 / K) • v i + h.G i p)
    (hv : ∀ ζ, ∑ i, ⟪v i, h.G i ζ⟫ = -⟪γ', h.J ζ⟫)
    (ha : ∀ i, a i =ᵐ[volume.restrict Ω] fun x => h.J φ x * h.G i μ x)
    (hc : ∀ i, c i =ᵐ[volume.restrict Ω] fun x =>
      h.J σ x * (D * h.G i σ x - χ * h.G i φ x)) :
    ∃ w₁ w₂ : V, h.J w₁ =ᵐ[volume.restrict Ω] (fun x => h.J φ x * h.J μ x) ∧
      h.J w₂ =ᵐ[volume.restrict Ω] (fun x => h.J σ x * h.J σ x) ∧
      ∑ i, ⟪v i, a i⟫ + ∑ i, ⟪v i, c i⟫ = -⟪γ', h.J w₁⟫ - D / 2 * ⟪γ', h.J w₂⟫ -
        1 / K * ∑ i, ‖v i‖ ^ 2 + ⟪γ', h.J p⟫ := by
  obtain ⟨w₁, h1, h1'⟩ := end_mul_mem hΩ h φ μ gφ gμ hφ hμ
  obtain ⟨w₂, h2, h2'⟩ := end_mul_mem hΩ h σ σ gσ gσ hσ hσ
  refine ⟨w₁, w₂, h1, h2, ?_⟩
  have key : ∀ i, a i + c i = h.G i w₁ + (D / 2) • h.G i w₂ - f i := by
    intro i
    refine Lp.ext ?_
    filter_upwards [ha i, hc i, hf i, h1' i, h2' i, Lp.coeFn_add (a i) (c i),
      Lp.coeFn_sub (h.G i w₁ + (D / 2) • h.G i w₂) (f i),
      Lp.coeFn_add (h.G i w₁) ((D / 2) • h.G i w₂), Lp.coeFn_smul (D / 2) (h.G i w₂)]
      with x e1 e2 e3 e4 e5 e6 e7 e8 e9
    rw [e6, e7, Pi.add_apply, Pi.sub_apply, e8, Pi.add_apply, e9, Pi.smul_apply, e1, e2, e3, e4,
      e5, smul_eq_mul]
    ring
  rw [end_conv_alg (g₁ := fun i => h.G i w₁) (g₂ := fun i => h.G i w₂)
    (q := fun i => h.G i p) key hfv, hv, hv, hv]
  ring

omit [CompleteSpace V] in
private theorem end_comb (h : H1 Ω V) (χ : ℝ) (μ σ : V) :
    h.J (μ + χ • σ) =ᵐ[volume.restrict Ω] fun x => h.J μ x + χ * h.J σ x := by
  have e : h.J (μ + χ • σ) = h.J μ + χ • h.J σ := by rw [map_add, map_smul]
  rw [e]
  filter_upwards [Lp.coeFn_add (h.J μ) (χ • h.J σ), Lp.coeFn_smul χ (h.J σ)] with x e1 e2
  rw [e1, Pi.add_apply, e2, Pi.smul_apply, smul_eq_mul]

omit [CompleteSpace V] in
private theorem end_le (h : H1 Ω V) (u : V) : ‖h.J u‖ ≤ ‖u‖ ∧ ∀ i, ‖h.G i u‖ ≤ ‖u‖ := by
  have h1 := h.inner_eq u u
  simp only [real_inner_self_eq_norm_sq, Fin.sum_univ_two] at h1
  refine ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖h.G 0 u‖, sq_nonneg ‖h.G 1 u‖])
    (norm_nonneg _) |>.2, ?_⟩
  rw [Fin.forall_fin_two]
  exact ⟨(abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖h.J u‖, sq_nonneg ‖h.G 1 u‖])
    (norm_nonneg _)).2, (abs_le_of_sq_le_sq'
      (by nlinarith [sq_nonneg ‖h.J u‖, sq_nonneg ‖h.G 0 u‖]) (norm_nonneg _)).2⟩

omit [CompleteSpace V] in
/-- The force of Darcy's law tested with a function in `H¹(Ω)`. -/
private theorem end_force (h : H1 Ω V) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (H₂ : ∀ u g : V, ∃ z : L2 Ω, z =ᵐ[volume.restrict Ω] (fun x => h.J u x * h.J g x) ∧
      ‖z‖ ≤ C₂ * ‖u‖ * ‖g‖) {χ : ℝ} {φ μ σ g : V} {f y : L2 Ω} {i : Fin 2}
    (hf : f =ᵐ[volume.restrict Ω] fun x => (h.J μ x + χ * h.J σ x) * h.G i φ x)
    (hy : h.J g = y) :
    |⟪f, y⟫| ≤ C₂ * ((‖μ‖ + |χ| * ‖σ‖) * ‖φ‖) * ‖g‖ := by
  subst hy
  obtain ⟨z, hz, hzn⟩ := H₂ (μ + χ • σ) g
  have h1 : ⟪f, h.J g⟫ = ⟪z, h.G i φ⟫ := by
    rw [inner_toFun hf (ae_eq_refl _), inner_toFun hz (ae_eq_refl _)]
    refine integral_congr_ae ?_
    filter_upwards [end_comb h χ μ σ] with x e1
    rw [e1]
    ring
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h2 : ‖μ + χ • σ‖ ≤ ‖μ‖ + |χ| * ‖σ‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  calc ‖z‖ * ‖h.G i φ‖ ≤ (C₂ * (‖μ‖ + |χ| * ‖σ‖) * ‖g‖) * ‖φ‖ := by
        refine mul_le_mul (hzn.trans ?_) ((end_le h φ).2 i) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC₂) (norm_nonneg _)
    _ = _ := by ring

/-- The bound of the pressure by duality. -/
private theorem end_pressure (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (χ κ : ℝ) (γ' : L2 Ω) (φ μ σ p : V) (f : Fin 2 → L2 Ω), 0 ≤ κ → (∫ x in Ω, h.J p x = 0) →
      (∀ i, f i =ᵐ[volume.restrict Ω] fun x => (h.J μ x + χ * h.J σ x) * h.G i φ x) →
      (∀ ζ, ∑ i, ⟪h.G i p, h.G i ζ⟫ = κ * ⟪γ', h.J ζ⟫ + ∑ i, ⟪f i, h.G i ζ⟫) →
      ‖h.J p‖ ≤ C * (κ * ‖γ'‖ + (‖μ‖ + |χ| * ‖σ‖) * ‖φ‖) := by
  obtain ⟨N, hN⟩ := neumann_solver hΩ h
  obtain ⟨C₁, hC₁, H₁⟩ := h2_reg hΩ h
  obtain ⟨C₂, hC₂, H₂⟩ := end_mul hΩ h
  set C₃ := C₁ * (1 + ‖N‖) with hC₃
  refine ⟨‖N‖ + 2 * C₂ * C₃, by positivity, fun χ κ γ' φ μ σ p f hκ hp hf he => ?_⟩
  set q := N (h.J p, 0) with hq
  have hqn : ‖q‖ ≤ ‖N‖ * ‖h.J p‖ := by
    refine (N.le_opNorm _).trans_eq ?_
    simp [Prod.norm_def]
  have hqe : ∀ ζ, ∑ i, ⟪h.G i q, h.G i ζ⟫ = ⟪h.J p, h.J ζ⟫ := by
    intro ζ
    simpa using (hN (h.J p) 0).2 hp ζ
  obtain ⟨g, hg, hgn⟩ := H₁ q (h.J p) hqe
  have hgn' : ∀ i, ‖g i‖ ≤ C₃ * ‖h.J p‖ := by
    intro i
    refine (hgn i).trans ?_
    rw [hC₃, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    have := (end_le h q).1.trans hqn
    linarith
  have h8 : ∀ i, |⟪f i, h.G i q⟫| ≤ C₂ * C₃ * ((‖μ‖ + |χ| * ‖σ‖) * ‖φ‖) * ‖h.J p‖ := by
    intro i
    refine (end_force h hC₂ H₂ (hf i) (hg i)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hgn' i) (by positivity)).trans_eq (by ring)
  have h5 : ‖h.J p‖ ^ 2 = κ * ⟪γ', h.J q⟫ + ∑ i, ⟪f i, h.G i q⟫ := by
    rw [← he q, ← real_inner_self_eq_norm_sq, ← hqe p]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  have h6 : ⟪γ', h.J q⟫ ≤ ‖γ'‖ * (‖N‖ * ‖h.J p‖) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((end_le h q).1.trans hqn) (norm_nonneg _))
  rw [Fin.sum_univ_two] at h5
  have h9 := end_press_alg (norm_nonneg _) hκ (norm_nonneg _) (norm_nonneg _)
    (by positivity) (by positivity) h5 h6 (h8 0) (h8 1)
  exact h9.trans_eq (by ring)

end

section

variable [CompleteSpace V]

private theorem end_split {S : Measure (E 2)} (m z v a : Fin 2 → Lp ℝ 2 S) (l t y : Lp ℝ 2 S)
    {F : E 2 → ℝ} (hF : F =ᵐ[S] fun x => -(∑ i, m i x * z i x) + (l x - t x) * y x +
      ∑ i, v i x * a i x) :
    ∫ x, F x ∂S = -(∑ i, ⟪m i, z i⟫) + (⟪l, y⟫ - ⟪t, y⟫) + ∑ i, ⟪v i, a i⟫ := by
  have hi : ∀ x y : Lp ℝ 2 S, ⟪x, y⟫ = ∫ b, x b * y b ∂S := fun x y =>
    inner_toFun (ae_eq_refl _) (ae_eq_refl _)
  have e1 : ∫ x, (∑ i, m i x * z i x) ∂S = ∑ i, ⟪m i, z i⟫ := by
    rw [integral_finsetSum _ fun i _ => end_integrable _ _]
    exact Finset.sum_congr rfl fun i _ => (hi _ _).symm
  have e2 : ∫ x, (∑ i, v i x * a i x) ∂S = ∑ i, ⟪v i, a i⟫ := by
    rw [integral_finsetSum _ fun i _ => end_integrable _ _]
    exact Finset.sum_congr rfl fun i _ => (hi _ _).symm
  have i1 : Integrable (fun x => ∑ i, m i x * z i x) S :=
    integrable_finsetSum _ fun i _ => end_integrable _ _
  have i2 : Integrable (fun x => ∑ i, v i x * a i x) S :=
    integrable_finsetSum _ fun i _ => end_integrable _ _
  have i3 : Integrable (fun x => (l x - t x) * y x) S := by
    refine ((end_integrable l y).sub (end_integrable t y)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  have e3 : ∫ x, (l x - t x) * y x ∂S = ⟪l, y⟫ - ⟪t, y⟫ := by
    rw [hi, hi, ← integral_sub (end_integrable l y) (end_integrable t y)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [integral_congr_ae hF, ← e1, ← e2, ← e3, ← integral_neg]
  refine (integral_add (i1.neg.add i3) i2).trans ?_
  congr 1
  exact integral_add i1.neg i3

private theorem end_coer_alg {a Γ P I X m₀ c k : ℝ} (hm : 0 < m₀) (hP : 0 ≤ P)
    (g₀ g₁ : ℝ) (hΓ : Γ = g₀ ^ 2 + g₁ ^ 2) (ha : a ^ 2 = P ^ 2 + Γ)
    (h1 : P ≤ c * (g₀ + g₁ + |I|)) (h2 : I ^ 2 ≤ k * X) :
    m₀ / (1 + 3 * c ^ 2) * a ^ 2 - m₀ * (3 * c ^ 2 * k) * X ≤ m₀ * Γ := by
  have h3 : P ^ 2 ≤ c ^ 2 * (3 * (Γ + I ^ 2)) := by
    calc P ^ 2 ≤ (c * (g₀ + g₁ + |I|)) ^ 2 := pow_le_pow_left₀ hP h1 2
      _ = c ^ 2 * (g₀ + g₁ + |I|) ^ 2 := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        nlinarith [sq_nonneg (g₀ - g₁), sq_nonneg (g₀ - |I|), sq_nonneg (g₁ - |I|), sq_abs I]
  have h4 : a ^ 2 ≤ (1 + 3 * c ^ 2) * Γ + 3 * c ^ 2 * (k * X) := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * c ^ 2)
    linarith
  have hpos : 0 < 1 + 3 * c ^ 2 := by positivity
  have h6 : 0 ≤ 3 * c ^ 2 * (k * X) := by
    have : 0 ≤ k * X := (sq_nonneg _).trans h2
    positivity
  have h5 : a ^ 2 / (1 + 3 * c ^ 2) ≤ Γ + 3 * c ^ 2 * (k * X) := by
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg h6 (by positivity : 0 ≤ 3 * c ^ 2)]
  have h7 := mul_le_mul_of_nonneg_left h5 hm.le
  calc m₀ / (1 + 3 * c ^ 2) * a ^ 2 - m₀ * (3 * c ^ 2 * k) * X
      = m₀ * (a ^ 2 / (1 + 3 * c ^ 2)) - m₀ * (3 * c ^ 2 * (k * X)) := by ring
    _ ≤ _ := by linarith

/-- Coercivity of the dissipation in `μ`. -/
private theorem end_coer (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) (χ₁ : ℝ)
    (hc : CoefficientAssumptions M χ₁) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ χ, 0 < χ → χ ≤ χ₁ → ∀ (φ μ σ : V) (t : L2 Ω) (m : Fin 2 → L2 Ω),
        t =ᵐ[volume.restrict Ω] (fun x => M.Θφ (h.J φ x) (h.J σ x) * h.J μ x) →
        (∀ i, m i =ᵐ[volume.restrict Ω] fun x => M.m (h.J φ x) * h.G i μ x) →
        (∫ x in Ω, h.J μ x = Fmu h M χ φ σ h.one) →
        c * ‖μ‖ ^ 2 - C * (1 + ‖φ‖ ^ 2 + ‖h.J σ‖ ^ 2) ≤ ∑ i, ⟪m i, h.G i μ⟫ + ⟪t, h.J μ⟫ := by
  obtain ⟨hA, hB, hDp, hχ₁, hmc, hnc, ⟨m₀, m₁, n₀, n₁, hm₀, hm₁, hn₀, hn₁, hmn⟩, h1, h2, h3, h4,
    hΨ, hΨ0, R₀, R₁, R₂, hR₀, hR₁, hR₂, hΘ, hlow, hAχ, hcase⟩ := hc
  have hsq : ∀ u : V, ‖u‖ ^ 2 = ‖h.J u‖ ^ 2 + (‖h.G 0 u‖ ^ 2 + ‖h.G 1 u‖ ^ 2) := by
    intro u
    have h1 := h.inner_eq u u
    simpa only [real_inner_self_eq_norm_sq, Fin.sum_univ_two] using h1
  rcases hcase with ⟨R₃, R₄, hR₃, hR₄, hq⟩ | ⟨R₅, R₆, q, hR₅, hR₆, hq0, hq4, hΘ5, hq⟩
  · obtain ⟨cp, hcp, Hp⟩ := poincare hΩ h
    set o := ‖h.J h.one‖ with ho
    set R := M.A * R₄ + χ₁ with hR
    have hR0 : 0 < R := by positivity
    refine ⟨m₀ / (1 + 3 * cp ^ 2), m₀ * (3 * cp ^ 2 * (3 * (R * o) ^ 2 * (o ^ 2 + 1))),
      by positivity, by positivity, fun χ hχ hχ1 φ μ σ t m ht hm hI => ?_⟩
    have ht0 : 0 * ‖h.J μ‖ ^ 2 ≤ ⟪t, h.J μ⟫ := end_bdm_lower (fun x => (hΘ _ _).1) ht
    have hm0 : ∀ i, m₀ * ‖h.G i μ‖ ^ 2 ≤ ⟪m i, h.G i μ⟫ := fun i =>
      end_bdm_lower (fun x => (hmn _).1) (hm i)
    obtain ⟨l, hl, hln⟩ := end_lin (S := volume.restrict Ω) (F := fun a b =>
      M.A * deriv M.Ψ a - χ * b) (R := R) (by
        have := hΨ.continuous_deriv (by norm_num)
        exact ((this.comp continuous_fst).const_mul _).sub (continuous_snd.const_mul _))
      (fun a b => by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_pos hχ, hR]
        have e1 := mul_le_mul_of_nonneg_left (hq a).2.1 hA.le
        have e2 := mul_le_mul_of_nonneg_right hχ1 (abs_nonneg b)
        have e3 : 0 ≤ M.A * R₄ * |b| := by positivity
        have e4 : 0 ≤ χ₁ * (1 + |a|) := by positivity
        linarith) (h.J h.one) (h.J φ) (h.J σ) h.one_J
    have hIl : ∫ x in Ω, h.J μ x = ⟪l, h.J h.one⟫ := by
      rw [hI, inner_toFun hl (ae_eq_refl _), Fmu]
      refine integral_congr_ae ?_
      have e0 : ∀ i, h.G i h.one =ᵐ[volume.restrict Ω] fun _ => 0 := fun i => by
        rw [h.one_G i]; exact Lp.coeFn_zero _ _ _
      filter_upwards [e0 0, e0 1] with x e1 e2
      rw [Fin.sum_univ_two, e1, e2]
      ring
    have hI2 : (∫ x in Ω, h.J μ x) ^ 2 ≤
        3 * (R * o) ^ 2 * (o ^ 2 + 1) * (1 + ‖φ‖ ^ 2 + ‖h.J σ‖ ^ 2) := by
      have e1 : |∫ x in Ω, h.J μ x| ≤ R * (o + ‖φ‖ + ‖h.J σ‖) * o := by
        rw [hIl]
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (hln.trans (mul_le_mul_of_nonneg_left ?_ hR0.le)) (norm_nonneg _))
        have := (end_le h φ).1
        linarith
      rw [← sq_abs]
      calc |∫ x in Ω, h.J μ x| ^ 2 ≤ (R * (o + ‖φ‖ + ‖h.J σ‖) * o) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) e1 2
        _ = (R * o) ^ 2 * (o + ‖φ‖ + ‖h.J σ‖) ^ 2 := by ring
        _ ≤ (R * o) ^ 2 * (3 * ((o ^ 2 + 1) * (1 + ‖φ‖ ^ 2 + ‖h.J σ‖ ^ 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have e5 : (o + ‖φ‖ + ‖h.J σ‖) ^ 2 ≤ 3 * (o ^ 2 + ‖φ‖ ^ 2 + ‖h.J σ‖ ^ 2) := by
              nlinarith [sq_nonneg (o - ‖φ‖), sq_nonneg (o - ‖h.J σ‖),
                sq_nonneg (‖φ‖ - ‖h.J σ‖)]
            have e6 : 0 ≤ o ^ 2 * (‖φ‖ ^ 2 + ‖h.J σ‖ ^ 2) := by positivity
            linarith
        _ = _ := by ring
    have hP := Hp μ
    rw [Fin.sum_univ_two] at hP
    have := end_coer_alg hm₀ (norm_nonneg _) ‖h.G 0 μ‖ ‖h.G 1 μ‖ rfl (hsq μ) hP hI2
    rw [Fin.sum_univ_two]
    linarith [hm0 0, hm0 1]
  · refine ⟨min m₀ R₅, 0, lt_min hm₀ hR₅, le_rfl, fun χ hχ hχ1 φ μ σ t m ht hm hI => ?_⟩
    have ht0 : R₅ * ‖h.J μ‖ ^ 2 ≤ ⟪t, h.J μ⟫ := end_bdm_lower (fun x => hΘ5 _ _) ht
    have hm0 : ∀ i, m₀ * ‖h.G i μ‖ ^ 2 ≤ ⟪m i, h.G i μ⟫ := fun i =>
      end_bdm_lower (fun x => (hmn _).1) (hm i)
    rw [Fin.sum_univ_two, hsq μ]
    have e1 := mul_le_mul_of_nonneg_right (min_le_left m₀ R₅) (sq_nonneg ‖h.G 0 μ‖)
    have e2 := mul_le_mul_of_nonneg_right (min_le_left m₀ R₅) (sq_nonneg ‖h.G 1 μ‖)
    have e3 := mul_le_mul_of_nonneg_right (min_le_right m₀ R₅) (sq_nonneg ‖h.J μ‖)
    linarith [hm0 0, hm0 1]

/-- Young's inequality. -/
private theorem end_young {c k y a : ℝ} (hc : 0 < c) : k * y * a ≤ c * a ^ 2 + k ^ 2 /
    (4 * c) * y ^ 2 := by
  have h : 0 ≤ (2 * c * a - k * y) ^ 2 / (4 * c) := by positivity
  have e : (2 * c * a - k * y) ^ 2 / (4 * c) =
      c * a ^ 2 + k ^ 2 / (4 * c) * y ^ 2 - k * y * a := by field_simp; ring
  linarith

/-- The final absorption. -/
private theorem end_absorb {c₁ c₂ d k₁ k₂ k₃ k₄ k₅ k₆ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hd : 0 < d)
    (h1 : 0 ≤ k₁) (h5 : 0 ≤ k₅) (h6 : 0 ≤ k₆) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ F a s v t g B X : ℝ, 0 ≤ v → 0 ≤ t → 0 ≤ B → 0 ≤ g → 1 ≤ X →
      F ≤ -(c₁ * a ^ 2) - c₂ * s ^ 2 - v - d * t + k₁ * X ^ 2 + k₂ * X * a + k₃ * (g * X) * a +
        k₄ * (g * X) * s + k₅ * (g ^ 2 * X ^ 2) + k₆ * B →
      F + c * (a ^ 2 + s ^ 2 + v + t) ≤ C * (1 + g ^ 2 + B) * X ^ 2 := by
  refine ⟨min (min (c₁ / 2) (c₂ / 2)) (min 1 d),
    k₁ + k₂ ^ 2 / (4 * (c₁ / 4)) + k₃ ^ 2 / (4 * (c₁ / 4)) + k₄ ^ 2 / (4 * (c₂ / 2)) + k₅ + k₆,
    lt_min (lt_min (by positivity) (by positivity)) (lt_min one_pos hd), by positivity,
    fun F a s v t g B X hv ht hB hg hX hF => ?_⟩
  set c := min (min (c₁ / 2) (c₂ / 2)) (min 1 d)
  have m1 : c ≤ c₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : c ≤ c₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : c ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have m4 : c ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have y1 := end_young (k := k₂) (y := X) (a := a) (by positivity : 0 < c₁ / 4)
  have y2 := end_young (k := k₃) (y := g * X) (a := a) (by positivity : 0 < c₁ / 4)
  have y3 := end_young (k := k₄) (y := g * X) (a := s) (by positivity : 0 < c₂ / 2)
  set p₂ := k₂ ^ 2 / (4 * (c₁ / 4))
  set p₃ := k₃ ^ 2 / (4 * (c₁ / 4))
  set p₄ := k₄ ^ 2 / (4 * (c₂ / 2))
  have hp₂ : 0 ≤ p₂ := by positivity
  have hp₃ : 0 ≤ p₃ := by positivity
  have hp₄ : 0 ≤ p₄ := by positivity
  have n1 := mul_le_mul_of_nonneg_right m1 (sq_nonneg a)
  have n2 := mul_le_mul_of_nonneg_right m2 (sq_nonneg s)
  have n3 := mul_le_mul_of_nonneg_right m3 hv
  have n4 := mul_le_mul_of_nonneg_right m4 ht
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX
  have q1 : 0 ≤ (k₁ + p₂) * ((g ^ 2 + B) * X ^ 2) := by positivity
  have q2 : 0 ≤ (p₃ + p₄ + k₅) * ((1 + B) * X ^ 2) := by positivity
  have q3 : 0 ≤ k₆ * ((1 + g ^ 2) * X ^ 2) := by positivity
  have q4 : k₆ * B * 1 ≤ k₆ * B * X ^ 2 := mul_le_mul_of_nonneg_left hX2 (by positivity)
  rw [mul_pow] at y2 y3
  linarith

end

section

variable [CompleteSpace V]

omit [CompleteSpace V] in
private theorem end_Fphi (h : H1 Ω V) (M : Model 2) {φ μ σ : V} {v a m : Fin 2 → L2 Ω} {l t : L2 Ω}
    (hl : l =ᵐ[volume.restrict Ω] fun x => M.Λφ (h.J φ x) (h.J σ x))
    (ht : t =ᵐ[volume.restrict Ω] fun x => M.Θφ (h.J φ x) (h.J σ x) * h.J μ x)
    (hm : ∀ i, m i =ᵐ[volume.restrict Ω] fun x => M.m (h.J φ x) * h.G i μ x)
    (ha : ∀ i, a i =ᵐ[volume.restrict Ω] fun x => h.J φ x * h.G i μ x) :
    Fphi h M φ μ σ v μ = -(∑ i, ⟪m i, h.G i μ⟫) + (⟪l, h.J μ⟫ - ⟪t, h.J μ⟫) +
      ∑ i, ⟪v i, a i⟫ := by
  refine end_split m (fun i => h.G i μ) v a l t (h.J μ) ?_
  filter_upwards [hl, ht, hm 0, hm 1, ha 0, ha 1] with x e1 e2 e3 e4 e5 e6
  simp only [Fin.sum_univ_two, e1, e2, e3, e4, e5, e6, Model.Γφ]
  ring

omit [CompleteSpace V] in
private theorem end_Fsig (h : H1 Ω V) (M : Model 2) (χ b : ℝ) {φ μ σ W : V} {v c n : Fin 2 → L2 Ω}
    {l t : L2 Ω} {β : E 2 → ℝ} {β' : Lp ℝ 2 (surfaceMeasure Ω)}
    (hβ : β' =ᵐ[surfaceMeasure Ω] β)
    (hW : ∀ i, h.G i W =ᵐ[volume.restrict Ω] fun x => M.D * h.G i σ x - χ * h.G i φ x)
    (hl : l =ᵐ[volume.restrict Ω] fun x => M.ΛS (h.J φ x) (h.J σ x))
    (ht : t =ᵐ[volume.restrict Ω] fun x => M.ΘS (h.J φ x) (h.J σ x) * h.J μ x)
    (hn : ∀ i, n i =ᵐ[volume.restrict Ω] fun x => M.n (h.J φ x) * h.G i W x)
    (hc : ∀ i, c i =ᵐ[volume.restrict Ω] fun x => h.J σ x * h.G i W x) :
    Fsig h M χ b φ μ σ v β W = -(∑ i, ⟪n i, h.G i W⟫) + (⟪t, h.J W⟫ - ⟪l, h.J W⟫) +
      ∑ i, ⟪v i, c i⟫ + b * ⟪β' - h.Tr σ, h.Tr W⟫ := by
  rw [Fsig]
  congr 1
  · refine end_split n (fun i => h.G i W) v c t l (h.J W) ?_
    filter_upwards [hl, ht, hn 0, hn 1, hc 0, hc 1, hW 0, hW 1] with x e1 e2 e3 e4 e5 e6 e7 e8
    simp only [Fin.sum_univ_two, e1, e2, e3, e4, e5, e6, e7, e8, Model.S]
    ring
  · rw [inner_toFun (ae_eq_refl _) (ae_eq_refl _), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hβ, Lp.coeFn_sub β' (h.Tr σ)] with x e1 e2
    rw [e2, Pi.sub_apply, e1]
    ring

/-- The boundary term. -/
private theorem end_bdry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {β t u : H}
    {b D χ χ₁ L k : ℝ} (hb : 0 < b) (hL : b ≤ L) (hD : 0 < D) (hχ : 0 < χ) (hχ₁ : χ ≤ χ₁)
    (hu : ‖u‖ ^ 2 ≤ k) :
    b * ⟪β - t, D • t + χ • u⟫ ≤
      -(D / 2 * (b * ‖t‖ ^ 2)) + L * ((D + χ₁) * ‖β‖ ^ 2 + (χ₁ + χ₁ ^ 2 / D) * k) := by
  have h1 : ⟪β - t, D • t + χ • u⟫ = D * ⟪β, t⟫ + χ * ⟪β, u⟫ - D * ‖t‖ ^ 2 - χ * ⟪t, u⟫ := by
    rw [inner_sub_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have h2 : ⟪β, t⟫ ≤ ‖t‖ ^ 2 / 4 + ‖β‖ ^ 2 := (real_inner_le_norm _ _).trans (by
    nlinarith [sq_nonneg (‖t‖ / 2 - ‖β‖)])
  have h3 : ⟪β, u⟫ ≤ ‖β‖ ^ 2 + ‖u‖ ^ 2 := (real_inner_le_norm _ _).trans (by
    nlinarith [sq_nonneg (‖β‖ - ‖u‖), sq_nonneg ‖β‖, sq_nonneg ‖u‖])
  have h4 : -(χ * ⟪t, u⟫) ≤ D / 4 * ‖t‖ ^ 2 + χ₁ ^ 2 / D * ‖u‖ ^ 2 := by
    have e1 : -⟪t, u⟫ ≤ ‖t‖ * ‖u‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have e2 := mul_le_mul_of_nonneg_left e1 hχ.le
    have e3 : χ * (‖t‖ * ‖u‖) ≤ χ₁ * (‖t‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_right hχ₁ (by positivity)
    have e4 := end_young (k := χ₁) (y := ‖u‖) (a := ‖t‖) (by positivity : 0 < D / 4)
    have e5 : χ₁ ^ 2 / (4 * (D / 4)) = χ₁ ^ 2 / D := by congr 1; ring
    rw [e5] at e4
    linarith
  have hχ₀ : 0 < χ₁ := hχ.trans_le hχ₁
  have h5 : χ * ⟪β, u⟫ ≤ χ₁ * (‖β‖ ^ 2 + ‖u‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left h3 hχ.le).trans
      (mul_le_mul_of_nonneg_right hχ₁ (by positivity))
  have h6 := mul_le_mul_of_nonneg_left h2 hD.le
  have h7 : ⟪β - t, D • t + χ • u⟫ ≤
      -(D / 2 * ‖t‖ ^ 2) + ((D + χ₁) * ‖β‖ ^ 2 + (χ₁ + χ₁ ^ 2 / D) * k) := by
    have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ χ₁ + χ₁ ^ 2 / D)
    rw [h1]
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hb.le
  have h9 : 0 ≤ (D + χ₁) * ‖β‖ ^ 2 + (χ₁ + χ₁ ^ 2 / D) * k := by
    have := (sq_nonneg _).trans hu
    positivity
  have h10 := mul_le_mul_of_nonneg_right hL h9
  linarith

/-- The dissipation in `σ`. -/
private theorem end_diss_alg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D χ χ₁ : ℝ}
    (hχ : 0 < χ) (hχ₁ : χ ≤ χ₁) (x y : H) :
    D ^ 2 / 2 * ‖x‖ ^ 2 - χ₁ ^ 2 * ‖y‖ ^ 2 ≤ ‖D • x - χ • y‖ ^ 2 := by
  have h1 : ‖D • x‖ ≤ ‖D • x - χ • y‖ + ‖χ • y‖ := by
    simpa using norm_add_le (D • x - χ • y) (χ • y)
  have h2 : ‖D • x‖ ^ 2 = D ^ 2 * ‖x‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h3 : ‖χ • y‖ ^ 2 ≤ χ₁ ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hχ.le hχ₁ 2) (sq_nonneg _)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖D • x - χ • y‖ - ‖χ • y‖)]

end

section

variable [CompleteSpace V]

omit [CompleteSpace V] in
/-- The test function of the equation for `σ`. -/
private theorem end_test (h : H1 Ω V) (D χ : ℝ) (φ σ : V) (i : Fin 2) :
    h.G i (D • σ + χ • (h.one - φ)) = D • h.G i σ - χ • h.G i φ := by
  rw [map_add, map_smul, map_smul, map_sub, h.one_G, zero_sub, smul_neg, sub_eq_add_neg]

omit [CompleteSpace V] in
private theorem end_test_ae (h : H1 Ω V) (D χ : ℝ) (φ σ : V) (i : Fin 2) :
    h.G i (D • σ + χ • (h.one - φ)) =ᵐ[volume.restrict Ω]
      fun x => D * h.G i σ x - χ * h.G i φ x := by
  rw [end_test]
  filter_upwards [Lp.coeFn_sub (D • h.G i σ) (χ • h.G i φ), Lp.coeFn_smul D (h.G i σ),
    Lp.coeFn_smul χ (h.G i φ)] with x e1 e2 e3
  rw [e1, Pi.sub_apply, e2, e3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

omit [CompleteSpace V] in
/-- The size of `D σ + χ (1 - φ)` under a linear map. -/
private theorem end_test_J (h : H1 Ω V) {D χ χ₁ X : ℝ} {φ σ : V} (hD : 0 < D) (hχ : 0 < χ)
    (hχ₁ : χ ≤ χ₁) (hX : 1 ≤ X) (hφ : ‖φ‖ ≤ X) (hσ : ‖h.J σ‖ ≤ X) :
    ‖h.J (D • σ + χ • (h.one - φ))‖ ≤ (D + χ₁ * (‖h.one‖ + 1)) * X := by
  have e : h.J (D • σ + χ • (h.one - φ)) = D • h.J σ + χ • h.J (h.one - φ) := by
    rw [map_add, map_smul, map_smul]
  have h1 : ‖h.one - φ‖ ≤ (‖h.one‖ + 1) * X := by
    have := norm_sub_le h.one φ
    nlinarith [norm_nonneg h.one, mul_le_mul_of_nonneg_left hX (norm_nonneg h.one)]
  have h0 : 0 < χ₁ := hχ.trans_le hχ₁
  calc ‖h.J (D • σ + χ • (h.one - φ))‖ ≤ ‖D • h.J σ‖ + ‖χ • h.J (h.one - φ)‖ := by
        rw [e]; exact norm_add_le _ _
    _ = D * ‖h.J σ‖ + χ * ‖h.J (h.one - φ)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hD, abs_of_pos hχ]
    _ ≤ D * X + χ₁ * ((‖h.one‖ + 1) * X) :=
        add_le_add (mul_le_mul_of_nonneg_left hσ hD.le)
          (mul_le_mul hχ₁ ((end_le h _).1.trans h1) (norm_nonneg _) h0.le)
    _ = _ := by ring

private theorem end_scale {p s X : ℝ} (hX0 : 0 ≤ X) (hX : X ^ 2 = 1 + p ^ 2 + s ^ 2) :
    1 ≤ X ∧ p ≤ X ∧ s ≤ X :=
  ⟨(abs_le_of_sq_le_sq' (by linarith [sq_nonneg p, sq_nonneg s]) hX0).2,
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg s]) hX0).2,
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg p]) hX0).2⟩

/-- The bound from below of the dissipation in `σ`. -/
private theorem end_diss_sum {n₀ D χ₁ X s s₀ s₁ s₂ p p₀ p₁ p₂ i₀ i₁ : ℝ} (hn : 0 ≤ n₀)
    (hs : s ^ 2 = s₀ ^ 2 + (s₁ ^ 2 + s₂ ^ 2)) (hp : p ^ 2 = p₀ ^ 2 + (p₁ ^ 2 + p₂ ^ 2))
    (hX : X ^ 2 = 1 + p ^ 2 + s₀ ^ 2)
    (h0 : n₀ * (D ^ 2 / 2 * s₁ ^ 2 - χ₁ ^ 2 * p₁ ^ 2) ≤ i₀)
    (h1 : n₀ * (D ^ 2 / 2 * s₂ ^ 2 - χ₁ ^ 2 * p₂ ^ 2) ≤ i₁) :
    n₀ * (D ^ 2 / 2) * s ^ 2 - n₀ * (D ^ 2 / 2 + χ₁ ^ 2) * X ^ 2 ≤ i₀ + i₁ := by
  have e4 : p₁ ^ 2 + p₂ ^ 2 ≤ X ^ 2 := by linarith [sq_nonneg p₀, sq_nonneg s₀]
  have e5 : s₀ ^ 2 ≤ X ^ 2 := by linarith [sq_nonneg p]
  have e6 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ n₀ * χ₁ ^ 2)
  have e7 := mul_le_mul_of_nonneg_left e5 (by positivity : 0 ≤ n₀ * (D ^ 2 / 2))
  rw [hs]
  linarith

/-- Collecting the bounds of all terms. -/
private theorem end_collect {F c₁ C₁ n₀ D χ₁ R R₀ w C₂ C₃ Cp L k a s v t g B X p : ℝ}
    {im it il2 in2 it2 il3 q₁ q₂ q₃ bd P : ℝ}
    (hg : 0 ≤ g) (hX : 1 ≤ X) (ha : 0 ≤ a) (hs : 0 ≤ s) (hD : 0 < D) (hC₂ : 0 ≤ C₂)
    (hCp : 0 ≤ Cp) (hL : 0 ≤ L) (hφ : p ≤ X)
    (hF : F = -im + (il2 - it) + (-in2 + (it2 - il3)) +
      (-q₁ - D / 2 * q₂ - v + q₃) + bd)
    (h1 : c₁ * a ^ 2 - C₁ * X ^ 2 ≤ im + it) (h2 : |il2| ≤ R * X * a)
    (h3 : n₀ * (D ^ 2 / 2) * s ^ 2 - n₀ * (D ^ 2 / 2 + χ₁ ^ 2) * X ^ 2 ≤ in2)
    (h4 : |it2| ≤ R₀ * a * (w * X)) (h5 : |il3| ≤ R * X * (w * X))
    (h6 : |q₁| ≤ g * (C₂ * p * a)) (h7 : |q₂| ≤ g * (C₃ * X * s))
    (h8 : |q₃| ≤ g * P) (h9 : P ≤ Cp * (L * g + (a + χ₁ * s) * p)) (hχ : 0 ≤ χ₁)
    (h10 : bd ≤ -(D / 2 * t) + L * ((D + χ₁) * B + (χ₁ + χ₁ ^ 2 / D) * (k * X ^ 2))) :
    F ≤ -(c₁ * a ^ 2) - n₀ * (D ^ 2 / 2) * s ^ 2 - v - D / 2 * t +
      (C₁ + n₀ * (D ^ 2 / 2 + χ₁ ^ 2) + R * w + L * (χ₁ + χ₁ ^ 2 / D) * k) * X ^ 2 +
      (R + R₀ * w) * X * a + (C₂ + Cp) * (g * X) * a + (D / 2 * C₃ + Cp * χ₁) * (g * X) * s +
      Cp * L * (g ^ 2 * X ^ 2) + L * (D + χ₁) * B := by
  have e2 := (le_abs_self _).trans h2
  have e4 := (le_abs_self _).trans h4
  have e5 := (neg_le_abs _).trans h5
  have e6 := (neg_le_abs _).trans h6
  have e7 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h7) (by positivity : 0 ≤ D / 2)
  have e8 := ((le_abs_self _).trans h8).trans (mul_le_mul_of_nonneg_left h9 hg)
  have e9 : g * (C₂ * p * a) ≤ g * (C₂ * X * a) := by gcongr
  have e10 : g * (Cp * (L * g + (a + χ₁ * s) * p)) ≤ g * (Cp * (L * g + (a + χ₁ * s) * X)) := by
    gcongr
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX
  have e11 : Cp * L * g ^ 2 * 1 ≤ Cp * L * g ^ 2 * X ^ 2 :=
    mul_le_mul_of_nonneg_left hX2 (by positivity)
  rw [hF]
  linarith

set_option maxHeartbeats 1000000 in
-- The proof combines about twenty terms with many hypotheses in one context.
/-- The dissipation inequality of the energy, at a fixed time. -/
private theorem energy_diss (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) (χ₁ L : ℝ)
    (hc : CoefficientAssumptions M χ₁) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ K χ b, Par M χ₁ L K χ b → ∀ (γ β : E 2 → ℝ) (φ μ σ p : V) (v : Fin 2 → L2 Ω)
        (gφ gμ gσ : Fin 2 → V), Reg2 h φ gφ → Reg2 h μ gμ → Reg2 h σ gσ →
        MemLp γ 2 (volume.restrict Ω) → (∫ x in Ω, γ x = 0) → ((∀ x, γ x = 0) ∨ 1 / K ≤ L) →
        MemLp β 2 (surfaceMeasure Ω) → Darcy h K χ γ φ μ σ p v →
        (∫ x in Ω, h.J μ x = Fmu h M χ φ σ h.one) →
        Fphi h M φ μ σ v μ + Fsig h M χ b φ μ σ v β (M.D • σ + χ • (h.one - φ)) +
          c * (‖μ‖ ^ 2 + ‖σ‖ ^ 2 + 1 / K * ∑ i, ‖v i‖ ^ 2 + b * ‖h.Tr σ‖ ^ 2) ≤
        C * (1 + ∫ x in Ω, γ x ^ 2 + ∫ x, β x ^ 2 ∂(surfaceMeasure Ω)) *
          (1 + ‖φ‖ ^ 2 + ‖h.J σ‖ ^ 2) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, Hcoer⟩ := end_coer hΩ h M χ₁ hc
  obtain ⟨hA, hB, hD, hχ₁, hmc, hnc, ⟨m₀, m₁, n₀, n₁, hm₀, hm₁, hn₀, hn₁, hmn⟩, k1, k2, k3, k4,
    hΨ, hΨ0, R₀, R₁, R₂, hR₀, hR₁, hR₂, hΘ, -, -, -⟩ := hc
  obtain ⟨C₂, hC₂, H₂⟩ := end_mul hΩ h
  obtain ⟨C₃, hC₃, H₃⟩ := end_sq hΩ h
  obtain ⟨Cp, hCp, Hp⟩ := end_pressure hΩ h
  obtain ⟨fin1, fin2, hop, hmeas⟩ := finite_measures hΩ
  set o := ‖h.J h.one‖ with ho
  set R := R₀ * (o + 2) with hR
  set w := M.D + χ₁ * (‖h.one‖ + 1) with hw
  set k := (‖h.Tr‖ * (‖h.one‖ + 1)) ^ 2 with hk
  have hw0 : 0 ≤ w := by positivity
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨c, C, hc0, hC0, Habs⟩ := end_absorb (c₁ := c₁) (c₂ := n₀ * (M.D ^ 2 / 2))
    (d := M.D / 2)
    (k₁ := C₁ + n₀ * (M.D ^ 2 / 2 + χ₁ ^ 2) + R * w + |L| * (χ₁ + χ₁ ^ 2 / M.D) * k)
    (k₂ := R + R₀ * w) (k₃ := C₂ + Cp) (k₄ := M.D / 2 * C₃ + Cp * χ₁) (k₅ := Cp * |L|)
    (k₆ := |L| * (M.D + χ₁)) hc₁ (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity)
  set A := (volume.restrict Ω).real univ with hA'
  have hApos : 0 < A := by
    have h1 : volume Ω ≠ 0 := (hop.measure_pos volume hΩ.1.1).ne'
    have h2 : (volume.restrict Ω) univ ≠ 0 := by rwa [Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos h2 (measure_ne_top _ _)
  refine ⟨c, C * (1 + 1 / A), hc0, by positivity, ?_⟩
  intro K χ b hP γ β φ μ σ p v gφ gμ gσ hgφ hgμ hgσ hγ hγ0 hγK hβ hDa hmean
  obtain ⟨hχ, hχ1, hb, hbL, hK, hKL, -⟩ := hP
  obtain ⟨f, hf, hfv, hpe, hve⟩ := end_darcy hK hγ hDa
  set γ' := hγ.toLp γ with hγ'
  set β' := hβ.toLp β with hβ'
  set W := M.D • σ + χ • (h.one - φ) with hWdef
  -- the elements of `L²(Ω)`
  obtain ⟨l₁, hl₁, hl₁n⟩ := end_lin k1 (fun a b => (hΘ a b).2.2.2.1) (h.J h.one) (h.J φ) (h.J σ)
    h.one_J
  obtain ⟨l₂, hl₂, hl₂n⟩ := end_lin k3 (fun a b => (hΘ a b).2.2.2.2) (h.J h.one) (h.J φ) (h.J σ)
    h.one_J
  have hpair := (Lp.aestronglyMeasurable (h.J φ)).prodMk (Lp.aestronglyMeasurable (h.J σ))
  obtain ⟨t₁, ht₁, -⟩ := end_bdm (k2.comp_aestronglyMeasurable hpair)
    (fun x => (hΘ _ _).2.1) (h.J μ)
  obtain ⟨t₂, ht₂, ht₂n⟩ := end_bdm (k4.comp_aestronglyMeasurable hpair)
    (fun x => (hΘ _ _).2.2.1) (h.J μ)
  choose m hm _ using fun i => end_bdm (R := m₁)
    (hmc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (h.J φ)))
    (fun x => abs_le.2 ⟨by linarith [(hmn (h.J φ x)).1], (hmn (h.J φ x)).2.1⟩) (h.G i μ)
  choose n hn _ using fun i => end_bdm (R := n₁)
    (hnc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (h.J φ)))
    (fun x => abs_le.2 ⟨by linarith [(hmn (h.J φ x)).2.2.1], (hmn (h.J φ x)).2.2.2⟩) (h.G i W)
  choose a ha _ using fun i => H₂ φ (gμ i)
  choose cσ hcσ _ using fun i => H₂ σ (M.D • gσ i - χ • gφ i)
  have ha' : ∀ i, a i =ᵐ[volume.restrict Ω] fun x => h.J φ x * h.G i μ x := fun i => by
    have := ha i; rwa [hgμ i] at this
  have hWi : ∀ i, h.J (M.D • gσ i - χ • gφ i) = h.G i W := fun i => by
    rw [hWdef, end_test, map_sub, map_smul, map_smul, hgσ i, hgφ i]
  have hcσ' : ∀ i, cσ i =ᵐ[volume.restrict Ω] fun x => h.J σ x * h.G i W x := fun i => by
    have := hcσ i; rwa [hWi i] at this
  have hcσ'' : ∀ i, cσ i =ᵐ[volume.restrict Ω]
      fun x => h.J σ x * (M.D * h.G i σ x - χ * h.G i φ x) := fun i => by
    filter_upwards [hcσ' i, end_test_ae h M.D χ φ σ i] with x e1 e2
    rw [e1, hWdef, e2]
  obtain ⟨w₁, w₂, hw₁, hw₂, hconv⟩ := end_conv hΩ h hgφ hgμ hgσ hf hfv hve ha' hcσ''
  have eφ := end_Fphi (v := v) h M hl₁ ht₁ hm ha'
  have eσ := end_Fsig (v := v) h M χ b hβ.coeFn_toLp (end_test_ae h M.D χ φ σ) hl₂ ht₂ hn hcσ'
  -- the scale
  set X := √(1 + ‖φ‖ ^ 2 + ‖h.J σ‖ ^ 2) with hXdef
  have hXsq : X ^ 2 = 1 + ‖φ‖ ^ 2 + ‖h.J σ‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  obtain ⟨hX1, hφX, hσX⟩ := end_scale hX0 hXsq
  have hlin : ∀ l : L2 Ω, ‖l‖ ≤ R₀ * (‖h.J h.one‖ + ‖h.J φ‖ + ‖h.J σ‖) → ‖l‖ ≤ R * X := by
    intro l hl
    refine hl.trans ?_
    rw [hR, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hR₀.le
    have e1 := (end_le h φ).1
    have e2 : o * 1 ≤ o * X := mul_le_mul_of_nonneg_left hX1 (norm_nonneg _)
    linarith
  have hJW : ‖h.J W‖ ≤ w * X := end_test_J h hD hχ hχ1 hX1 hφX hσX
  have hJμ : ‖h.J μ‖ ≤ ‖μ‖ := (end_le h μ).1
  have b1 := Hcoer χ hχ hχ1 φ μ σ t₁ m ht₁ hm hmean
  rw [← hXsq] at b1
  have b2 : |⟪l₁, h.J μ⟫| ≤ R * X * ‖μ‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hlin _ hl₁n) hJμ (norm_nonneg _) (by positivity))
  have b3 : n₀ * (M.D ^ 2 / 2) * ‖σ‖ ^ 2 - n₀ * (M.D ^ 2 / 2 + χ₁ ^ 2) * X ^ 2 ≤
      ∑ i, ⟪n i, h.G i W⟫ := by
    have e1 : ∀ i, n₀ * (M.D ^ 2 / 2 * ‖h.G i σ‖ ^ 2 - χ₁ ^ 2 * ‖h.G i φ‖ ^ 2) ≤
        ⟪n i, h.G i W⟫ := fun i => by
      refine le_trans ?_ (end_bdm_lower (fun x => (hmn (h.J φ x)).2.2.1) (hn i))
      refine mul_le_mul_of_nonneg_left ?_ hn₀.le
      rw [hWdef, end_test]
      exact end_diss_alg hχ hχ1 _ _
    have e2 := h.inner_eq σ σ
    have e3 := h.inner_eq φ φ
    simp only [real_inner_self_eq_norm_sq, Fin.sum_univ_two] at e2 e3
    rw [Fin.sum_univ_two]
    exact end_diss_sum hn₀.le e2 e3 hXsq (e1 0) (e1 1)
  have b4 : |⟪t₂, h.J W⟫| ≤ R₀ * ‖μ‖ * (w * X) := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (ht₂n.trans (mul_le_mul_of_nonneg_left hJμ hR₀.le)) hJW (norm_nonneg _)
      (by positivity))
  have b5 : |⟪l₂, h.J W⟫| ≤ R * X * (w * X) := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hlin _ hl₂n) hJW (norm_nonneg _) (by positivity))
  have b6 : |⟪γ', h.J w₁⟫| ≤ ‖γ'‖ * (C₂ * ‖φ‖ * ‖μ‖) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    obtain ⟨z, hz, hzn⟩ := H₂ φ μ
    have : h.J w₁ = z := Lp.ext (hw₁.trans hz.symm)
    rwa [this]
  have b7 : |⟪γ', h.J w₂⟫| ≤ ‖γ'‖ * (C₃ * X * ‖σ‖) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (H₃ σ _ hw₂).trans ?_
    gcongr
  have b8 : |⟪γ', h.J p⟫| ≤ ‖γ'‖ * ‖h.J p‖ := abs_real_inner_le_norm _ _
  have hγL : 1 / K * ‖γ'‖ ≤ |L| * ‖γ'‖ := by
    rcases hγK with h0 | h0
    · have : γ' = 0 := by
        rw [hγ']
        refine Lp.ext (hγ.coeFn_toLp.trans ?_)
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
        rw [hx, h0 x]; rfl
      rw [this, norm_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (h0.trans (le_abs_self _)) (norm_nonneg _)
  have b9 : ‖h.J p‖ ≤ Cp * (|L| * ‖γ'‖ + (‖μ‖ + χ₁ * ‖σ‖) * ‖φ‖) := by
    refine (Hp χ (1 / K) γ' φ μ σ p f (by positivity) hDa.2.1 hf hpe).trans
      (mul_le_mul_of_nonneg_left (add_le_add hγL ?_) hCp)
    rw [abs_of_pos hχ]
    gcongr
  have hTrW : h.Tr W = M.D • h.Tr σ + χ • h.Tr (h.one - φ) := by
    rw [hWdef, map_add, map_smul, map_smul]
  have hu : ‖h.Tr (h.one - φ)‖ ^ 2 ≤ k * X ^ 2 := by
    rw [hk, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((h.Tr.le_opNorm _).trans ?_) 2
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have e1 := norm_sub_le h.one φ
    have e2 : ‖h.one‖ * 1 ≤ ‖h.one‖ * X := mul_le_mul_of_nonneg_left hX1 (norm_nonneg _)
    linarith
  have b10 := end_bdry (β := β') (t := h.Tr σ) hb (hbL.trans (le_abs_self L)) hD hχ hχ1 hu
  rw [← hTrW] at b10
  have hF : Fphi h M φ μ σ v μ + Fsig h M χ b φ μ σ v β W =
      -(∑ i, ⟪m i, h.G i μ⟫) + (⟪l₁, h.J μ⟫ - ⟪t₁, h.J μ⟫) +
      (-(∑ i, ⟪n i, h.G i W⟫) + (⟪t₂, h.J W⟫ - ⟪l₂, h.J W⟫)) +
      (-⟪γ', h.J w₁⟫ - M.D / 2 * ⟪γ', h.J w₂⟫ - 1 / K * ∑ i, ‖v i‖ ^ 2 + ⟪γ', h.J p⟫) +
      b * ⟪β' - h.Tr σ, h.Tr W⟫ := by
    rw [eφ, eσ, ← hconv]
    ring
  have hcol := end_collect (norm_nonneg γ') hX1 (norm_nonneg μ) (norm_nonneg σ) hD hC₂ hCp
    (abs_nonneg L) hφX hF b1 b2 b3 b4 b5 b6 b7 b8 b9 hχ₁.le b10
  have hfin := Habs _ ‖μ‖ ‖σ‖ (1 / K * ∑ i, ‖v i‖ ^ 2) (b * ‖h.Tr σ‖ ^ 2) ‖γ'‖ (‖β'‖ ^ 2) X
    (by positivity) (by positivity) (by positivity) (norm_nonneg _) hX1 hcol
  refine hfin.trans ?_
  rw [hXsq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hγs : ‖γ'‖ ^ 2 = ∫ x in Ω, γ x ^ 2 := lp_norm_sq hγ.coeFn_toLp
  have hβs : ‖β'‖ ^ 2 = ∫ x, β x ^ 2 ∂(surfaceMeasure Ω) := lp_norm_sq hβ.coeFn_toLp
  have hint : ∫ x in Ω, (γ x ^ 2 + ∫ x, β x ^ 2 ∂(surfaceMeasure Ω)) =
      ‖γ'‖ ^ 2 + A * ‖β'‖ ^ 2 := by
    rw [integral_add hγ.integrable_sq (integrable_const _), integral_const, ← hγs, ← hβs,
      smul_eq_mul]
  rw [hint, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have e1 : (1 + 1 / A) * (1 + (‖γ'‖ ^ 2 + A * ‖β'‖ ^ 2)) = 1 + ‖γ'‖ ^ 2 + ‖β'‖ ^ 2 +
      (A * ‖β'‖ ^ 2 + 1 / A * (1 + ‖γ'‖ ^ 2)) := by
    field_simp
    ring
  rw [e1]
  have : 0 ≤ A * ‖β'‖ ^ 2 + 1 / A * (1 + ‖γ'‖ ^ 2) := by positivity
  linarith

end

/-! ### The energy -/

section

/-- The integral of a `C¹` function of a finite combination of bounded functions is `C¹`. -/
private theorem enl_nl {α κ : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [Fintype κ]
    (W : κ → α → ℝ) (hWm : ∀ k, AEStronglyMeasurable (W k) μ)
    (hWb : ∀ k, ∃ R : ℝ, ∀ᵐ x ∂μ, |W k x| ≤ R) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 1 Ψ) :
    ∃ N' : (κ → ℝ) → (κ → ℝ) →L[ℝ] ℝ, Continuous N' ∧
      (∀ a, HasFDerivAt (fun a : κ → ℝ => ∫ x, Ψ (∑ k, a k * W k x) ∂μ) (N' a) a) ∧
      ∀ a b, N' a b = ∫ x, deriv Ψ (∑ k, a k * W k x) * (∑ k, b k * W k x) ∂μ := by
  classical
  choose R hR using hWb
  have hR' : ∀ᵐ x ∂μ, ∀ k, |W k x| ≤ R k := ae_all_iff.2 hR
  have hdc : Continuous (deriv Ψ) := hΨ.continuous_deriv le_rfl
  have hdd : Differentiable ℝ Ψ := hΨ.differentiable one_ne_zero
  let Lx : α → (κ → ℝ) →L[ℝ] ℝ := fun x => ∑ k, W k x • ContinuousLinearMap.proj k
  have hLx : ∀ x a, Lx x a = ∑ k, a k * W k x := by
    intro x a
    simp [Lx, mul_comm]
  have hLm : AEStronglyMeasurable Lx μ := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    exact (hWm k).smul aestronglyMeasurable_const
  let F' : (κ → ℝ) → α → (κ → ℝ) →L[ℝ] ℝ := fun a x => deriv Ψ (Lx x a) • Lx x
  have hsm : ∀ a, AEStronglyMeasurable (fun x => Lx x a) μ := by
    intro a
    simp only [hLx]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hWm k).const_mul _
  have hF'm : ∀ a, AEStronglyMeasurable (F' a) μ := fun a =>
    (hdc.comp_aestronglyMeasurable (hsm a)).smul hLm
  have key : ∀ a₀ : κ → ℝ, ∃ P : ℝ, ∀ᵐ x ∂μ, ∀ a ∈ Metric.ball a₀ 1,
      ‖F' a x‖ ≤ P ∧ ‖Ψ (Lx x a)‖ ≤ P := by
    intro a₀
    let S : ℝ := ∑ k, (|a₀ k| + 1) * R k
    obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-S) S) hdc.continuousOn
    obtain ⟨P₂, hP₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-S) S) hΨ.continuous.continuousOn
    refine ⟨max (|P| * ∑ k, R k * ‖(ContinuousLinearMap.proj k : (κ → ℝ) →L[ℝ] ℝ)‖) P₂, ?_⟩
    filter_upwards [hR'] with x hx a ha
    have hS : Lx x a ∈ Icc (-S) S := by
      refine abs_le.1 ?_
      rw [hLx]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      have h1 : |a k| ≤ |a₀ k| + 1 := by
        have h2 : dist (a k) (a₀ k) < 1 := (dist_le_pi_dist a a₀ k).trans_lt ha
        rw [Real.dist_eq] at h2
        have h3 := abs_sub_abs_le_abs_sub (a k) (a₀ k)
        linarith
      exact mul_le_mul h1 (hx k) (abs_nonneg _) (by positivity)
    refine ⟨le_max_of_le_left ?_, le_max_of_le_right (hP₂ _ hS)⟩
    simp only [F', norm_smul]
    refine mul_le_mul ((hP _ hS).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hx k) (norm_nonneg _)
  refine ⟨fun a => ∫ x, F' a x ∂μ, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun a₀ => ?_
    obtain ⟨P, hP⟩ := key a₀
    refine continuousAt_of_dominated (bound := fun _ => P) (Eventually.of_forall hF'm) ?_
      (integrable_const _) ?_
    · filter_upwards [Metric.ball_mem_nhds a₀ one_pos] with a ha
      filter_upwards [hP] with x hx using (hx a ha).1
    · refine Eventually.of_forall fun x => Continuous.continuousAt ?_
      exact (hdc.comp (Lx x).continuous).smul continuous_const
  · intro a₀
    obtain ⟨P, hP⟩ := key a₀
    simp only [← hLx]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => P)
      (Metric.ball_mem_nhds a₀ one_pos)
      (Eventually.of_forall fun a => hΨ.continuous.comp_aestronglyMeasurable (hsm a)) ?_
      (hF'm a₀) ?_ (integrable_const _) ?_
    · refine Integrable.of_bound (hΨ.continuous.comp_aestronglyMeasurable (hsm a₀)) P ?_
      filter_upwards [hP] with x hx using (hx a₀ (Metric.mem_ball_self one_pos)).2
    · filter_upwards [hP] with x hx a ha using (hx a ha).1
    · refine Eventually.of_forall fun x a _ => ?_
      exact (hdd _).hasDerivAt.comp_hasFDerivAt a (Lx x).hasFDerivAt
  · intro a b
    obtain ⟨P, hP⟩ := key a
    have hi : Integrable (F' a) μ := by
      refine Integrable.of_bound (hF'm a) P ?_
      filter_upwards [hP] with x hx using (hx a (Metric.mem_ball_self one_pos)).1
    rw [ContinuousLinearMap.integral_apply hi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [F', hLx]

/-- Polynomial growth of the potential. -/
private theorem enl_growth {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ) {R : ℝ} (hR : 0 ≤ R)
    (h2 : ∀ t, |deriv (deriv Ψ) t| ≤ R * (2 + t ^ 4)) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ t, Ψ t ≤ P * (1 + t ^ 6) := by
  have hd1 : ContDiff ℝ 1 (deriv Ψ) := ContDiff.deriv'
    (by rwa [one_add_one_eq_two])
  have hd : Differentiable ℝ Ψ := hΨ.differentiable (by norm_num)
  have hdd : Differentiable ℝ (deriv Ψ) := hd1.differentiable one_ne_zero
  have h1 : ∀ t, |deriv Ψ t| ≤ |deriv Ψ 0| + R * (2 + t ^ 4) * |t| := by
    intro t
    have h := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_deriv_le
      (f := deriv Ψ) (C := R * (2 + t ^ 4)) (x := 0) (y := t) (fun s _ => hdd s)
      (fun s hs => (h2 s).trans (by
        have hs' : |s| ≤ |t| := abs_le.2 hs
        have : s ^ 4 ≤ t ^ 4 := by
          rw [← (show Even 4 by decide).pow_abs s, ← (show Even 4 by decide).pow_abs t]
          exact pow_le_pow_left₀ (abs_nonneg _) hs' 4
        gcongr))
      ⟨by simp, abs_nonneg _⟩ ⟨neg_abs_le t, le_abs_self t⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
    have h3 := abs_sub_abs_le_abs_sub (deriv Ψ t) (deriv Ψ 0)
    linarith
  have h0 : ∀ t, |Ψ t| ≤ |Ψ 0| + (|deriv Ψ 0| + R * (2 + t ^ 4) * |t|) * |t| := by
    intro t
    have h := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_deriv_le
      (f := Ψ) (C := |deriv Ψ 0| + R * (2 + t ^ 4) * |t|) (x := 0) (y := t) (fun s _ => hd s)
      (fun s hs => (h1 s).trans (by
        have hs' : |s| ≤ |t| := abs_le.2 hs
        have : s ^ 4 ≤ t ^ 4 := by
          rw [← (show Even 4 by decide).pow_abs s, ← (show Even 4 by decide).pow_abs t]
          exact pow_le_pow_left₀ (abs_nonneg _) hs' 4
        gcongr))
      ⟨by simp, abs_nonneg _⟩ ⟨neg_abs_le t, le_abs_self t⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
    have h3 := abs_sub_abs_le_abs_sub (Ψ t) (Ψ 0)
    linarith
  refine ⟨|Ψ 0| + |deriv Ψ 0| + 3 * R, by positivity, fun t => ?_⟩
  have e1 : |t| ≤ 1 + t ^ 6 := by
    have : |t| ^ 6 = t ^ 6 := (show Even 6 by decide).pow_abs t
    rw [← this]
    rcases le_total |t| 1 with h | h
    · nlinarith [pow_nonneg (abs_nonneg t) 6]
    · have := pow_le_pow_right₀ h (show 1 ≤ 6 by norm_num)
      rw [pow_one] at this
      linarith
  have e2 : t ^ 2 ≤ 1 + t ^ 6 := by
    have h : 0 ≤ (t ^ 2 - 1) ^ 2 * (t ^ 2 + 2) := by positivity
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have e3 : R * (2 + t ^ 4) * |t| * |t| = R * (2 * t ^ 2 + t ^ 6) := by
    rw [mul_assoc, abs_mul_abs_self]
    ring
  have e4 : R * (2 * t ^ 2 + t ^ 6) ≤ 3 * R * (1 + t ^ 6) := by nlinarith
  have e5 : |deriv Ψ 0| * |t| ≤ |deriv Ψ 0| * (1 + t ^ 6) := by gcongr
  have e6 : |Ψ 0| ≤ |Ψ 0| * (1 + t ^ 6) :=
    le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [sq_nonneg (t ^ 3)])
  have := h0 t
  have e7 := le_abs_self (Ψ t)
  nlinarith

end

section

variable [CompleteSpace V]

omit [CompleteSpace V] in
private theorem enl_norm (h : H1 Ω V) (u : V) : ‖u‖ ^ 2 = ‖h.J u‖ ^ 2 + ∑ i, ‖h.G i u‖ ^ 2 := by
  have := h.inner_eq u u
  simpa only [real_inner_self_eq_norm_sq] using this

private theorem enl_pair {μ : Measure (E 2)} (y z : Lp ℝ 2 μ) : ⟪y, z⟫ = ∫ x, y x * z x ∂μ :=
  NeumannToolkit.inner_toFun
    (Filter.EventuallyEq.refl _ _) (Filter.EventuallyEq.refl _ _)

private theorem enl_sq {μ : Measure (E 2)} (y : Lp ℝ 2 μ) : ‖y‖ ^ 2 = ∫ x, y x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, enl_pair]
  simp only [pow_two]

/-- The growth of the potential under the assumptions on the coefficients. -/
private theorem enl_pot (M : Model 2) {χ : ℝ} (hc : CoefficientAssumptions M χ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ t, M.Ψ t ≤ P * (1 + t ^ 6) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hΨ, -, R₀, R₁, R₂, -, -, -, -, -, -, hcase⟩ := hc
  rcases hcase with ⟨R₃, R₄, hR₃, hR₄, hb⟩ | ⟨R₅, R₆, q, -, hR₆, hq0, hq, -, hb⟩
  · refine enl_growth hΨ hR₄.le fun t => (hb t).2.2.trans ?_
    have : 0 ≤ t ^ 4 := by positivity
    nlinarith
  · refine enl_growth hΨ hR₆.le fun t => (hb t).trans ?_
    have h1 : |t| ^ q ≤ 1 + t ^ 4 := by
      rcases le_total |t| 1 with h | h
      · have := Real.rpow_le_one (abs_nonneg t) h hq0
        have h4 : 0 ≤ t ^ 4 := by positivity
        linarith
      · have h2 := Real.rpow_le_rpow_of_exponent_le h hq.le
        have h3 : |t| ^ (4 : ℝ) = t ^ 4 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact (show Even 4 by decide).pow_abs t
        linarith
    nlinarith

omit [CompleteSpace V] in
/-- The parts of the energy are integrable. -/
private theorem enl_int (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) {χ₁ : ℝ}
    (hc : CoefficientAssumptions M χ₁) (φ : V) :
    Integrable (fun x => h.J φ x ^ 6) (volume.restrict Ω) ∧
      Integrable (fun x => M.Ψ (h.J φ x)) (volume.restrict Ω) := by
  obtain ⟨C, -, hC⟩ := gn_pow hΩ h 3 (by norm_num)
  have hfin := (finite_measures hΩ).1
  have h6 : Integrable (fun x => h.J φ x ^ 6) (volume.restrict Ω) := by
    have := (hC φ).1.integrable_norm_pow (by norm_num)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs]
    exact (show Even (2 * 3) by decide).pow_abs _
  obtain ⟨P, hP0, hP⟩ := enl_pot M hc
  have hΨ : ContDiff ℝ 2 M.Ψ := hc.2.2.2.2.2.2.2.2.2.2.2.1
  have hΨ0 : ∀ t, 0 ≤ M.Ψ t := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨h6, Integrable.mono' (((integrable_const (1 : ℝ)).add h6).const_mul P)
    (hΨ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
    (Eventually.of_forall fun x => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hΨ0 _)]
  exact hP _

private theorem enl_L2 {μ : Measure (E 2)} [IsFiniteMeasure μ] (y : Lp ℝ 2 μ) :
    Integrable (fun x => y x) μ ∧ Integrable (fun x => y x ^ 2) μ :=
  ⟨(Lp.memLp y).integrable one_le_two, (Lp.memLp y).integrable_sq⟩

private theorem enl_L2mul {μ : Measure (E 2)} (y z : Lp ℝ 2 μ) : Integrable
    (fun x => y x * z x) μ :=
  (Lp.memLp y).integrable_mul (Lp.memLp z)

/-- The quadratic part of the energy is integrable. -/
private theorem enl_quad {μ : Measure (E 2)} [IsFiniteMeasure μ] (D χ : ℝ) (y z : Lp ℝ 2 μ) :
    Integrable (fun x => D / 2 * z x ^ 2 + χ * z x * (1 - y x)) μ := by
  refine (((enl_L2 z).2.const_mul (D / 2)).add
    (((enl_L2 z).1.sub (enl_L2mul z y)).const_mul χ)).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

omit [CompleteSpace V] in
private theorem energy_lower (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) (χ₁ : ℝ)
    (hc : CoefficientAssumptions M χ₁) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ χ, 0 < χ → χ ≤ χ₁ → ∀ φ σ : V,
        c * (‖φ‖ ^ 2 + ‖h.J σ‖ ^ 2) ≤ En h M χ φ σ + C := by
  have hfin := (finite_measures hΩ).1
  have hc' := hc
  obtain ⟨hA, hB, hD, -, -, -, -, -, -, -, -, -, -, R₀, R₁, R₂, -, hR₁, hR₂, -, hlow, hAχ, -⟩ := hc
  have hAχ' : 2 * χ₁ ^ 2 < M.A * (M.D * R₁) := by
    rwa [div_lt_iff₀ (mul_pos hD hR₁)] at hAχ
  set m : ℝ := min (min (M.A * R₁ / 2) (M.D / 8)) (M.B / 2) with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ M.A * R₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ M.D / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ M.B / 2 := min_le_right _ _
  set Q : ℝ := M.A * R₂ + M.A * R₁ with hQ
  refine ⟨m, Q * (volume.restrict Ω).real univ, hm0, by positivity, ?_⟩
  intro χ hχ hχ₁ φ σ
  have hχ2 : 2 * χ ^ 2 < M.A * (M.D * R₁) := by
    have : χ ^ 2 ≤ χ₁ ^ 2 := pow_le_pow_left₀ hχ.le hχ₁ 2
    linarith
  have hpt : ∀ a s : ℝ, m * a ^ 2 + m * s ^ 2 - Q ≤
      M.A * M.Ψ a + M.D / 2 * s ^ 2 + χ * s * (1 - a) := by
    intro a s
    have h1 : M.A * (R₁ * a ^ 2 - R₂) ≤ M.A * M.Ψ a := mul_le_mul_of_nonneg_left (hlow a) hA.le
    have h2 : m * a ^ 2 ≤ M.A * R₁ / 2 * a ^ 2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
    have h3 : m * s ^ 2 ≤ M.D / 8 * s ^ 2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
    have h4 : χ * s * a ≤ M.D / 4 * s ^ 2 + M.A * R₁ / 2 * a ^ 2 := by
      have e : 0 ≤ (M.D * s - 2 * χ * a) ^ 2 := sq_nonneg _
      have e2 : 2 * χ ^ 2 * a ^ 2 ≤ M.A * (M.D * R₁) * a ^ 2 :=
        mul_le_mul_of_nonneg_right hχ2.le (sq_nonneg _)
      refine le_of_mul_le_mul_left ?_ hD
      nlinarith
    have h5 : -(χ * s) ≤ M.D / 8 * s ^ 2 + M.A * R₁ := by
      have e : 0 ≤ (M.D * s + 4 * χ) ^ 2 := sq_nonneg _
      refine le_of_mul_le_mul_left ?_ hD
      nlinarith
    rw [hQ]
    nlinarith
  have hI1 : Integrable (fun x => M.A * M.Ψ (h.J φ x) + M.D / 2 * h.J σ x ^ 2 +
      χ * h.J σ x * (1 - h.J φ x)) (volume.restrict Ω) := by
    refine (((enl_int hΩ h M hc' φ).2.const_mul M.A).add
      (enl_quad M.D χ (h.J φ) (h.J σ))).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have hI2 : Integrable (fun x => m * h.J φ x ^ 2 + m * h.J σ x ^ 2) (volume.restrict Ω) :=
    ((enl_L2 (h.J φ)).2.const_mul m).add ((enl_L2 (h.J σ)).2.const_mul m)
  have hmono := integral_mono (hI2.sub (integrable_const Q)) hI1 fun x => hpt (h.J φ x) (h.J σ x)
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub hI2 (integrable_const Q), integral_const, smul_eq_mul,
    integral_add ((enl_L2 (h.J φ)).2.const_mul m) ((enl_L2 (h.J σ)).2.const_mul m),
    integral_const_mul, integral_const_mul, ← enl_sq, ← enl_sq] at hmono
  have hG : m * ∑ i, ‖h.G i φ‖ ^ 2 ≤ M.B / 2 * ∑ i, ‖h.G i φ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hm3 (by positivity)
  rw [enl_norm h φ, En]
  nlinarith

private theorem enl_arith {A P v C₆ D χ₁ B X S I g i : ℝ} (hA : 0 < A) (hP : 0 ≤ P) (hv : 0 ≤ v)
    (hC₆ : 0 ≤ C₆) (hD : 0 ≤ D) (hχ : 0 ≤ χ₁) (hB : 0 ≤ B) (hX0 : 0 ≤ X) (hS0 : 0 ≤ S)
    (hI : I ≤ A * P * v + A * P * (C₆ * X) + (D / 2 + 2 * χ₁) * S + (χ₁ * v + χ₁ * i))
    (hi : χ₁ * i ≤ χ₁ * (1 + X)) (hg : B / 2 * g ≤ B / 2 * (1 + X)) :
    I + B / 2 * g ≤
      (A * P * v + A * P * C₆ + D / 2 + 3 * χ₁ + χ₁ * v + B) * (1 + X + S) := by
  have p1 : 0 ≤ A * P := by positivity
  have q1 : A * P * v ≤ A * P * v * (1 + X + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have q2 : A * P * (C₆ * X) ≤ A * P * C₆ * (1 + X + S) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have q3 : (D / 2 + 2 * χ₁) * S ≤ (D / 2 + 2 * χ₁) * (1 + X + S) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have q4 : χ₁ * (1 + X) ≤ χ₁ * (1 + X + S) :=
    mul_le_mul_of_nonneg_left (by linarith) hχ
  have q5 : χ₁ * v ≤ χ₁ * v * (1 + X + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have q6 : B / 2 * (1 + X) ≤ B * (1 + X + S) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) hB
  linarith

omit [CompleteSpace V] in
private theorem energy_upper (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) (χ₁ : ℝ)
    (hc : CoefficientAssumptions M χ₁) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ χ, 0 < χ → χ ≤ χ₁ → ∀ φ σ : V,
        En h M χ φ σ ≤ C * (1 + ‖φ‖ ^ 6 + ‖h.J σ‖ ^ 2) := by
  have hfin := (finite_measures hΩ).1
  obtain ⟨P, hP0, hP⟩ := enl_pot M hc
  obtain ⟨C₆, hC₆, hG6⟩ := gn_pow hΩ h 3 (by norm_num)
  have hA := hc.1
  have hB := hc.2.1
  have hD := hc.2.2.1
  have hχ₁0 := hc.2.2.2.1
  set v : ℝ := (volume.restrict Ω).real univ with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  refine ⟨M.A * P * v + M.A * P * C₆ + M.D / 2 + 3 * χ₁ + χ₁ * v + M.B, by positivity, ?_⟩
  intro χ hχ hχ₁ φ σ
  obtain ⟨i6, iΨ⟩ := enl_int hΩ h M hc φ
  have hpt : ∀ a s : ℝ, M.A * M.Ψ a + M.D / 2 * s ^ 2 + χ * s * (1 - a) ≤
      (M.A * P * 1 + M.A * P * a ^ 6) + (M.D / 2 + 2 * χ₁) * s ^ 2 + (χ₁ * 1 + χ₁ * a ^ 2) := by
    intro a s
    have h1 : M.A * M.Ψ a ≤ M.A * (P * (1 + a ^ 6)) := mul_le_mul_of_nonneg_left (hP a) hA.le
    have h2 : χ * s * (1 - a) ≤ χ₁ * (2 * s ^ 2 + 1 + a ^ 2) := by
      have e1 : χ * (s * (1 - a)) ≤ χ * (2 * s ^ 2 + 1 + a ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hχ.le
        nlinarith [sq_nonneg (s - 1), sq_nonneg (s + a), sq_nonneg s, sq_nonneg a]
      have e2 : χ * (2 * s ^ 2 + 1 + a ^ 2) ≤ χ₁ * (2 * s ^ 2 + 1 + a ^ 2) :=
        mul_le_mul_of_nonneg_right hχ₁ (by positivity)
      linarith
    linarith
  have hI1 : Integrable (fun x => M.A * M.Ψ (h.J φ x) + M.D / 2 * h.J σ x ^ 2 +
      χ * h.J σ x * (1 - h.J φ x)) (volume.restrict Ω) := by
    refine ((iΨ.const_mul M.A).add
      (enl_quad M.D χ (h.J φ) (h.J σ))).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have j1 : Integrable (fun x => M.A * P * 1 + M.A * P * h.J φ x ^ 6) (volume.restrict Ω) :=
    (integrable_const _).add (i6.const_mul _)
  have j2 : Integrable (fun x => (M.D / 2 + 2 * χ₁) * h.J σ x ^ 2) (volume.restrict Ω) :=
    (enl_L2 (h.J σ)).2.const_mul _
  have j3 : Integrable (fun x => χ₁ * 1 + χ₁ * h.J φ x ^ 2) (volume.restrict Ω) :=
    (integrable_const _).add ((enl_L2 (h.J φ)).2.const_mul _)
  have hmono := integral_mono hI1 ((j1.add j2).add j3) fun x => hpt (h.J φ x) (h.J σ x)
  have s1 : ∫ x in Ω, (M.A * P * 1 + M.A * P * h.J φ x ^ 6) =
      v * (M.A * P * 1) + M.A * P * ∫ x in Ω, h.J φ x ^ 6 := by
    rw [integral_add (integrable_const _) (i6.const_mul _), integral_const, integral_const_mul,
      smul_eq_mul]
  have s2 : ∫ x in Ω, (M.D / 2 + 2 * χ₁) * h.J σ x ^ 2 =
      (M.D / 2 + 2 * χ₁) * ‖h.J σ‖ ^ 2 := by
    rw [integral_const_mul, enl_sq]
  have s3 : ∫ x in Ω, (χ₁ * 1 + χ₁ * h.J φ x ^ 2) = v * (χ₁ * 1) + χ₁ * ‖h.J φ‖ ^ 2 := by
    rw [integral_add (integrable_const _) ((enl_L2 (h.J φ)).2.const_mul _), integral_const,
      integral_const_mul, smul_eq_mul, enl_sq (h.J φ)]
  rw [integral_add' (j1.add j2) j3, integral_add' j1 j2, s1, s2, s3] at hmono
  have h6 := (hG6 φ).2
  norm_num at h6
  have hφ2 : ‖φ‖ ^ 2 ≤ 1 + ‖φ‖ ^ 6 := by
    have h : 0 ≤ (‖φ‖ ^ 2 - 1) ^ 2 * (‖φ‖ ^ 2 + 2) := by positivity
    nlinarith [sq_nonneg ‖φ‖, sq_nonneg (‖φ‖ ^ 2)]
  have hn := enl_norm h φ
  have hJ : ‖h.J φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [hn]
    exact le_add_of_nonneg_right (by positivity)
  have hG : ∑ i, ‖h.G i φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [hn]
    exact le_add_of_nonneg_left (by positivity)
  have k1 : M.A * P * ∫ x in Ω, h.J φ x ^ 6 ≤ M.A * P * (C₆ * ‖φ‖ ^ 6) :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  have k2 : χ₁ * ‖h.J φ‖ ^ 2 ≤ χ₁ * (1 + ‖φ‖ ^ 6) :=
    mul_le_mul_of_nonneg_left (hJ.trans hφ2) hχ₁0.le
  have k3 : M.B / 2 * ∑ i, ‖h.G i φ‖ ^ 2 ≤ M.B / 2 * (1 + ‖φ‖ ^ 6) :=
    mul_le_mul_of_nonneg_left (hG.trans hφ2) (by positivity)
  rw [En]
  refine enl_arith hA hP0 hv0 hC₆ hD.le hχ₁0.le hB.le (by positivity) (by positivity)
    (by linarith) k2 k3

/-- The integral in the energy, as a sum of integrals. -/
private theorem enl_split {α : Type*} [MeasurableSpace α] {μ : Measure α} {f y z : α → ℝ}
    (A D χ : ℝ)
    (hf : Integrable f μ) (hz : Integrable z μ) (hz2 : Integrable (fun x => z x ^ 2) μ)
    (hyz : Integrable (fun x => y x * z x) μ) :
    ∫ x, (A * f x + D / 2 * z x ^ 2 + χ * z x * (1 - y x)) ∂μ =
      A * (∫ x, f x ∂μ) + D / 2 * (∫ x, z x ^ 2 ∂μ) +
        χ * ((∫ x, z x ∂μ) - ∫ x, y x * z x ∂μ) := by
  have e : (fun x => A * f x + D / 2 * z x ^ 2 + χ * z x * (1 - y x)) = fun x =>
      (A * f x + D / 2 * z x ^ 2) + (χ * z x - χ * (y x * z x)) := by
    funext x
    ring
  have i1 : Integrable (fun x => A * f x + D / 2 * z x ^ 2) μ :=
    (hf.const_mul A).add (hz2.const_mul _)
  have i2 : Integrable (fun x => χ * z x - χ * (y x * z x)) μ :=
    (hz.const_mul χ).sub (hyz.const_mul χ)
  rw [e, integral_add i1 i2, integral_add (hf.const_mul A) (hz2.const_mul _),
    integral_sub (hz.const_mul χ) (hyz.const_mul χ)]
  simp only [integral_const_mul]
  ring

/-- The integral in the equation for the potential, as a sum of integrals. -/
private theorem enl_split' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g s y : α → ℝ}
    (A B χ : ℝ) (hf : Integrable (fun x => f x * y x) μ) (hg : Integrable g μ)
    (hs : Integrable (fun x => s x * y x) μ) :
    ∫ x, (A * f x * y x + B * g x - χ * s x * y x) ∂μ =
      A * (∫ x, f x * y x ∂μ) + B * (∫ x, g x ∂μ) - χ * ∫ x, s x * y x ∂μ := by
  have e : (fun x => A * f x * y x + B * g x - χ * s x * y x) = fun x =>
      (A * (f x * y x) + B * g x) - χ * (s x * y x) := by
    funext x
    ring
  have i1 : Integrable (fun x => A * (f x * y x) + B * g x) μ :=
    (hf.const_mul A).add (hg.const_mul _)
  rw [e, integral_sub i1 (hs.const_mul χ), integral_add (hf.const_mul A) (hg.const_mul _)]
  simp only [integral_const_mul]

omit [CompleteSpace V] in
private theorem enl_one (h : H1 Ω V) (u : L2 Ω) : ⟪h.J h.one, u⟫ = ∫ x in Ω, u x := by
  rw [enl_pair]
  refine integral_congr_ae ?_
  filter_upwards [h.one_J] with x hx
  simp [hx]

omit [CompleteSpace V] in
/-- The energy in terms of inner products. -/
private theorem enl_En (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) {χ₁ : ℝ} (χ : ℝ)
    (hc : CoefficientAssumptions M χ₁) (φ σ : V) :
    En h M χ φ σ = M.A * (∫ x in Ω, M.Ψ (h.J φ x)) + (M.D / 2 * ⟪h.J σ, h.J σ⟫ +
      χ * (⟪h.J h.one, h.J σ⟫ - ⟪h.J φ, h.J σ⟫) + M.B / 2 * ∑ i, ⟪h.G i φ, h.G i φ⟫) := by
  have hfin := (finite_measures hΩ).1
  rw [En, enl_split M.A M.D χ (enl_int hΩ h M hc φ).2 (enl_L2 (h.J σ)).1 (enl_L2 (h.J σ)).2
    (enl_L2mul (h.J φ) (h.J σ)), ← enl_sq, ← enl_one h (h.J σ), ← enl_pair]
  simp only [real_inner_self_eq_norm_sq]
  ring

omit [CompleteSpace V] in
/-- The right-hand side of the equation for `μ` in terms of inner products. -/
private theorem enl_Fmu (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) (χ : ℝ)
    (hΨ : ContDiff ℝ 1 M.Ψ) (φ σ ζ : V)
    {R : ℝ} (hR : ∀ᵐ z ∂(volume.restrict Ω), |h.J φ z| ≤ R) :
    Fmu h M χ φ σ ζ = M.A * (∫ z in Ω, deriv M.Ψ (h.J φ z) * h.J ζ z) +
        M.B * (∑ i, ⟪h.G i φ, h.G i ζ⟫) - χ * ⟪h.J σ, h.J ζ⟫ := by
  have hfin := (finite_measures hΩ).1
  have hdc : Continuous (deriv M.Ψ) := hΨ.continuous_deriv le_rfl
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
    hdc.continuousOn
  have iN : Integrable (fun z => deriv M.Ψ (h.J φ z) * h.J ζ z) (volume.restrict Ω) := by
    refine (enl_L2 (h.J ζ)).1.bdd_mul (c := P)
      (hdc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hR] with z hz using hP _ (abs_le.1 hz)
  have iG : Integrable (fun z => ∑ i, h.G i φ z * h.G i ζ z) (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => enl_L2mul (h.G i φ) (h.G i ζ)
  rw [Fmu, enl_split' M.A M.B χ iN iG (enl_L2mul (h.J σ) (h.J ζ)),
    integral_finsetSum _ fun i _ => enl_L2mul (h.G i φ) (h.G i ζ)]
  simp only [enl_pair]

/-- The derivative of the quadratic part of the energy. -/
private theorem enl_Q {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : H) (S P : X →L[ℝ] H) (Gr : Fin 2 → X →L[ℝ] H) (D χ B : ℝ) :
    ∃ Q' : X → X →L[ℝ] ℝ, Continuous Q' ∧
      (∀ x, HasFDerivAt (fun y => D / 2 * ⟪S y, S y⟫ + χ * (⟪e, S y⟫ - ⟪P y, S y⟫) +
        B / 2 * ∑ i, ⟪Gr i y, Gr i y⟫) (Q' x) x) ∧
      ∀ x y, Q' x y = D * ⟪S x, S y⟫ + χ * (⟪e, S y⟫ - (⟪P x, S y⟫ + ⟪P y, S x⟫)) +
        B * ∑ i, ⟪Gr i x, Gr i y⟫ := by
  refine ⟨fun x => D • (innerSL ℝ (S x)).comp S + χ • ((innerSL ℝ e).comp S -
    ((innerSL ℝ (P x)).comp S + (innerSL ℝ (S x)).comp P)) +
    B • ∑ i, (innerSL ℝ (Gr i x)).comp (Gr i), ?_, ?_, ?_⟩
  · have k : ∀ L N : X →L[ℝ] H, Continuous fun x => (innerSL ℝ (L x)).comp N := fun L N =>
      ((innerSL ℝ).continuous.comp L.continuous).clm_comp continuous_const
    refine (((k S S).const_smul D).add ((continuous_const.sub
      ((k P S).add (k S P))).const_smul χ)).add
      ((continuous_finsetSum _ fun i _ => k (Gr i) (Gr i)).const_smul B)
  · intro x
    have a : ∀ L : X →L[ℝ] H, HasFDerivAt (fun y => L y) L x := fun L => L.hasFDerivAt
    have hd := ((((a S).inner ℝ (a S)).const_mul (D / 2)).add
      ((((hasFDerivAt_const e x).inner ℝ (a S)).sub ((a P).inner ℝ (a S))).const_mul χ)).add
      ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
        (a (Gr i)).inner ℝ (a (Gr i))).const_mul (B / 2))
    refine hd.congr_fderiv ?_
    ext y
    have hs : ∑ i, (⟪Gr i x, Gr i y⟫ + ⟪Gr i y, Gr i x⟫) = 2 * ∑ i, ⟪Gr i x, Gr i y⟫ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm (Gr i x) (Gr i y)]
      ring
    simp only [add_apply, smul_apply,
      sub_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      smul_eq_mul, zero_apply, inner_zero_left, add_zero, hs,
      innerSL_apply_apply]
    rw [real_inner_comm (S x) (S y), real_inner_comm (S x) (P y)]
    ring
  · intro x y
    simp only [add_apply, smul_apply,
      sub_apply, sum_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, innerSL_apply_apply]
    rw [real_inner_comm (S x) (P y)]

omit [CompleteSpace V] in
/-- The test function of the equation for `σ` in terms of inner products. -/
private theorem enl_test (h : H1 Ω V) (D χ : ℝ) (φ σ z : V) :
    ⟪h.J (D • σ + χ • (h.one - φ)), h.J z⟫ = D * ⟪h.J σ, h.J z⟫ +
      χ * (⟪h.J h.one, h.J z⟫ - ⟪h.J φ, h.J z⟫) := by
  have e : h.J (D • σ + χ • (h.one - φ)) = D • h.J σ + χ • (h.J h.one - h.J φ) := by
    rw [map_add, map_smul, map_smul, map_sub]
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left]

omit [CompleteSpace V] in
/-- The values of a finite combination. -/
private theorem enl_comb (h : H1 Ω V) {κ : Type} [Fintype κ] (w : κ → V) (a : κ → ℝ) :
    h.J (∑ k, a k • w k) =ᵐ[volume.restrict Ω] fun x => ∑ k, a k * h.J (w k) x := by
  have e : h.J (∑ k, a k • w k) = ∑ k, a k • h.J (w k) := by
    rw [map_sum]
    simp
  rw [e]
  have h1 : ∀ᵐ x ∂(volume.restrict Ω), ∀ k, (a k • h.J (w k) : L2 Ω) x = a k * h.J (w k) x :=
    ae_all_iff.2 fun k => by
      filter_upwards [Lp.coeFn_smul (a k) (h.J (w k))] with x hx
      simpa using hx
  filter_upwards [h1, Lp.coeFn_finsetSum Finset.univ (fun k => a k • h.J (w k))] with x hx hy
  rw [hy]
  simp [hx]

omit [CompleteSpace V] in
/-- The energy is a `C¹` function of the coefficients in a finite family of bounded functions. -/
private theorem energy_deriv (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) (χ : ℝ)
    (hc : CoefficientAssumptions M χ) {κ : Type} [Fintype κ] (w : κ → V)
    (hw : ∀ k, ∃ R : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |h.J (w k) x| ≤ R) :
    ∃ E' : ((κ → ℝ) × (κ → ℝ)) → ((κ → ℝ) × (κ → ℝ)) →L[ℝ] ℝ, Continuous E' ∧
      (∀ x, HasFDerivAt (fun y : (κ → ℝ) × (κ → ℝ) =>
        En h M χ (∑ k, y.1 k • w k) (∑ k, y.2 k • w k)) (E' x) x) ∧
      ∀ x y, E' x y = Fmu h M χ (∑ k, x.1 k • w k) (∑ k, x.2 k • w k) (∑ k, y.1 k • w k) +
        ⟪h.J (M.D • (∑ k, x.2 k • w k) + χ • (h.one - ∑ k, x.1 k • w k)),
          h.J (∑ k, y.2 k • w k)⟫ := by
  classical
  have hfin := (finite_measures hΩ).1
  have hΨ : ContDiff ℝ 1 M.Ψ := hc.2.2.2.2.2.2.2.2.2.2.2.1.of_le (by norm_num)
  obtain ⟨N', hN'c, hN'd, hN'e⟩ := enl_nl (μ := volume.restrict Ω) (fun k => (h.J (w k) : E 2 → ℝ))
    (fun k => Lp.aestronglyMeasurable _) hw hΨ
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (κ → ℝ) →L[ℝ] V, ∀ a, ∑ k, a k • w k = Φ a :=
    ⟨∑ k, (ContinuousLinearMap.proj k : (κ → ℝ) →L[ℝ] ℝ).smulRight (w k), fun a => by simp⟩
  have hJ : ∀ a, h.J (Φ a) =ᵐ[volume.restrict Ω] fun x => ∑ k, a k * h.J (w k) x := by
    intro a
    rw [← hΦ]
    exact enl_comb h w a
  obtain ⟨Q', hQc, hQd, hQe⟩ := enl_Q (h.J h.one)
    ((h.J.comp Φ).comp (ContinuousLinearMap.snd ℝ (κ → ℝ) (κ → ℝ)))
    ((h.J.comp Φ).comp (ContinuousLinearMap.fst ℝ (κ → ℝ) (κ → ℝ)))
    (fun i => ((h.G i).comp Φ).comp (ContinuousLinearMap.fst ℝ (κ → ℝ) (κ → ℝ))) M.D χ M.B
  have hEn : ∀ y : (κ → ℝ) × (κ → ℝ), En h M χ (∑ k, y.1 k • w k) (∑ k, y.2 k • w k) =
      M.A * (∫ x in Ω, M.Ψ (∑ k, y.1 k * h.J (w k) x)) +
      (M.D / 2 * ⟪h.J (Φ y.2), h.J (Φ y.2)⟫ +
      χ * (⟪h.J h.one, h.J (Φ y.2)⟫ - ⟪h.J (Φ y.1), h.J (Φ y.2)⟫) +
      M.B / 2 * ∑ i, ⟪h.G i (Φ y.1), h.G i (Φ y.1)⟫) := by
    intro y
    have e1 : ∫ x in Ω, M.Ψ (∑ k, y.1 k * h.J (w k) x) = ∫ x in Ω, M.Ψ (h.J (Φ y.1) x) := by
      refine integral_congr_ae ?_
      filter_upwards [hJ y.1] with x hx
      rw [hx]
    rw [hΦ, hΦ, enl_En hΩ h M χ hc, e1]
  refine ⟨fun x => M.A • (N' x.1).comp (ContinuousLinearMap.fst ℝ _ _) + Q' x, ?_, ?_, ?_⟩
  · exact (((hN'c.comp continuous_fst).clm_comp continuous_const).const_smul M.A).add hQc
  · intro x
    have hd := (((hN'd x.1).comp x hasFDerivAt_fst).const_mul M.A).add (hQd x)
    exact hd.congr_of_eventuallyEq (Eventually.of_forall hEn)
  · intro x y
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ᵐ z ∂(volume.restrict Ω), |h.J (Φ x.1) z| ≤ R := by
      choose R hR using hw
      refine ⟨∑ k, |x.1 k| * R k, ?_⟩
      filter_upwards [hJ x.1, ae_all_iff.2 hR] with z hz hz'
      rw [hz]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hz' k) (abs_nonneg _)
    have eN : ∫ z in Ω, deriv M.Ψ (∑ k, x.1 k * h.J (w k) z) * (∑ k, y.1 k * h.J (w k) z) =
        ∫ z in Ω, deriv M.Ψ (h.J (Φ x.1) z) * h.J (Φ y.1) z := by
      refine integral_congr_ae ?_
      filter_upwards [hJ x.1, hJ y.1] with z h1 h2
      rw [h1, h2]
    have e0 : (M.A • (N' x.1).comp (ContinuousLinearMap.fst ℝ (κ → ℝ) (κ → ℝ)) + Q' x) y =
        M.A * N' x.1 y.1 + Q' x y := rfl
    have e1 := hQe x y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd'] at e1
    have e2 := enl_Fmu hΩ h M χ hΨ (Φ x.1) (Φ x.2) (Φ y.1) hR
    have e3 := enl_test h M.D χ (Φ x.1) (Φ x.2) (Φ y.2)
    have e4 := real_inner_comm (h.J (Φ x.2)) (h.J (Φ y.1))
    have e5 := (hN'e x.1 y.1).trans eN
    simp only [hΦ]
    rw [e2, e3]
    refine e0.trans ?_
    rw [e1, e5, e4]
    ring

end

/-! ### Carathéodory systems -/

section

/-- Superposition with a Carathéodory function preserves measurability. -/
private theorem ode_meas {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {τ : Measure ℝ} {f : ℝ → X → X} (hfc : ∀ t, Continuous (f t))
    (hfm : ∀ x, AEStronglyMeasurable (fun t => f t x) τ) {x : ℝ → X}
    (hx : StronglyMeasurable x) : AEStronglyMeasurable (fun t => f t (x t)) τ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n t => f t (hx.approx n t)) ?_ ?_
  · intro n
    have h1 : (fun t => f t (hx.approx n t)) = fun t => ∑ c ∈ (hx.approx n).range,
        ((hx.approx n) ⁻¹' {c}).indicator (fun s => f s c) t := by
      funext t
      rw [Finset.sum_eq_single (hx.approx n t)]
      · simp
      · intro c _ hc
        rw [indicator_of_notMem]
        simpa using fun h => hc h.symm
      · intro h
        exact absurd (SimpleFunc.mem_range_self _ t) h
    rw [h1]
    exact Finset.aestronglyMeasurable_fun_sum _ fun c _ =>
      (hfm c).indicator ((hx.approx n).measurableSet_preimage _)
  · exact ae_of_all _ fun t => ((hfc t).tendsto _).comp (hx.tendsto_approx t)

private theorem ode_ioc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → F} {t : ℝ}
    (ht : 0 ≤ t) : ∫ s in Ioc 0 t, u s = ∫ s in (0 : ℝ)..t, u s :=
  (intervalIntegral.integral_of_le ht).symm

private theorem ode_ac {F : Type*} [NormedAddCommGroup F] {x : ℝ → F} {N : ℝ → ℝ} {a b : ℝ}
    (hN : AbsolutelyContinuousOnInterval N a b)
    (h : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b, dist (x s) (x t) ≤ dist (N s) (N t)) :
    AbsolutelyContinuousOnInterval x a b := by
  rw [absolutelyContinuousOnInterval_iff] at hN ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hN ε hε
  exact ⟨δ, hδ, fun e he hd => (Finset.sum_le_sum fun i hi =>
    h _ (he.1 i hi).1 _ (he.1 i hi).2).trans_lt (H e he hd)⟩

/-- The chain rule along an absolutely continuous curve. -/
private theorem ode_chain {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X]
    {T : ℝ} (hT : 0 ≤ T) {x u : ℝ → X} {x₀ : X} (hu : IntegrableOn u (Ioc 0 T))
    (hx : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in Ioc 0 t, u s)
    {W : X → ℝ} {W' : X → X →L[ℝ] ℝ} (hW' : Continuous W') (hW : ∀ x, HasFDerivAt W (W' x) x) :
    IntegrableOn (fun s => W' (x s) (u s)) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, W (x t) = W x₀ + ∫ s in Ioc 0 t, W' (x s) (u s) := by
  have hui : IntervalIntegrable u volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hu
  have hx' : ∀ t ∈ uIcc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, u s := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    rw [hx t ht, ode_ioc ht.1]
  have hac : AbsolutelyContinuousOnInterval x 0 T := by
    refine ode_ac (hui.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)) ?_
    intro s hs t ht
    rw [hx' s hs, hx' t ht, dist_add_left, dist_eq_norm, dist_eq_norm,
      intervalIntegral.integral_interval_sub_left (hui.mono_set (uIcc_subset_uIcc (by simp) hs))
        (hui.mono_set (uIcc_subset_uIcc (by simp) ht)),
      intervalIntegral.integral_interval_sub_left
        (hui.norm.mono_set (uIcc_subset_uIcc (by simp) hs))
        (hui.norm.mono_set (uIcc_subset_uIcc (by simp) ht))]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  obtain ⟨R, hR⟩ := hac.exists_bound
  have hcb := isCompact_closedBall (0 : X) R
  obtain ⟨K, hK⟩ := hcb.exists_bound_of_continuousOn hW'.continuousOn
  have hlip : LipschitzOnWith K.toNNReal W (Metric.closedBall 0 R) := by
    refine (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := W') (fun y _ => (hW y).hasFDerivWithinAt) fun y hy => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hK y hy).trans (Real.le_coe_toNNReal K)
  have hWac : AbsolutelyContinuousOnInterval (W ∘ x) 0 T :=
    hlip.comp_absolutelyContinuousOnInterval (fun t ht => by simpa using hR t ht) hac
  have hder : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → deriv (W ∘ x) t = W' (x t) (u t) := by
    filter_upwards [hui.ae_hasDerivAt_integral] with t ht htI
    have htu : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self htI
    have h1 := (ht htu 0 (by simp)).const_add x₀
    have h2 : HasDerivAt x (u t) t := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds htI.1 htI.2] with s hs
      exact hx' s (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hs)
    exact ((hW (x t)).comp_hasDerivAt t h2).deriv
  have hder' : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), deriv (W ∘ x) t = W' (x t) (u t) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_iff' measurableSet_Ioo).2 hder
  have hint : IntegrableOn (fun s => W' (x s) (u s)) (Ioc 0 T) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hWac.intervalIntegrable_deriv).congr hder'
  refine ⟨hint, fun t ht => ?_⟩
  have h3 := (hWac.mono (c := 0) (d := t) (by
    rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).integral_deriv_eq_sub
  rw [← ode_ioc ht.1] at h3
  have h4 : ∫ s in Ioc 0 t, W' (x s) (u s) = ∫ s in Ioc 0 t, deriv (W ∘ x) s :=
    integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
      hder').mono fun s hs => hs.symm)
  have h0 : x 0 = x₀ := by rw [hx 0 ⟨le_rfl, hT⟩]; simp
  rw [h4, h3, Function.comp_apply, Function.comp_apply, h0]
  ring

end

section

/-- Solvability of a Carathéodory system with an integrable bound, by Schauder's theorem. -/
private theorem ode_fix {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {T : ℝ} (hT : 0 < T) (F : ℝ → X → X) (hFc : ∀ t, Continuous (F t))
    (hFm : ∀ x, AEStronglyMeasurable (fun t => F t x) (tm T)) (g : ℝ → ℝ)
    (hg : Integrable g (tm T)) (hFg : ∀ᵐ t ∂(tm T), ∀ x, ‖F t x‖ ≤ g t) (x₀ : X) :
    ∃ x : ℝ → X, Continuous x ∧ IntegrableOn (fun s => F s (x s)) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in Ioc 0 t, F s (x s) := by
  have hgi : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hg
  let u : C(Icc (0 : ℝ) T, X) → ℝ → X := fun x s => F s (IccExtend hT.le x s)
  have hum : ∀ x, AEStronglyMeasurable (u x) (tm T) := fun x =>
    ode_meas hFc hFm (x.continuous.Icc_extend' (h := hT.le)).stronglyMeasurable
  have hub : ∀ x, ∀ᵐ s ∂(tm T), ‖u x s‖ ≤ g s := fun x => hFg.mono fun s hs => hs _
  have hui : ∀ x, IntervalIntegrable (u x) volume 0 T := fun x =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 (hg.mono' (hum x) (hub x))
  let N : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  have hNac : AbsolutelyContinuousOnInterval N 0 T :=
    hgi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hNc : ContinuousOn N (Icc 0 T) := by
    have := hNac.continuousOn
    rwa [uIcc_of_le hT.le] at this
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hNc
  have hsub : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, uIcc s t ⊆ uIcc 0 T := by
    intro s hs t ht
    exact uIcc_subset_uIcc (by rwa [uIcc_of_le hT.le]) (by rwa [uIcc_of_le hT.le])
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hmod : ∀ x, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖(∫ r in (0 : ℝ)..s, u x r) - ∫ r in (0 : ℝ)..t, u x r‖ ≤ |N s - N t| := by
    intro x s hs t ht
    rw [intervalIntegral.integral_interval_sub_left ((hui x).mono_set (hsub 0 h0 s hs))
      ((hui x).mono_set (hsub 0 h0 t ht))]
    change _ ≤ |(∫ r in (0 : ℝ)..s, g r) - ∫ r in (0 : ℝ)..t, g r|
    rw [intervalIntegral.integral_interval_sub_left (hgi.mono_set (hsub 0 h0 s hs))
      (hgi.mono_set (hsub 0 h0 t ht))]
    refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_ (hgi.mono_set (hsub t ht s hs))
    refine ae_restrict_of_ae_restrict_of_subset
      (t := Ioc 0 T) (uIoc_subset_uIoc_of_uIcc_subset_uIcc (hsub t ht s hs) |>.trans
        (uIoc_of_le hT.le).subset) ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hub x
  have hNc' : Continuous fun t : Icc (0 : ℝ) T => N t :=
    continuousOn_iff_continuous_domRestrict.1 hNc
  have hcont : ∀ y : Icc (0 : ℝ) T → X, (∀ s t, dist (y s) (y t) ≤ |N s - N t|) →
      Continuous y := by
    intro y hy
    refine continuous_iff_continuousAt.2 fun t => tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun s => hy s t) ?_
    have h1 : Continuous fun s : Icc (0 : ℝ) T => |N s - N t| := (hNc'.sub continuous_const).abs
    simpa using h1.tendsto t
  let Φ : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X) := fun x =>
    ⟨fun t => x₀ + ∫ r in (0 : ℝ)..t, u x r, hcont _ fun s t => by
      rw [dist_add_left, dist_eq_norm]
      exact hmod x s s.2 t t.2⟩
  let S : Set C(Icc (0 : ℝ) T, X) := {x | (∀ t, x t ∈ Metric.closedBall x₀ B) ∧
    ∀ s t, dist (x s) (x t) ≤ |N s - N t|}
  have hΦS : ∀ x, Φ x ∈ S := by
    refine fun x => ⟨fun t => ?_, fun s t => ?_⟩
    · have h1 := hmod x t t.2 0 h0
      have h2 := hB t t.2
      have h3 : N 0 = 0 := by simp [N]
      rw [h3, sub_zero] at h1
      rw [mem_closedBall_iff_norm]
      have h4 : Φ x t - x₀ = ∫ r in (0 : ℝ)..t, u x r := by simp [Φ]
      rw [h4]
      simp only [intervalIntegral.integral_same, sub_zero] at h1
      exact h1.trans h2
    · change dist (x₀ + _) (x₀ + _) ≤ _
      rw [dist_add_left, dist_eq_norm]
      exact hmod x s s.2 t t.2
  have hΦc : Continuous Φ := by
    refine continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 ?_
    have hD : ContinuousAt (fun y => ∫ s in Ioo 0 T, ‖u y s - u x s‖) x := by
      refine continuousAt_of_dominated (bound := fun s => g s + g s)
        (Eventually.of_forall fun y => ((hum y).sub (hum x)).norm)
        (Eventually.of_forall fun y => ?_) (hg.add hg) (ae_of_all _ fun s => ?_)
      · filter_upwards [hub x, hub y] with s h1 h2
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (add_le_add h2 h1)
      · refine Continuous.continuousAt (Continuous.norm (Continuous.sub ?_ continuous_const))
        exact (hFc s).comp (continuous_eval_const (projIcc 0 T hT.le s))
    have hD0 : Tendsto (fun y => ∫ s in Ioo 0 T, ‖u y s - u x s‖) (𝓝 x) (𝓝 0) := by
      simpa [ContinuousAt] using hD
    refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) hD0
    refine (ContinuousMap.dist_le (integral_nonneg fun _ => norm_nonneg _)).2 fun t => ?_
    change dist (x₀ + _) (x₀ + _) ≤ _
    rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
      ((hui y).mono_set (hsub 0 h0 t t.2)) ((hui x).mono_set (hsub 0 h0 t t.2)),
      ← ode_ioc t.2.1]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun _ => norm_nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo_right t.2.2))
    exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1 (hui y)).sub
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1 (hui x))).norm
  have hSc : IsCompact S := by
    refine ArzelaAscoli.isCompact_of_equicontinuous S ?_ ?_
    · have h1 : ContinuousMap.toFun '' S = (univ.pi fun _ => Metric.closedBall x₀ B) ∩
          {y | ∀ s t : Icc (0 : ℝ) T, dist (y s) (y t) ≤ |N s - N t|} := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨fun t _ => hx.1 t, hx.2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨y, hcont y h2⟩, ⟨fun t => h1 t (mem_univ t), h2⟩, rfl⟩
      rw [h1]
      refine (isCompact_univ_pi fun _ => isCompact_closedBall x₀ B).inter_right ?_
      simp only [ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun t =>
        isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const
    · intro t
      have h1 : Continuous fun s : Icc (0 : ℝ) T => |N t - N s| := (continuous_const.sub hNc').abs
      exact Metric.equicontinuousAt_of_continuity_modulus
        (fun s : Icc (0 : ℝ) T => |N t - N s|) (by simpa using h1.tendsto t) _
        (Eventually.of_forall fun s (x : S) => x.2.2 t s)
  have hSv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun t => convex_closedBall x₀ B (hx.1 t) (hy.1 t) ha hb hab, fun s t => ?_⟩
    have h1 : x s - x t ∈ Metric.closedBall 0 |N s - N t| := by
      simpa [dist_eq_norm] using hx.2 s t
    have h2 : y s - y t ∈ Metric.closedBall 0 |N s - N t| := by
      simpa [dist_eq_norm] using hy.2 s t
    have h3 := convex_closedBall 0 |N s - N t| h1 h2 ha hb hab
    rw [mem_closedBall_zero_iff] at h3
    rw [dist_eq_norm]
    refine le_trans (le_of_eq ?_) h3
    congr 1
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_sub]
    abel
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  obtain ⟨x, hx⟩ := MathlibExt.Analysis.SchauderTychonoff.exists_fixedPoint
    ⟨Φ 0, hΦS 0⟩ hSv (fun x : S => ⟨Φ x, hΦS x⟩)
    ((hΦc.comp continuous_subtype_val).subtype_mk _)
  have hx' : Φ x = x := congrArg Subtype.val hx
  refine ⟨IccExtend hT.le (x : C(Icc (0 : ℝ) T, X)), x.1.continuous.Icc_extend' (h := hT.le),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 (hui x), fun t ht => ?_⟩
  rw [IccExtend_of_mem _ _ ht, ode_ioc ht.1]
  exact (DFunLike.congr_fun hx' ⟨t, ht⟩).symm

end

section

variable [CompleteSpace V]

/-- Global solvability of a Carathéodory system with a Lyapunov function. -/
private theorem ode_global {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X]
    {T : ℝ} (hT : 0 < T) (f : ℝ → X → X) (hfc : ∀ t, Continuous (f t))
    (hfm : ∀ x, AEStronglyMeasurable (fun t => f t x) (tm T))
    (hfb : ∀ R : ℝ, ∃ g : ℝ → ℝ, Integrable g (tm T) ∧
      ∀ᵐ t ∂(tm T), ∀ x, ‖x‖ ≤ R → ‖f t x‖ ≤ g t)
    (W : X → ℝ) (W' : X → X →L[ℝ] ℝ) (hW' : Continuous W') (hW : ∀ x, HasFDerivAt W (W' x) x)
    (hW0 : ∀ x, 0 ≤ W x) (hWc : ∀ B : ℝ, ∃ R : ℝ, ∀ x, W x ≤ B → ‖x‖ ≤ R)
    (a : ℝ → ℝ) (ha : Integrable a (tm T)) (ha0 : ∀ t, 0 ≤ a t)
    (hWa : ∀ᵐ t ∂(tm T), ∀ x, W' x (f t x) ≤ a t * (1 + W x)) (x₀ : X) :
    ∃ x : ℝ → X, ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      IntegrableOn (fun s => f s (x s)) (Ioc 0 T) ∧
      (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in Ioc 0 t, f s (x s)) ∧
      IntegrableOn (fun s => W' (x s) (f s (x s))) (Ioc 0 T) ∧
      (∀ t ∈ Icc 0 T, W (x t) = W x₀ + ∫ s in Ioc 0 t, W' (x s) (f s (x s))) ∧
      ∀ t ∈ Icc 0 T, 1 + W (x t) ≤ (1 + W x₀) * Real.exp (∫ s in Ioo 0 T, a s) := by
  classical
  obtain ⟨R, hR⟩ := hWc ((1 + W x₀) * Real.exp (∫ s in Ioo 0 T, a s))
  obtain ⟨g, hg, hfg⟩ := hfb (R + 1)
  let θ : X → ℝ := fun x => max 0 (min 1 (R + 1 - ‖x‖))
  have hθc : Continuous θ := by fun_prop
  have hθ0 : ∀ x, 0 ≤ θ x := fun x => le_max_left _ _
  have hθ1 : ∀ x, θ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hθR : ∀ x, ‖x‖ ≤ R → θ x = 1 := by
    intro x hx
    simp only [θ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hθs : ∀ x, R + 1 < ‖x‖ → θ x = 0 := by
    intro x hx
    simp only [θ]
    rw [max_eq_left]
    exact (min_le_right _ _).trans (by linarith)
  obtain ⟨x, hxc, hxi, hx⟩ := ode_fix hT (fun t x => θ x • f t x) (fun t => hθc.smul (hfc t))
    (fun x => (hfm x).const_smul (θ x)) (fun t => |g t|) hg.abs
    (hfg.mono fun t ht x => by
      rcases le_or_gt ‖x‖ (R + 1) with h | h
      · rw [norm_smul, Real.norm_of_nonneg (hθ0 x)]
        exact ((mul_le_of_le_one_left (norm_nonneg _) (hθ1 x)).trans (ht x h)).trans
          (le_abs_self _)
      · rw [hθs x h, zero_smul, norm_zero]
        exact abs_nonneg _) x₀
  have hpos : ∀ y, 0 < 1 + W y := fun y => by linarith [hW0 y]
  have hWcont : Continuous W := continuous_iff_continuousAt.2 fun y => (hW y).continuousAt
  have hlog := ode_chain hT.le hxi hx (W := fun y => Real.log (1 + W y))
    (W' := fun y => (1 + W y)⁻¹ • W' y)
    (((continuous_const.add hWcont).inv₀ fun y => (hpos y).ne').smul hW')
    (fun y => ((hW y).const_add 1).log (hpos y).ne')
  have hai : IntegrableOn a (Ioc 0 T) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ha
  have hae : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      ((1 + W (x s))⁻¹ • W' (x s)) (θ (x s) • f s (x s)) ≤ a s := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [hWa] with s hs
    have h1 := hs (x s)
    rw [smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
      inv_mul_le_iff₀ (hpos _)]
    have h2 : 0 ≤ a s * (1 + W (x s)) := mul_nonneg (ha0 s) (hpos _).le
    calc θ (x s) * W' (x s) (f s (x s)) ≤ θ (x s) * (a s * (1 + W (x s))) :=
          mul_le_mul_of_nonneg_left h1 (hθ0 _)
      _ ≤ a s * (1 + W (x s)) := mul_le_of_le_one_left h2 (hθ1 _)
      _ = (1 + W (x s)) * a s := mul_comm _ _
  have hbd : ∀ t ∈ Icc 0 T, 1 + W (x t) ≤ (1 + W x₀) * Real.exp (∫ s in Ioo 0 T, a s) := by
    intro t ht
    have h1 := hlog.2 t ht
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have h2 : ∫ s in Ioc 0 t, ((1 + W (x s))⁻¹ • W' (x s)) (θ (x s) • f s (x s)) ≤
        ∫ s in Ioo 0 T, a s := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (integral_mono_ae (hlog.1.mono_set hsub) (hai.mono_set hsub)
        (ae_restrict_of_ae_restrict_of_subset hsub hae)).trans
        (setIntegral_mono_set hai (ae_of_all _ ha0) (Eventually.of_forall hsub))
    rw [← Real.exp_log (hpos (x t)), ← Real.exp_log (hpos x₀), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by rw [h1]; linarith)
  have hθx : ∀ s ∈ Icc 0 T, θ (x s) • f s (x s) = f s (x s) := by
    intro s hs
    rw [hθR _ (hR _ (by linarith [hbd s hs])), one_smul]
  have hi : IntegrableOn (fun s => f s (x s)) (Ioc 0 T) :=
    hxi.congr_fun (fun s hs => hθx s (Ioc_subset_Icc_self hs)) measurableSet_Ioc
  have hxe : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in Ioc 0 t, f s (x s) := by
    intro t ht
    rw [hx t ht]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
      hθx s ⟨hs.1.le, hs.2.trans ht.2⟩
  obtain ⟨h1, h2⟩ := ode_chain hT.le hi hxe hW' hW
  exact ⟨x, hxc.continuousOn, by simpa using hxe 0 ⟨le_rfl, hT.le⟩, hi, hxe, h1, h2, hbd⟩

end

/-! ### Compactness of the Galerkin solutions -/

section

open WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted.NeumannToolkit

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {α : Type*} [MeasurableSpace α] {τ : Measure α}

omit [InnerProductSpace ℝ X] in
private theorem cpt_sq_int {f : α → X} (hf : MemLp f 2 τ) : Integrable (fun t => ‖f t‖ ^ 2) τ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

private theorem cpt_inner_int {f g : α → X} (hf : MemLp f 2 τ) (hg : MemLp g 2 τ) :
    Integrable (fun t => ⟪f t, g t⟫) τ := by
  refine Integrable.mono' ((cpt_sq_int hf).add (cpt_sq_int hg))
    (hf.aestronglyMeasurable.inner
    hg.aestronglyMeasurable) (.of_forall fun t => ?_)
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (f t) (g t)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f t‖ - ‖g t‖), sq_nonneg ‖f t‖, sq_nonneg ‖g t‖]

private theorem cpt_toLp_inner {f g : α → X} (hf : MemLp f 2 τ) (hg : MemLp g 2 τ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ t, ⟪f t, g t⟫ ∂τ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
  rw [h1, h2]

private theorem cpt_toLp_sq {f : α → X} (hf : MemLp f 2 τ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂τ := by
  simpa only [real_inner_self_eq_norm_sq] using cpt_toLp_inner hf hf

private def cpt_Wk (τ : Measure α) (u : ℕ → α → X) (u' : α → X) : Prop :=
  ∀ Φ, MemLp Φ 2 τ → Tendsto (fun n => ∫ t, ⟪u n t, Φ t⟫ ∂τ) atTop (𝓝 (∫ t, ⟪u' t, Φ t⟫ ∂τ))

private theorem cpt_Wk.sub {u : ℕ → α → X} {u' : α → X} (hu : cpt_Wk τ u u') {ρ : ℕ → ℕ}
    (hρ : StrictMono ρ) : cpt_Wk τ (fun n => u (ρ n)) u' :=
  fun Φ hΦ => (hu Φ hΦ).comp hρ.tendsto_atTop

private theorem cpt_cs {f g : α → X} (hf : MemLp f 2 τ) (hg : MemLp g 2 τ) :
    ∫ t, ⟪f t, g t⟫ ∂τ ≤ √(∫ t, ‖f t‖ ^ 2 ∂τ) * √(∫ t, ‖g t‖ ^ 2 ∂τ) := by
  rw [← cpt_toLp_inner hf hg, ← cpt_toLp_sq hf, ← cpt_toLp_sq hg,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact real_inner_le_norm _ _

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
private theorem cpt_cs_mul {f : α → X} {g : α → Y} (hf : MemLp f 2 τ) (hg : MemLp g 2 τ) :
    Integrable (fun t => ‖f t‖ * ‖g t‖) τ ∧
    ∫ t, ‖f t‖ * ‖g t‖ ∂τ ≤ √(∫ t, ‖f t‖ ^ 2 ∂τ) * √(∫ t, ‖g t‖ ^ 2 ∂τ) := by
  have h1 := cpt_cs hf.norm hg.norm
  have h2 := cpt_inner_int hf.norm hg.norm
  simp only [norm_norm, RCLike.inner_apply, conj_trivial] at h1 h2
  constructor
  · exact h2.congr (.of_forall fun t => mul_comm _ _)
  · refine le_trans (le_of_eq ?_) h1
    exact integral_congr_ae (.of_forall fun t => mul_comm _ _)

/-- `P` holds for some subsequence and is stable under passing to subsequences. -/
private def cpt_Sub (P : (ℕ → ℕ) → Prop) : Prop :=
  (∀ ψ ρ, StrictMono ρ → P ψ → P (ψ ∘ ρ)) ∧ ∃ ψ, StrictMono ψ ∧ P ψ

/-- Weak sequential compactness of bounded sequences in `L²(0, T; X)`. -/
private theorem cpt_Sub.weak [CompleteSpace X] {P : (ℕ → ℕ) → Prop} (hP : cpt_Sub P) {u : ℕ → α → X}
    {C : ℝ} (hu : ∀ n, MemLp (u n) 2 τ ∧ ∫ t, ‖u n t‖ ^ 2 ∂τ ≤ C) :
    cpt_Sub fun ψ => P ψ ∧ ∃ u', MemLp u' 2 τ ∧ cpt_Wk τ (fun n => u (ψ n)) u' := by
  obtain ⟨h1, ψ, hψ, h2⟩ := hP
  refine ⟨fun ψ ρ hρ ⟨a, u', b, c⟩ => ⟨h1 ψ ρ hρ a, u', b, c.sub hρ⟩, ?_⟩
  obtain ⟨ρ, hρ, z, hz⟩ := wk_sub_H (x := fun n => (hu (ψ n)).1.toLp _) (C := C)
    fun n => (cpt_toLp_sq _).trans_le (hu (ψ n)).2
  refine ⟨ψ ∘ ρ, hψ.comp hρ, h1 ψ ρ hρ h2, z, Lp.memLp z, fun Φ hΦ => ?_⟩
  have h3 := hz (hΦ.toLp Φ)
  simp only [cpt_toLp_inner] at h3
  rwa [← Lp.toLp_coeFn z (Lp.memLp z), cpt_toLp_inner] at h3

private theorem cpt_lsc [CompleteSpace X] [CompleteSpace Y] (L : X →L[ℝ] Y) {u : ℕ → α → X}
    {u' : α → X}
    (hu : ∀ n, MemLp (u n) 2 τ) (hu' : MemLp u' 2 τ) (hw : cpt_Wk τ u u')
    {C : ℝ} (hC : ∀ n, ∫ t, ‖L (u n t)‖ ^ 2 ∂τ ≤ C) : ∫ t, ‖L (u' t)‖ ^ 2 ∂τ ≤ C := by
  have hL : MemLp (fun t => L (u' t)) 2 τ := L.comp_memLp' hu'
  have h1 := hw (fun t => L.adjoint (L (u' t))) (L.adjoint.comp_memLp' hL)
  simp only [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at h1
  set S := ∫ t, ‖L (u' t)‖ ^ 2 ∂τ
  have h2 : S ≤ √C * √S := le_of_tendsto h1 (.of_forall fun n =>
    (cpt_cs (L.comp_memLp' (hu n)) hL).trans (by gcongr; exact hC n))
  nlinarith [sq_nonneg (√C - √S),
    Real.sq_sqrt ((integral_nonneg fun t => sq_nonneg _).trans (hC 0)),
    Real.sq_sqrt (show 0 ≤ S from integral_nonneg fun t => sq_nonneg _)]

private theorem cpt_diag {κ : Type*} [Countable κ] {T : ℝ} (hT : 0 < T) (a : ℕ → κ → ℝ → ℝ)
    (hb : ∀ k, ∃ B : ℝ, ∀ n, ∀ t ∈ Icc 0 T, |a n k t| ≤ B)
    (he : ∀ k, ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |t - s| ≤ δ →
      |a n k t - a n k s| ≤ ε) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, ∀ t ∈ Icc 0 T, ∃ l, Tendsto (fun n => a (ψ n) k t) atTop
      (𝓝 l) := by
  choose B hB using hb
  let q : κ × ℚ → ℝ := fun p => max 0 (min T p.2)
  have hq : ∀ p, q p ∈ Icc 0 T := fun p => ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hK : IsCompact (Set.pi univ fun p : κ × ℚ => Icc (-(B p.1)) (B p.1)) :=
    isCompact_univ_pi fun p => isCompact_Icc
  obtain ⟨l, -, ψ, hψ, hl⟩ := hK.tendsto_subseq (x := fun n p => a n p.1 (q p))
    fun n p _ => abs_le.1 (hB p.1 n _ (hq p))
  rw [tendsto_pi_nhds] at hl
  refine ⟨ψ, hψ, fun k t ht => ?_⟩
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := he k (ε / 4) (by positivity)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - δ < t by linarith)
  have hr3 : |q (k, r) - t| ≤ δ := by
    simp only [q]
    rw [abs_le]
    have : min T (r : ℝ) = r := min_eq_right (by linarith [ht.2])
    rw [this]
    constructor
    · linarith [le_max_right 0 (r : ℝ)]
    · have : max 0 (r : ℝ) ≤ t := max_le ht.1 hr2.le
      linarith
  have h2 := (hl (k, r)).cauchySeq
  rw [Metric.cauchySeq_iff'] at h2
  obtain ⟨N, hN⟩ := h2 (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  have h4 := h1 (ψ n) t ht (q (k, r)) (hq _) hr3
  have h5 := h1 (ψ N) t ht (q (k, r)) (hq _) hr3
  simp only [Function.comp_apply] at h3
  rw [abs_lt] at h3 ⊢
  rw [abs_le] at h4 h5
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {J : V →L[ℝ] H}

omit [CompleteSpace V] [CompleteSpace H] in
private theorem cpt_ei (G : Eig J) (i : G.ι) (x : H) : |⟪G.e i, x⟫| ≤ ‖x‖ :=
  (abs_real_inner_le_norm _ _).trans_eq (by rw [G.e.orthonormal.1 i, one_mul])

omit [CompleteSpace V] [CompleteSpace H] in
/-- Pointwise convergence of the coefficients and a bound in `L²(0, T; V)` give strong
convergence in `L²(0, T; H)` to the weak limit. -/
private theorem cpt_strong [IsFiniteMeasure τ] (G : Eig J) {u : ℕ → α → V} {u' : α → V}
    (hu : ∀ n, MemLp (u n) 2 τ) (hu' : MemLp u' 2 τ) (hw : cpt_Wk τ u u') {C : ℝ}
    (hC : ∀ n, ∫ t, ‖u n t - u' t‖ ^ 2 ∂τ ≤ C) {B : ℝ} (hB : ∀ n, ∀ᵐ t ∂τ, ‖J (u n t)‖ ≤ B)
    (hl : ∀ i, ∀ᵐ t ∂τ, ∃ l, Tendsto (fun n => ⟪G.e i, J (u n t)⟫) atTop (𝓝 l)) :
    Tendsto (fun n => ∫ t, ‖J (u n t - u' t)‖ ^ 2 ∂τ) atTop (𝓝 0) := by
  have hl : ∀ i, ∀ᵐ t ∂τ, Tendsto (fun n => ⟪G.e i, J (u n t)⟫) atTop
      (𝓝 ⟪G.e i, J (u' t)⟫) := by
    intro i
    have hm : ∀ n, AEStronglyMeasurable (fun t => ⟪G.e i, J (u n t)⟫) τ := fun n =>
      aestronglyMeasurable_const.inner (J.comp_memLp' (hu n)).aestronglyMeasurable
    obtain ⟨c, hcm, hc⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae hm (hl i)
    have hbd : ∀ n, ∀ᵐ t ∂τ, ‖⟪G.e i, J (u n t)⟫‖ ≤ B := by
      intro n
      filter_upwards [hB n] with t ht
      exact (cpt_ei G i _).trans ht
    have hcb : ∀ᵐ t ∂τ, ‖c t‖ ≤ B := by
      filter_upwards [hc, ae_all_iff.2 hbd] with t h1 h2
      exact le_of_tendsto h1.norm (.of_forall h2)
    have hci : Integrable c τ := Integrable.of_bound hcm.aestronglyMeasurable B hcb
    have hu'i : Integrable (fun t => ⟪G.e i, J (u' t)⟫) τ :=
      cpt_inner_int (memLp_const _) (J.comp_memLp' hu')
    have hkey : c =ᵐ[τ] fun t => ⟪G.e i, J (u' t)⟫ := by
      refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hci hu'i fun A hA _ => ?_
      have h1 := hw (A.indicator fun _ => G.w i) ((memLp_const _).indicator hA.nullMeasurableSet)
      have h2 : ∀ z : α → V, ∫ t, ⟪z t, A.indicator (fun _ => G.w i) t⟫ ∂τ =
          G.lam i * ∫ t in A, ⟪G.e i, J (z t)⟫ ∂τ := by
        intro z
        rw [← integral_const_mul, ← integral_indicator hA]
        refine integral_congr_ae (.of_forall fun t => ?_)
        by_cases ht : t ∈ A
        · simp only [indicator_of_mem ht]
          rw [real_inner_comm, G.inner_w]
        · simp only [indicator_of_notMem ht, inner_zero_right]
      simp only [h2] at h1
      have h3 : Tendsto (fun n => ∫ t in A, ⟪G.e i, J (u n t)⟫ ∂τ) atTop
          (𝓝 (∫ t in A, c t ∂τ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => (hm n).restrict)
          (integrable_const _) (fun n => ae_restrict_of_ae (hbd n)) (ae_restrict_of_ae hc)
      have h4 := tendsto_nhds_unique h1 (h3.const_mul (G.lam i))
      exact (mul_left_cancel₀ (G.lam_pos i).ne' h4).symm
    filter_upwards [hc, hkey] with t h1 h2
    rwa [h2] at h1
  have hC0 : 0 ≤ C := (integral_nonneg fun t => sq_nonneg _).trans (hC 0)
  have hd : ∀ n, MemLp (fun t => u n t - u' t) 2 τ := fun n => (hu n).sub hu'
  have hJd : ∀ n, MemLp (fun t => J (u n t - u' t)) 2 τ := fun n => J.comp_memLp' (hd n)
  have hci : ∀ i, Tendsto (fun n => ∫ t, ⟪G.e i, J (u n t - u' t)⟫ ^ 2 ∂τ) atTop (𝓝 0) := by
    intro i
    have h0 : (0 : ℝ) = ∫ t, (0 : ℝ) ∂τ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * B) ^ 2)
      (fun n => ((aestronglyMeasurable_const.inner (hJd n).aestronglyMeasurable).pow 2))
      (integrable_const _)
      (fun n => ?_) ?_
    · filter_upwards [hB n, ae_all_iff.2 hB, hl i] with t h1 h2 h3
      have h4 : |⟪G.e i, J (u' t)⟫| ≤ B := by
        exact le_of_tendsto h3.abs (.of_forall fun m => (cpt_ei G i _).trans (h2 m))
      have h5 := (cpt_ei G i _).trans h1
      rw [map_sub, inner_sub_right, norm_pow, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_le] at h4 h5 ⊢
      constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
    · filter_upwards [hl i] with t h3
      have h4 : Tendsto (fun n => ⟪G.e i, J (u n t)⟫ - ⟪G.e i, J (u' t)⟫) atTop (𝓝 0) := by
        simpa using h3.sub_const ⟪G.e i, J (u' t)⟫
      have h5 := h4.pow 2
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h5
      refine h5.congr fun n => ?_
      rw [map_sub, inner_sub_right]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Λ : ℝ := 4 * (C + 1) / ε
  have hΛ : 0 < Λ := by positivity
  let F := (G.finite Λ).toFinset
  have hF : ∀ i ∉ F, Λ < G.lam i := fun i hi => by simpa [F] using hi
  have hs : Tendsto (fun n => ∑ i ∈ F, ∫ t, ⟪G.e i, J (u n t - u' t)⟫ ^ 2 ∂τ) atTop (𝓝 0) := by
    have := tendsto_finsetSum F fun i _ => hci i
    simpa using this
  rw [Metric.tendsto_atTop] at hs
  obtain ⟨N, hN⟩ := hs (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  rw [abs_of_nonneg (integral_nonneg fun t => sq_nonneg _)]
  have h2 := (abs_lt.1 h1).2
  have hint : ∀ i, Integrable (fun t => ⟪G.e i, J (u n t - u' t)⟫ ^ 2) τ := fun i => by
    refine (((cpt_sq_int (hJd n)).mono' ((aestronglyMeasurable_const.inner
      (hJd n).aestronglyMeasurable).pow 2)) (.of_forall fun t => ?_))
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (cpt_ei G i _) 2
  have h3 : ∫ t, ‖J (u n t - u' t)‖ ^ 2 ∂τ ≤
      (∑ i ∈ F, ∫ t, ⟪G.e i, J (u n t - u' t)⟫ ^ 2 ∂τ) + Λ⁻¹ * ∫ t, ‖u n t - u' t‖ ^ 2 ∂τ := by
    rw [← integral_finsetSum F fun i _ => hint i, ← integral_const_mul, ← integral_add
      (integrable_finsetSum F fun i _ => hint i) ((cpt_sq_int (hd n)).const_mul _)]
    exact integral_mono (cpt_sq_int (hJd n)) ((integrable_finsetSum F fun i _ => hint i).add
      ((cpt_sq_int (hd n)).const_mul _)) fun t => Eig.split_le G hΛ hF _
  have h4 : Λ⁻¹ * ∫ t, ‖u n t - u' t‖ ^ 2 ∂τ ≤ ε / 4 := by
    calc Λ⁻¹ * ∫ t, ‖u n t - u' t‖ ^ 2 ∂τ ≤ Λ⁻¹ * (C + 1) := by
          gcongr; linarith [hC n]
      _ = ε / 4 := by simp only [Λ]; field_simp
  linarith

omit [InnerProductSpace ℝ X] in
private theorem cpt_sub_sq {a b : α → X} (ha : MemLp a 2 τ) (hb : MemLp b 2 τ) :
    ∫ t, ‖a t - b t‖ ^ 2 ∂τ ≤ 2 * ((∫ t, ‖a t‖ ^ 2 ∂τ) + ∫ t, ‖b t‖ ^ 2 ∂τ) := by
  rw [← integral_add (cpt_sq_int ha) (cpt_sq_int hb), ← integral_const_mul]
  refine integral_mono (cpt_sq_int (ha.sub hb))
    (((cpt_sq_int ha).add (cpt_sq_int hb)).const_mul 2) fun t => ?_
  have h1 := norm_sub_le (a t) (b t)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  change _ ≤ 2 * (‖a t‖ ^ 2 + ‖b t‖ ^ 2)
  nlinarith [sq_nonneg (‖a t‖ - ‖b t‖)]

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
private theorem cpt_prod_zero {A : ℕ → α → X} {B : ℕ → α → Y} (hA : ∀ n, MemLp (A n) 2 τ)
    (hB : ∀ n, MemLp (B n) 2 τ) {C : ℝ} (hC : ∀ n, ∫ t, ‖A n t‖ ^ 2 ∂τ ≤ C)
    (h0 : Tendsto (fun n => ∫ t, ‖B n t‖ ^ 2 ∂τ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, ‖A n t‖ * ‖B n t‖ ∂τ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => √C * √(∫ t, ‖B n t‖ ^ 2 ∂τ)) atTop (𝓝 0) := by
    have := (h0.sqrt).const_mul (√C)
    simpa using this
  refine squeeze_zero (fun n => integral_nonneg fun t => by positivity) (fun n => ?_) h1
  refine (cpt_cs_mul (hA n) (hB n)).2.trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hC n)) (Real.sqrt_nonneg _)

omit [InnerProductSpace ℝ X] in
private theorem cpt_ae {w : ℕ → α → X} (hw : ∀ n, MemLp (w n) 2 τ)
    (h0 : Tendsto (fun n => ∫ t, ‖w n t‖ ^ 2 ∂τ) atTop (𝓝 0)) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∀ᵐ t ∂τ, Tendsto (fun n => w (ρ n) t) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ, h1⟩ := ae_sub (μ := τ) (f := fun n t => ‖w n t‖) (f₀ := fun _ => 0) (by
    simp only [sub_zero]
    have h2 : ∀ n, eLpNorm (fun t => ‖w n t‖) 2 τ = ENNReal.ofReal (√(∫ t, ‖w n t‖ ^ 2 ∂τ)) :=
      fun n => eLp_sqrt (hw n).norm
    simp only [h2]
    have h3 := ENNReal.tendsto_ofReal h0.sqrt
    simpa using h3)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [h1] with t ht
  exact tendsto_zero_iff_norm_tendsto_zero.2 ht

private theorem cpt_rel {u : ℕ → α → V} {u' : α → V} {f : ℕ → α → H} {f' : α → H}
    (hu' : MemLp u' 2 τ) (hf' : MemLp f' 2 τ) (hu : cpt_Wk τ u u') (hf : cpt_Wk τ f f')
    (he : ∀ n, ∀ᵐ t ∂τ, ∀ ζ, ⟪u n t, ζ⟫ = ⟪f n t, J ζ⟫) :
    ∀ᵐ t ∂τ, ∀ ζ, ⟪u' t, ζ⟫ = ⟪f' t, J ζ⟫ := by
  have hd : MemLp (fun t => u' t - J.adjoint (f' t)) 2 τ :=
    hu'.sub (J.adjoint.comp_memLp' hf')
  have h1 := hu _ hd
  have h2 := hf _ (J.comp_memLp' hd)
  have h3 : ∀ n, ∫ t, ⟪u n t, u' t - J.adjoint (f' t)⟫ ∂τ =
      ∫ t, ⟪f n t, (J ∘ fun t => u' t - J.adjoint (f' t)) t⟫ ∂τ := fun n =>
    integral_congr_ae (by filter_upwards [he n] with t ht; exact ht _)
  simp only [h3] at h1
  have h4 := tendsto_nhds_unique h1 h2
  have h5 : ∫ t, ‖u' t - J.adjoint (f' t)‖ ^ 2 ∂τ = 0 := by
    have e1 : ∀ t, ‖u' t - J.adjoint (f' t)‖ ^ 2 = ⟪u' t, u' t - J.adjoint (f' t)⟫ -
        ⟪f' t, (J ∘ fun t => u' t - J.adjoint (f' t)) t⟫ := fun t => by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
      rfl
    simp only [e1]
    rw [integral_sub (cpt_inner_int hu' hd) (cpt_inner_int hf' (J.comp_memLp' hd)), h4, sub_self]
  rw [integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) (cpt_sq_int hd)] at h5
  filter_upwards [h5] with t ht ζ
  have h6 : u' t - J.adjoint (f' t) = 0 := by
    simpa using ht
  rw [sub_eq_zero.1 h6, ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace V] [CompleteSpace H] in
private theorem cpt_Vstrong {u : ℕ → α → V} {u' : α → V} {f : ℕ → α → H} {f' : α → H}
    (hu : ∀ n, MemLp (u n) 2 τ) (hu' : MemLp u' 2 τ) (hf : ∀ n, MemLp (f n) 2 τ)
    (hf' : MemLp f' 2 τ) (he : ∀ n, ∀ᵐ t ∂τ, ∀ ζ, ⟪u n t, ζ⟫ = ⟪f n t, J ζ⟫)
    (he' : ∀ᵐ t ∂τ, ∀ ζ, ⟪u' t, ζ⟫ = ⟪f' t, J ζ⟫) {C : ℝ}
    (hC : ∀ n, ∫ t, ‖f n t - f' t‖ ^ 2 ∂τ ≤ C)
    (h0 : Tendsto (fun n => ∫ t, ‖J (u n t - u' t)‖ ^ 2 ∂τ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, ‖u n t - u' t‖ ^ 2 ∂τ) atTop (𝓝 0) := by
  have hJ : ∀ n, MemLp (fun t => J (u n t - u' t)) 2 τ := fun n =>
    J.comp_memLp' ((hu n).sub hu')
  have hF : ∀ n, MemLp (fun t => f n t - f' t) 2 τ := fun n => (hf n).sub hf'
  have h1 := cpt_prod_zero hF hJ hC h0
  refine squeeze_zero (fun n => integral_nonneg fun t => by positivity) (fun n => ?_) h1
  refine integral_mono_ae (cpt_sq_int ((hu n).sub hu')) (cpt_cs_mul (hF n) (hJ n)).1 ?_
  filter_upwards [he n, he'] with t h2 h3
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, h2, h3, ← inner_sub_left]
  exact real_inner_le_norm _ _

end

section

private theorem cpt_ab {S : Measure (E 2)} (a b : Lp ℝ 2 S) : Integrable
    (fun x => |a x| * |b x|) S ∧
    ∫ x, |a x| * |b x| ∂S ≤ ‖a‖ * ‖b‖ := by
  have h1 := cpt_cs_mul (Lp.memLp a) (Lp.memLp b)
  simp only [Real.norm_eq_abs, sq_abs] at h1
  rwa [← sob_norm_sq (.refl _ a), ← sob_norm_sq (.refl _ b), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at h1

private theorem cpt_G_le (h : H1 Ω V) (i : Fin 2) (z : V) : ‖h.G i z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h1 := h.inner_eq z z
  simp only [real_inner_self_eq_norm_sq, Fin.sum_univ_two] at h1
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    linarith [sq_nonneg ‖h.J z‖, sq_nonneg ‖h.G 0 z‖, sq_nonneg ‖h.G 1 z‖]

private theorem cpt_yg {δ : ℝ} (hδ : 0 < δ) (a x : ℝ) : a * x ≤ δ * x ^ 2 + a ^ 2 / (4 * δ) := by
  have h1 : δ * x ^ 2 + a ^ 2 / (4 * δ) - a * x = (2 * δ * x - a) ^ 2 / (4 * δ) := by
    field_simp; ring
  have h2 : 0 ≤ (2 * δ * x - a) ^ 2 / (4 * δ) := by positivity
  linarith

private theorem cpt_ar {R η C₀ W O C f m s u v₀ v₁ q : ℝ} (hη : 0 < η) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hC₀ : 0 ≤ C₀) (hf : f ^ 2 ≤ C₀) (hu : u ^ 2 ≤ C₀ + s ^ 2) (hq : q ^ 2 ≤ (1 + C₀) * u) :
    R * (3 * W * (f + m + s + O) + C * q * (v₀ + v₁)) ≤ η * (m ^ 2 + s ^ 2 + (v₀ ^ 2 + v₁ ^ 2)) +
      (3 * R * W * (1 + C₀ + O) + 3 * ((3 * R * W) ^ 2 / (4 * η)) +
        η / 2 * C₀ + ((R * C) ^ 2 * (1 + C₀) / (2 * η)) ^ 2 / (2 * η)) := by
  have a1 := cpt_yg hη (3 * R * W) m
  have a2 := cpt_yg (half_pos hη) (3 * R * W) s
  have a3 := cpt_yg hη (R * C * q) v₀
  have a4 := cpt_yg hη (R * C * q) v₁
  have a5 := cpt_yg (half_pos hη) ((R * C) ^ 2 * (1 + C₀) / (2 * η)) u
  have a6 : 3 * R * W * f ≤ 3 * R * W * (1 + C₀) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have a7 : (R * C * q) ^ 2 / (4 * η) ≤ (R * C) ^ 2 * ((1 + C₀) * u) / (4 * η) := by
    rw [mul_pow]; gcongr
  have e1 : (3 * R * W) ^ 2 / (4 * (η / 2)) = 2 * ((3 * R * W) ^ 2 / (4 * η)) := by
    field_simp
  have e2 : (R * C) ^ 2 * (1 + C₀) / (2 * η) * u =
      2 * ((R * C) ^ 2 * ((1 + C₀) * u) / (4 * η)) := by field_simp; ring
  have e3 : 4 * (η / 2) = 2 * η := by ring
  rw [e1] at a2
  rw [e2, e3] at a5
  nlinarith [mul_le_mul_of_nonneg_left hu (half_pos hη).le, sq_nonneg s, sq_nonneg v₀]

private theorem cpt_gen (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (w : V) (gw : Fin 2 → V)
    (hw : Reg2 h w gw) {R η C₀ : ℝ} (hR : 0 ≤ R) (hη : 0 < η) (hC₀ : 0 ≤ C₀) :
    ∃ B : ℝ, ∀ (f : E 2 → ℝ) (φ μ σ u : V) (v : Fin 2 → L2 Ω), ‖φ‖ ^ 2 ≤ C₀ →
      ‖h.J u‖ ^ 2 ≤ C₀ → ‖u‖ ^ 2 ≤ C₀ + ‖σ‖ ^ 2 → (∀ᵐ x ∂(volume.restrict Ω), |f x| ≤
        R * ((|h.G 0 φ x| + |h.G 0 μ x| + |h.G 0 σ x|) * |h.G 0 w x| +
        (|h.G 1 φ x| + |h.G 1 μ x| + |h.G 1 σ x|) * |h.G 1 w x| +
        (|h.J φ x| + |h.J μ x| + |h.J σ x| + 1) * |h.J w x| +
        (|h.J u x * h.G 0 w x| * |v 0 x| + |h.J u x * h.G 1 w x| * |v 1 x|))) →
      |∫ x in Ω, f x| ≤ η * (‖μ‖ ^ 2 + ‖σ‖ ^ 2 + (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) + B := by
  obtain ⟨C, hC, hP⟩ := mul_l2 hΩ h (ε := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨_, fun f φ μ σ u v hφ hu hσ hf => le_trans ?_ (cpt_ar (C := C * (‖gw 0‖ + ‖gw 1‖))
    (O := ‖h.one‖) (q := ‖h.J u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ)) hη hR (norm_nonneg w) hC₀ hφ
    hσ ?_)⟩
  swap
  · rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
    gcongr
    nlinarith
  have hQ : ∀ i, ∃ Q : L2 Ω, (Q =ᵐ[volume.restrict Ω] fun x => h.J u x * h.G i w x) ∧
      ‖Q‖ ≤ C * (‖gw 0‖ + ‖gw 1‖) * (‖h.J u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ)) := fun i => by
    obtain ⟨h2, h3⟩ := hP (gw i) u
    simp only [hw i, mul_comm (h.G i w _)] at h2 h3
    refine ⟨h2.toLp _, h2.coeFn_toLp, ?_⟩
    rw [← sob_norm_sq h2.coeFn_toLp] at h3
    refine (abs_le_of_sq_le_sq' h3 (by positivity)).2.trans ?_
    have h6 : ‖gw i‖ ≤ ‖gw 0‖ + ‖gw 1‖ := by fin_cases i <;> simp
    norm_num
    gcongr
  choose Q hQ1 hQ2 using hQ
  let z : Fin 4 → V := ![φ, μ, σ, h.one]
  let e : V → E 2 → ℝ := fun y x => |h.G 0 y x| * |h.G 0 w x| + |h.G 1 y x| * |h.G 1 w x| +
    |h.J y x| * |h.J w x|
  have ie : ∀ y, Integrable (e y) (volume.restrict Ω) ∧ ∫ x in Ω, e y x ≤ 3 * ‖w‖ * ‖y‖ := by
    intro y
    have i0 := cpt_ab (h.G 0 y) (h.G 0 w)
    have i1 := cpt_ab (h.G 1 y) (h.G 1 w)
    have i2 := cpt_ab (h.J y) (h.J w)
    refine ⟨(i0.1.add i1.1).add i2.1, ?_⟩
    have k : ∀ a b : L2 Ω, ‖a‖ ≤ ‖y‖ → ‖b‖ ≤ ‖w‖ → ‖a‖ * ‖b‖ ≤ ‖y‖ * ‖w‖ := fun a b h1 h2 => by
      gcongr
    have j := k _ _ (cpt_G_le h 0 y) (cpt_G_le h 0 w)
    have j1 := k _ _ (cpt_G_le h 1 y) (cpt_G_le h 1 w)
    have j2 := k _ _ (sob_J_le h y) (sob_J_le h w)
    rw [show ∫ x in Ω, e y x = _ from integral_add (i0.1.add i1.1) i2.1]
    rw [integral_add i0.1 i1.1]
    linarith [i0.2, i1.2, i2.2]
  have iq := fun i => cpt_ab (Q i) (v i)
  have ha : Integrable (fun x => ∑ k, e (z k) x) (volume.restrict Ω) :=
    integrable_finsetSum _ fun k _ => (ie _).1
  have hb : Integrable (fun x => ∑ i, |Q i x| * |v i x|) (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => (iq i).1
  have h1 := norm_integral_le_of_norm_le ((ha.add hb).const_mul R) (f := f) (by
    filter_upwards [hf, h.one_J, hQ1 0, hQ1 1] with x h1 h2 h3 h4
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hR)
    simp only [Pi.add_apply, Fin.sum_univ_four, Fin.sum_univ_two, z, e, h3, h4, h2, abs_one,
      Matrix.cons_val]
    have : 0 ≤ |h.G 0 h.one x| * |h.G 0 w x| + |h.G 1 h.one x| * |h.G 1 w x| := by positivity
    linarith)
  refine h1.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hR
  simp only [Pi.add_apply]
  rw [integral_add ha hb, integral_finsetSum _ fun k _ => (ie _).1,
    integral_finsetSum _ fun i _ => (iq i).1, Fin.sum_univ_four, Fin.sum_univ_two]
  have k := fun i => (iq i).2.trans (mul_le_mul_of_nonneg_right (hQ2 i) (norm_nonneg (v i)))
  simp only [z, Matrix.cons_val]
  linarith [(ie φ).2, (ie μ).2, (ie σ).2, (ie h.one).2, k 0, k 1]

private theorem cpt_src {R L T φ σ μ : ℝ} (hL : |L| ≤ R * (1 + |φ| + |σ|)) (hT : |T| ≤ R) :
    |L - T * μ| ≤ R * (|φ| + |μ| + |σ| + 1) := by
  have h1 : |T * μ| ≤ R * |μ| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hT (abs_nonneg _)
  linarith [abs_sub L (T * μ)]

private theorem cpt_pt {R a a₀ a₁ g s p₀ p₁ w₀ w₁ w u v₀ v₁ : ℝ} (hR : 1 ≤ R)
    (h0 : |a * p₀| ≤ R * a₀)
    (h1 : |a * p₁| ≤ R * a₁) (hg : |g| ≤ R * s) :
    |-(a * (p₀ * w₀ + p₁ * w₁)) + g * w + u * (v₀ * w₀ + v₁ * w₁)| ≤
      R * (a₀ * |w₀| + a₁ * |w₁| + s * |w| + (|u * w₀| * |v₀| + |u * w₁| * |v₁|)) := by
  have k : ∀ {x y z : ℝ}, |x| ≤ R * y → |x * z| ≤ R * y * |z| := fun hx => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have e : -(a * (p₀ * w₀ + p₁ * w₁)) + g * w + u * (v₀ * w₀ + v₁ * w₁) =
      -(a * p₀ * w₀ + a * p₁ * w₁) + g * w + (u * w₀ * v₀ + u * w₁ * v₁) := by ring
  rw [e]
  have k0 := k (z := w₀) h0
  have k1 := k (z := w₁) h1
  have k2 := k (z := w) hg
  have k3 : |u * w₀ * v₀ + u * w₁ * v₁| ≤ R * (|u * w₀| * |v₀| + |u * w₁| * |v₁|) := by
    refine ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul (u * w₁)])).trans ?_
    exact le_mul_of_one_le_left (by positivity) hR
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg]
  linarith [abs_add_le (a * p₀ * w₀) (a * p₁ * w₁)]

private theorem cpt_Fphi (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) {χ₁ : ℝ}
    (hc : CoefficientAssumptions M χ₁) (w : V) (gw : Fin 2 → V) (hw : Reg2 h w gw) {C₀ η : ℝ}
    (hC₀ : 0 ≤ C₀) (hη : 0 < η) : ∃ B : ℝ, ∀ (φ μ σ : V) (v : Fin 2 → L2 Ω), ‖φ‖ ^ 2 ≤ C₀ →
      |Fphi h M φ μ σ v w| ≤ η * (‖μ‖ ^ 2 + ‖σ‖ ^ 2 + (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) + B := by
  obtain ⟨-, -, -, -, -, -, ⟨m₀, m₁, n₀, n₁, hm₀, hm₁, -, -, hmn⟩, -, -, -, -, -, -, R₀, -, -, hR₀,
    -, -, hΘ, -⟩ := hc
  obtain ⟨B, h1⟩ := cpt_gen hΩ h w gw hw (R := m₁ + R₀ + 1) (by positivity) hη hC₀
  refine ⟨B, fun φ μ σ v hφ => h1 _ φ μ σ φ v hφ ((pow_le_pow_left₀ (norm_nonneg _)
    (sob_J_le h φ) 2).trans hφ) (by linarith [sq_nonneg ‖σ‖]) (.of_forall fun x => ?_)⟩
  simp only [Fin.sum_univ_two]
  have hm : ∀ i, |M.m (h.J φ x) * h.G i μ x| ≤
      (m₁ + R₀ + 1) * (|h.G i φ x| + |h.G i μ x| + |h.G i σ x|) := fun i => by
    rw [abs_mul, abs_of_nonneg (hm₀.le.trans (hmn _).1)]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · linarith [(hmn (h.J φ x)).2.1]
    · linarith [abs_nonneg (h.G i φ x), abs_nonneg (h.G i σ x)]
  exact cpt_pt (by linarith) (hm 0) (hm 1) ((cpt_src (hΘ _ _).2.2.2.1 (hΘ _ _).2.1).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

private theorem cpt_Fsig (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) {χ₁ : ℝ} (L : ℝ)
    (hc : CoefficientAssumptions M χ₁) (w : V) (gw : Fin 2 → V) (hw : Reg2 h w gw) {C₀ η : ℝ}
    (hC₀ : 0 ≤ C₀) (hη : 0 < η) : ∃ B : ℝ, ∀ χ b, 0 < χ → χ ≤ χ₁ → 0 < b → b ≤ L →
      ∀ (φ μ σ : V) (v : Fin 2 → L2 Ω) (β : E 2 → ℝ), MemLp β 2 (surfaceMeasure Ω) →
      ‖φ‖ ^ 2 ≤ C₀ → ‖h.J σ‖ ^ 2 ≤ C₀ → |Fsig h M χ b φ μ σ v β w| ≤
        2 * η * (‖μ‖ ^ 2 + ‖σ‖ ^ 2 + (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) +
          ∫ x, β x ^ 2 ∂(surfaceMeasure Ω)) + B := by
  obtain ⟨-, -, hD, hχ₁, -, -, ⟨m₀, m₁, n₀, n₁, -, -, hn₀, hn₁, hmn⟩, -, -, -, -, -, -, R₀, -, -,
    hR₀, -, -, hΘ, -⟩ := hc
  obtain ⟨B, h1⟩ := cpt_gen hΩ h w gw hw (R := n₁ * (M.D + χ₁) + R₀ + 1) (by positivity) hη hC₀
  refine ⟨B + (L * ‖h.Tr w‖) ^ 2 / (4 * η) + (L * ‖h.Tr w‖ * ‖h.Tr‖) ^ 2 / (4 * η),
    fun χ b hχ hχ1 hb hbL φ μ σ v β hβ hφ hσ => ?_⟩
  have h2 := h1 (fun x => -(M.n (h.J φ x) * ∑ i, (M.D * h.G i σ x - χ * h.G i φ x) *
      h.G i w x) - M.S (h.J φ x) (h.J μ x) (h.J σ x) * h.J w x + h.J σ x * ∑ i, v i x * h.G i w x)
    φ μ σ σ v hφ hσ (by linarith) (.of_forall fun x => by
      simp only [Fin.sum_univ_two]
      have hm : ∀ i, |M.n (h.J φ x) * (M.D * h.G i σ x - χ * h.G i φ x)| ≤
          (n₁ * (M.D + χ₁) + R₀ + 1) * (|h.G i φ x| + |h.G i μ x| + |h.G i σ x|) := fun i => by
        have k1 : |M.D * h.G i σ x - χ * h.G i φ x| ≤
            (M.D + χ₁) * (|h.G i φ x| + |h.G i μ x| + |h.G i σ x|) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hD, abs_of_pos hχ]
          nlinarith [abs_nonneg (h.G i φ x), abs_nonneg (h.G i μ x), abs_nonneg (h.G i σ x),
            mul_nonneg hD.le (abs_nonneg (h.G i φ x)), mul_nonneg hD.le (abs_nonneg (h.G i μ x)),
            mul_nonneg hχ₁.le (abs_nonneg (h.G i σ x)), mul_nonneg hχ₁.le (abs_nonneg (h.G i μ x))]
        rw [abs_mul, abs_of_nonneg (hn₀.le.trans (hmn _).2.2.1)]
        refine (mul_le_mul (hmn _).2.2.2 k1 (abs_nonneg _) hn₁.le).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have k3 := cpt_pt (w₀ := h.G 0 w x) (w₁ := h.G 1 w x) (w := h.J w x) (u := h.J σ x)
        (v₀ := v 0 x) (v₁ := v 1 x) (R := n₁ * (M.D + χ₁) + R₀ + 1)
        (by linarith [mul_pos hn₁ (add_pos hD hχ₁)]) (hm 0) (hm 1)
        (g := -M.S (h.J φ x) (h.J μ x) (h.J σ x)) (by
          rw [abs_neg]
          exact (cpt_src (hΘ _ _).2.2.2.2 (hΘ _ _).2.2.1).trans (mul_le_mul_of_nonneg_right
            (by linarith [mul_pos hn₁ (add_pos hD hχ₁)]) (by positivity)))
      rwa [neg_mul (M.S _ _ _), ← sub_eq_add_neg] at k3)
  have hβn := sob_norm_sq hβ.coeFn_toLp
  set β' := hβ.toLp β
  have e1 := cpt_ab (β' - h.Tr σ) (h.Tr w)
  have e2 := norm_integral_le_of_norm_le (f := fun x => b * (β x - h.Tr σ x) * h.Tr w x)
    (e1.1.const_mul b) (by
      filter_upwards [Lp.coeFn_sub β' (h.Tr σ), hβ.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2, norm_mul, norm_mul, Real.norm_of_nonneg hb.le, mul_assoc]
      rfl)
  rw [Real.norm_eq_abs, integral_const_mul] at e2
  have e3 : ‖β' - h.Tr σ‖ ≤ ‖β'‖ + ‖h.Tr‖ * ‖σ‖ :=
    (norm_sub_le _ _).trans (by linarith [h.Tr.le_opNorm σ])
  have e5 := e2.trans (mul_le_mul hbL (e1.2.trans (mul_le_mul_of_nonneg_right e3
    (norm_nonneg (h.Tr w)))) (integral_nonneg fun x => by positivity) (hb.le.trans hbL))
  have y1 := cpt_yg hη (L * ‖h.Tr w‖) ‖β'‖
  have y2 := cpt_yg hη (L * ‖h.Tr w‖ * ‖h.Tr‖) ‖σ‖
  rw [Fsig, ← hβn]
  refine (abs_add_le _ _).trans ((add_le_add h2 e5).trans ?_)
  have p : 0 ≤ η * (‖μ‖ ^ 2 + (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) + ‖β'‖ ^ 2) := by positivity
  linear_combination y1 + y2 + p

end

section

variable [CompleteSpace V]

private theorem cpt_psi_growth (M : Model 2) {χ₁ : ℝ} (hc : CoefficientAssumptions M χ₁) :
    Continuous (deriv M.Ψ) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv M.Ψ t| ≤ C * (1 + |t| ^ 5) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hΨ, -, R₀, R₁, R₂, -, -, -, -, -, -, hcase⟩ := hc
  have hd1 : ContDiff ℝ 1 (deriv M.Ψ) := by
    have h2 : ContDiff ℝ (1 + 1) M.Ψ := by norm_num; exact hΨ
    exact (contDiff_succ_iff_deriv.1 h2).2.2
  have hdd : Differentiable ℝ (deriv M.Ψ) := hd1.differentiable (by norm_num)
  refine ⟨hd1.continuous, ?_⟩
  have hp : ∀ t : ℝ, |t| ≤ 1 + |t| ^ 5 := by
    intro t
    rcases le_total |t| 1 with h | h
    · have := pow_nonneg (abs_nonneg t) 5; linarith
    · have := le_self_pow₀ h (show (5 : ℕ) ≠ 0 by norm_num); linarith
  rcases hcase with ⟨R₃, R₄, -, hR₄, h⟩ | ⟨R₅, R₆, q, -, hR₆, hq0, hq, -, h⟩
  · refine ⟨2 * R₄, by positivity, fun t => (h t).2.1.trans ?_⟩
    have := hp t
    have h5 := pow_nonneg (abs_nonneg t) 5
    nlinarith
  · refine ⟨|deriv M.Ψ 0| + 3 * R₆, by positivity, fun t => ?_⟩
    have hb : ∀ s ∈ Icc (-|t|) |t|, ‖deriv (deriv M.Ψ) s‖ ≤ R₆ * (2 + |t| ^ 4) := by
      intro s hs
      have hs' : |s| ≤ |t| := abs_le.2 hs
      refine (h s).trans ?_
      have : |s| ^ q ≤ 1 + |t| ^ 4 := by
        refine (Real.rpow_le_rpow (abs_nonneg _) hs' hq0).trans ?_
        rcases le_total |t| 1 with h1 | h1
        · have k := Real.rpow_le_one (abs_nonneg t) h1 hq0
          have := pow_nonneg (abs_nonneg t) 4
          linarith
        · have k := Real.rpow_le_rpow_of_exponent_le h1 hq.le
          have k2 : |t| ^ (4 : ℝ) = |t| ^ 4 := by
            rw [← Real.rpow_natCast]; norm_num
          rw [k2] at k; linarith
      nlinarith
    have h1 := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hdd s) hb (x := 0) (y := t)
      ⟨by linarith [abs_nonneg t], abs_nonneg t⟩ ⟨neg_abs_le t, le_abs_self t⟩
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 : |deriv M.Ψ t| ≤ |deriv M.Ψ 0| + |deriv M.Ψ t - deriv M.Ψ 0| := by
      have := abs_add_le (deriv M.Ψ 0) (deriv M.Ψ t - deriv M.Ψ 0)
      simpa using this
    have h3 := hp t
    have h5 := pow_nonneg (abs_nonneg t) 5
    have h6 : (2 + |t| ^ 4) * |t| ≤ 3 * (1 + |t| ^ 5) := by
      have : (2 + |t| ^ 4) * |t| = 2 * |t| + |t| ^ 5 := by ring
      rw [this]; linarith
    have h7 := mul_le_mul_of_nonneg_left h6 hR₆.le
    have h8 := abs_nonneg (deriv M.Ψ 0)
    nlinarith

omit [CompleteSpace V] in
private theorem cpt_psi (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) {χ₁ : ℝ}
    (hc : CoefficientAssumptions M χ₁) (C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : V, ‖φ‖ ^ 2 ≤ C₀ → ∃ P : L2 Ω,
      (P =ᵐ[volume.restrict Ω] fun x => deriv M.Ψ (h.J φ x)) ∧ ‖P‖ ≤ C := by
  obtain ⟨hcont, C, hC, h1⟩ := cpt_psi_growth M hc
  obtain ⟨D, hD, h2⟩ := gn_pow hΩ h 5 (by norm_num)
  have := (finite_measures hΩ).1
  refine ⟨√(2 * C ^ 2 * ((volume.restrict Ω).real univ + D * C₀ ^ 5)), Real.sqrt_nonneg _,
    fun φ hφ => ?_⟩
  obtain ⟨h3, h4⟩ := h2 φ
  have hm : AEStronglyMeasurable (fun x => deriv M.Ψ (h.J φ x)) (volume.restrict Ω) :=
    hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hi : Integrable (fun x => h.J φ x ^ (2 * 5)) (volume.restrict Ω) := by
    have := (sob_hup hΩ h 5 (by norm_num) φ).integrable_sq
    simpa only [← pow_mul] using this
  have hbd : ∀ x, deriv M.Ψ (h.J φ x) ^ 2 ≤ 2 * C ^ 2 * (1 + h.J φ x ^ (2 * 5)) := by
    intro x
    have k1 := h1 (h.J φ x)
    have k2 : deriv M.Ψ (h.J φ x) ^ 2 ≤ (C * (1 + |h.J φ x| ^ 5)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) k1 2
    have k3 : h.J φ x ^ (2 * 5) = (|h.J φ x| ^ 5) ^ 2 := by
      rw [← pow_mul, mul_comm 5 2]; exact (Even.pow_abs (by decide) _).symm
    rw [k3]
    refine k2.trans ?_
    rw [mul_pow, mul_comm 2 (C ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (1 - |h.J φ x| ^ 5)]
  have hdi : Integrable (fun x => 2 * C ^ 2 * (1 + h.J φ x ^ (2 * 5))) (volume.restrict Ω) :=
    ((integrable_const _).add hi).const_mul _
  have hL : MemLp (fun x => deriv M.Ψ (h.J φ x)) 2 (volume.restrict Ω) := by
    rw [memLp_two_iff_integrable_sq hm]
    refine hdi.mono' (hm.pow 2) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbd x
  refine ⟨hL.toLp _, hL.coeFn_toLp, Real.le_sqrt_of_sq_le ?_⟩
  rw [sob_norm_sq hL.coeFn_toLp]
  refine (integral_mono ((memLp_two_iff_integrable_sq hm).1 hL) hdi hbd).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) hi]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [integral_const, smul_eq_mul, mul_one]
  refine add_le_add_right (h4.trans ?_) _
  refine mul_le_mul_of_nonneg_left ?_ hD
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) hφ 5

omit [CompleteSpace V] in
private theorem cpt_span (h : H1 Ω V) (G : Eig h.J) (s : Finset G.ι) {φ : V}
    (hφ : φ ∈ Submodule.span ℝ (G.w '' s)) : φ = ∑ i ∈ s, ⟪G.e i, h.J φ⟫ • G.w i := by
  classical
  refine Submodule.span_induction (p := fun z _ => z = ∑ i ∈ s, ⟪G.e i, h.J z⟫ • G.w i)
    ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨j, hj, rfl⟩
    have h1 : ∀ i, ⟪G.e i, G.e j⟫ = if i = j then (1 : ℝ) else 0 := fun i =>
      orthonormal_iff_ite.1 G.e.orthonormal i j
    simp only [G.J_w, h1, ite_smul, one_smul, zero_smul]
    simp [Finset.mem_coe.1 hj]
  · simp
  · intro x y _ _ hx hy
    simp only [map_add, inner_add_right, add_smul, Finset.sum_add_distrib]
    rw [← hx, ← hy]
  · intro a x _ hx
    simp only [map_smul, inner_smul_right, mul_smul]
    rw [← Finset.smul_sum, ← hx]

private noncomputable def cpt_lap (h : H1 Ω V) (G : Eig h.J) (s : Finset G.ι) (φ : V) : V :=
  ∑ i ∈ s, (G.lam i * ⟪G.e i, h.J φ⟫) • G.w i

omit [CompleteSpace V] in
private theorem cpt_lap_eq (h : H1 Ω V) (G : Eig h.J) (s : Finset G.ι) {φ : V}
    (hφ : φ ∈ Submodule.span ℝ (G.w '' s)) (ζ : V) :
    ⟪φ, ζ⟫ = ⟪h.J (cpt_lap h G s φ), h.J ζ⟫ := by
  conv_lhs => rw [cpt_span h G s hφ]
  simp only [cpt_lap, map_sum, map_smul, sum_inner, inner_smul_left, conj_trivial, G.inner_w,
    G.J_w]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [CompleteSpace V] in
private theorem cpt_Fmu (h : H1 Ω V) (M : Model 2) (χ : ℝ) (φ σ ζ : V)
    {P : L2 Ω} (hP : P =ᵐ[volume.restrict Ω] fun x => deriv M.Ψ (h.J φ x)) :
    Fmu h M χ φ σ ζ = M.A * ⟪P, h.J ζ⟫ + M.B * ∑ i, ⟪h.G i φ, h.G i ζ⟫ -
      χ * ⟪h.J σ, h.J ζ⟫ := by
  have hi : ∀ a b : L2 Ω, Integrable (fun x => a x * b x) (volume.restrict Ω) := fun a b =>
    (Lp.memLp a).integrable_mul (Lp.memLp b)
  have hv : ∀ a b : L2 Ω, ⟪a, b⟫ = ∫ x in Ω, a x * b x := fun a b =>
    inner_toFun (.refl _ _) (.refl _ _)
  have i2 : Integrable (fun x => ∑ i, h.G i φ x * h.G i ζ x) (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => hi _ _
  have i3 : Integrable (fun x => M.A * (P x * h.J ζ x) + M.B * ∑ i, h.G i φ x * h.G i ζ x)
    (volume.restrict Ω) := ((hi _ _).const_mul _).add (i2.const_mul _)
  simp only [hv]
  rw [← integral_finsetSum _ fun i _ => hi _ _, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((hi _ _).const_mul _) (i2.const_mul _),
    ← integral_sub i3 ((hi _ _).const_mul _), Fmu]
  refine integral_congr_ae ?_
  filter_upwards [hP] with x h1
  rw [h1]; ring

omit [CompleteSpace V] in
private theorem cpt_h2 (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) (M : Model 2) {χ₁ : ℝ}
    (hc : CoefficientAssumptions M χ₁) (C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ χ, 0 < χ → χ ≤ χ₁ → ∀ (s : Finset G.ι) (φ μ σ : V), ‖φ‖ ^ 2 ≤ C₀ →
      ‖h.J σ‖ ^ 2 ≤ C₀ → φ ∈ Submodule.span ℝ (G.w '' s) →
      (∀ i ∈ s, ⟪h.J μ, G.e i⟫ = Fmu h M χ φ σ (G.w i)) →
      ‖h.J (cpt_lap h G s φ)‖ ≤ C * (1 + ‖μ‖) := by
  obtain ⟨C, hC, hP⟩ := cpt_psi hΩ h M hc C₀
  have hA := hc.1
  have hB := hc.2.1
  have hχ₁ := hc.2.2.2.1
  refine ⟨M.B⁻¹ * (M.B * √C₀ + 1 + M.A * C + χ₁ * √C₀), by positivity,
    fun χ hχ hχ1 s φ μ σ hφ hσ hs he => ?_⟩
  obtain ⟨P, hP1, hP2⟩ := hP φ hφ
  set z := cpt_lap h G s φ with hz
  have h1 : ⟪h.J μ, h.J z⟫ = M.A * ⟪P, h.J z⟫ + M.B * ∑ i, ⟪h.G i φ, h.G i z⟫ -
      χ * ⟪h.J σ, h.J z⟫ := by
    have key : ∀ ζ ∈ Submodule.span ℝ (G.w '' s), ⟪h.J μ, h.J ζ⟫ = M.A * ⟪P, h.J ζ⟫ +
        M.B * ∑ i, ⟪h.G i φ, h.G i ζ⟫ - χ * ⟪h.J σ, h.J ζ⟫ := by
      intro ζ hζ
      refine Submodule.span_induction (p := fun ζ _ => ⟪h.J μ, h.J ζ⟫ = M.A * ⟪P, h.J ζ⟫ +
        M.B * ∑ i, ⟪h.G i φ, h.G i ζ⟫ - χ * ⟪h.J σ, h.J ζ⟫) ?_ ?_ ?_ ?_ hζ
      · rintro _ ⟨j, hj, rfl⟩
        have := he j hj
        rw [cpt_Fmu h M χ φ σ (G.w j) hP1] at this
        rw [G.J_w] at this ⊢
        exact this
      · simp
      · intro x y _ _ hx hy
        simp only [map_add, inner_add_right, Finset.sum_add_distrib]
        rw [hx, hy]; ring
      · intro a x _ hx
        simp only [map_smul, inner_smul_right, ← Finset.mul_sum]
        rw [hx]; ring
    refine key z (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, hi, rfl⟩))
  have h2 : ∑ i, ⟪h.G i φ, h.G i z⟫ = ‖h.J z‖ ^ 2 - ⟪h.J φ, h.J z⟫ := by
    have k1 := cpt_lap_eq h G s hs z
    rw [h.inner_eq, real_inner_self_eq_norm_sq] at k1
    linarith
  rw [h2] at h1
  have hn : ∀ a : L2 Ω, |⟪a, h.J z⟫| ≤ ‖a‖ * ‖h.J z‖ := fun a => abs_real_inner_le_norm _ _
  have b1 : ‖h.J φ‖ ≤ √C₀ := (sob_J_le h φ).trans (Real.le_sqrt_of_sq_le hφ)
  have b2 : ‖h.J σ‖ ≤ √C₀ := Real.le_sqrt_of_sq_le hσ
  have b3 := sob_J_le h μ
  rcases (norm_nonneg (h.J z)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  set N := ‖h.J z‖ with hN
  have c1 := (abs_le.1 (hn (h.J φ))).2.trans (mul_le_mul_of_nonneg_right b1 h0.le)
  have c2 := (abs_le.1 (hn (h.J μ))).2.trans (mul_le_mul_of_nonneg_right b3 h0.le)
  have c3 := (abs_le.1 (hn P)).1
  have c4 := mul_le_mul_of_nonneg_right hP2 h0.le
  have c5 := (abs_le.1 (hn (h.J σ))).2.trans (mul_le_mul_of_nonneg_right b2 h0.le)
  have c6 : χ * ⟪h.J σ, h.J z⟫ ≤ χ₁ * (√C₀ * N) :=
    (mul_le_mul_of_nonneg_left c5 hχ.le).trans (mul_le_mul_of_nonneg_right hχ1 (by positivity))
  have c7 := mul_le_mul_of_nonneg_left c1 hB.le
  have c8 : M.A * -⟪P, h.J z⟫ ≤ M.A * (C * N) := mul_le_mul_of_nonneg_left (by linarith) hA.le
  have h3 : (M.B * N) * N ≤ (M.B * √C₀ + ‖μ‖ + M.A * C + χ₁ * √C₀) * N := by
    linear_combination c2 + c6 + c7 + c8 - h1
  have h4 := le_of_mul_le_mul_right h3 h0
  rw [mul_assoc, le_inv_mul_iff₀ hB]
  refine h4.trans ?_
  have : 0 ≤ (M.B * √C₀ + M.A * C + χ₁ * √C₀) * ‖μ‖ := by positivity
  linear_combination this

private theorem cpt_reg (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : V) (F : L2 Ω), (∀ ζ, ⟪u, ζ⟫ = ⟪F, h.J ζ⟫) →
      ∃ g : Fin 2 → V, Reg2 h u g ∧ ∀ i, ‖g i‖ ≤ C * (‖F‖ + ‖h.J u‖) := by
  obtain ⟨C, hC, h1⟩ := h2_reg hΩ h
  refine ⟨2 * C, by positivity, fun u F hF => ?_⟩
  obtain ⟨g, hg, hb⟩ := h1 u (F - h.J u) fun ζ => by
    rw [inner_sub_left, ← hF ζ, h.inner_eq]; ring
  refine ⟨g, hg, fun i => (hb i).trans ?_⟩
  have h2 := norm_sub_le F (h.J u)
  have h3 : ‖F - h.J u‖ + ‖h.J u‖ ≤ 2 * (‖F‖ + ‖h.J u‖) := by linarith [norm_nonneg F]
  nlinarith

private theorem cpt_L4 (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : V) (F : L2 Ω), (∀ ζ, ⟪u, ζ⟫ = ⟪F, h.J ζ⟫) → ∀ i,
      √(∫ x in Ω, h.G i u x ^ 4) ≤ C * (‖u‖ * (‖F‖ + ‖h.J u‖)) := by
  obtain ⟨C, hC, h1⟩ := cpt_reg hΩ h
  obtain ⟨D, hD, h2⟩ := lady hΩ h
  refine ⟨√D * C, by positivity, fun u F hF i => ?_⟩
  obtain ⟨g, hg, hb⟩ := h1 u F hF
  have h3 := h2 (g i)
  rw [hg i] at h3
  have h4 : √(∫ x in Ω, h.G i u x ^ 4) ≤ √D * ‖h.G i u‖ * ‖g i‖ := by
    refine Real.sqrt_le_sqrt h3 |>.trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hD, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  refine h4.trans ?_
  have h5 := mul_le_mul (cpt_G_le h i u) (hb i) (norm_nonneg _) (norm_nonneg _)
  have h6 := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg D)
  refine le_trans (le_of_eq (by ring)) (h6.trans (le_of_eq (by ring)))

/-- Every eigenfunction is bounded and has second derivatives. -/
private theorem eig_reg (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) (i : G.ι) :
    (∃ g : Fin 2 → V, Reg2 h (G.w i) g) ∧
      ∃ R : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |h.J (G.w i) x| ≤ R := by
  obtain ⟨C, hC, h1⟩ := cpt_reg hΩ h
  obtain ⟨g, hg, -⟩ := h1 (G.w i) (G.lam i • G.e i) fun ζ => by
    rw [G.inner_w, inner_smul_left, conj_trivial]
  obtain ⟨D, hD, h2⟩ := sup_bd hΩ h (ε := 1) one_pos le_rfl
  exact ⟨⟨g, hg⟩, _, h2 _ g hg⟩

end

section

variable [CompleteSpace V]

private theorem cpt_beta (hΩ : IsBoundedC3Domain Ω) (M : Model 2) {T : ℝ}
    (hM : DataAssumptions M Ω T) :
    Integrable (fun t => ∫ x, M.σInfty t x ^ 2 ∂(surfaceMeasure Ω)) (tm T) ∧
      ∀ᵐ t ∂(tm T), MemLp (M.σInfty t) 2 (surfaceMeasure Ω) := by
  have hf := (finite_measures hΩ).2.1
  obtain ⟨-, -, -, hm, hb, -⟩ := hM
  have h2 : ∀ {X : Type} [MeasurableSpace X] (ν : Measure X) (g : X → ℝ), AEStronglyMeasurable g ν →
      eLpNorm g 2 ν ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂ν := fun ν g hg => by
    have := eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := ν) (p := 2) (by norm_num)
    simpa using this hg
  have h1 : ∫⁻ t, eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω) ^ (2 : ℝ) ∂(tm T) < ⊤ := by
    have := eLpNorm_nnreal_pow_eq_lintegral (μ := tm T) (p := 2)
      (f := fun t => eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω)) (by norm_num)
    simp only [eNorm_eq_self, NNReal.coe_ofNat, ENNReal.coe_ofNat] at this
    rw [← this ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hb).aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hb.ne
  have hms : ∀ t, AEStronglyMeasurable (M.σInfty t) (surfaceMeasure Ω) := fun t =>
    (hm.comp measurable_prodMk_left).aestronglyMeasurable
  have hp : MemLp (Function.uncurry M.σInfty) 2 ((tm T).prod (surfaceMeasure Ω)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    have h3 : eLpNorm (Function.uncurry M.σInfty) 2 ((tm T).prod (surfaceMeasure Ω)) ^ (2 : ℝ)
        < ⊤ := by
      rw [h2 _ _ hm.aestronglyMeasurable, lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable]
      simp only [Function.uncurry_apply_pair]
      refine lt_of_eq_of_lt (lintegral_congr fun t => ?_) h1
      exact (h2 _ _ (hms t)).symm
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h3
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hp
  refine ⟨hi.integral_prod_left, ?_⟩
  filter_upwards [hi.prod_right_ae] with t ht
  exact (memLp_two_iff_integrable_sq (hms t)).2 ht

private theorem cpt_equi {T C₁ δ C' c₀ : ℝ} {c F Y : ℝ → ℝ}
    (hc : ∀ t ∈ Icc 0 T, c t = c₀ + ∫ r in Ioc 0 t, F r) (hF : IntegrableOn F (Ioc 0 T))
    (hY : Integrable Y (tm T)) (hY0 : ∀ t, 0 ≤ Y t) (hYC : ∫ t in Ioo 0 T, Y t ≤ C₁)
    (hδ : 0 ≤ δ)
    (hb : ∀ᵐ t ∂(tm T), |F t| ≤ δ * Y t + C') :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |c t - c s| ≤ δ * C₁ + C' * |t - s| := by
  have key : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → |c t - c s| ≤ δ * C₁ + C' * (t - s) := by
    intro s hs t ht hst
    have hsub : Ioc s t ⊆ Ioc 0 T := fun x hx => ⟨hs.1.trans_lt hx.1, hx.2.trans ht.2⟩
    have hsub' : Ioc 0 s ⊆ Ioc 0 T := fun x hx => ⟨hx.1, hx.2.trans hs.2⟩
    have h1 : c t - c s = ∫ r in Ioc s t, F r := by
      rw [hc t ht, hc s hs, ← Ioc_union_Ioc_eq_Ioc hs.1 hst,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hF.mono_set hsub') (hF.mono_set hsub)]
      ring
    have hY' : IntegrableOn Y (Ioc 0 T) := by
      rw [IntegrableOn, ← tm_eq]; exact hY
    have hi : IntegrableOn (fun r => δ * Y r + C') (Ioc s t) :=
      ((hY'.mono_set hsub).const_mul δ).add (integrableOn_const (by simp))
    have hb' : ∀ᵐ r ∂(volume.restrict (Ioc s t)), ‖F r‖ ≤ δ * Y r + C' := by
      have hb2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), |F t| ≤ δ * Y t + C' := hb
      rw [tm_eq] at hb2
      exact ae_restrict_of_ae_restrict_of_subset hsub hb2
    rw [h1, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi hb').trans ?_
    rw [integral_add ((hY'.mono_set hsub).const_mul δ) (integrableOn_const (by simp)),
      integral_const_mul]
    have h2 : ∫ r in Ioc s t, Y r ≤ C₁ := by
      refine le_trans ?_ hYC
      rw [tm_eq]
      exact setIntegral_mono_set hY' (.of_forall hY0) (.of_forall hsub)
    have h3 : ∫ _ in Ioc s t, C' = C' * (t - s) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hst, mul_comm]
    rw [h3]
    exact add_le_add_left (mul_le_mul_of_nonneg_left h2 hδ) _
  intro s hs t ht
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact key s hs t ht h
  · rw [abs_sub_comm, abs_sub_comm t s, abs_of_nonneg (sub_nonneg.2 h)]; exact key t ht s hs h

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
private theorem cpt_cont_memLp {T : ℝ} {f : ℝ → V} (hf : ContinuousOn f (Icc 0 T)) :
    MemLp f 2 (tm T) := by
  have h1 : AEStronglyMeasurable f (volume.restrict (Icc 0 T)) :=
    hf.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have h2 : MemLp f 2 (volume.restrict (Icc 0 T)) :=
    MemLp.of_bound h1 B ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall hB))
  exact h2.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)

variable {h : H1 Ω V} {G : Eig h.J} {M : Model 2} {K χ b T C₀ : ℝ} {s : Finset G.ι}
  {φ μ σ p : ℝ → V} {v : ℝ → Fin 2 → L2 Ω}

private theorem cpt_mem : ∀ᵐ t ∂(tm T), t ∈ Icc 0 T :=
  (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun _ ht => Ioo_subset_Icc_self ht)

omit [CompleteSpace V] in
private theorem cpt_bounds (hS : GSol h G M K χ b T C₀ s φ μ σ p v) (hK : 0 < K) (hb : 0 < b) :
    (MemLp φ 2 (tm T) ∧ ∫ t in Ioo 0 T, ‖φ t‖ ^ 2 ≤ ∫ _ in Ioo 0 T, C₀) ∧
    (MemLp μ 2 (tm T) ∧ ∫ t in Ioo 0 T, ‖μ t‖ ^ 2 ≤ C₀) ∧
    (MemLp σ 2 (tm T) ∧ ∫ t in Ioo 0 T, ‖σ t‖ ^ 2 ≤ C₀) ∧
    (∀ i, MemLp (fun t => v t i) 2 (tm T) ∧ ∫ t in Ioo 0 T, ‖v t i‖ ^ 2 ≤ K * C₀) ∧
    ∫ t in Ioo 0 T, ‖h.Tr (σ t)‖ ^ 2 ≤ b⁻¹ * C₀ := by
  have m1 := cpt_cont_memLp hS.φ_cont
  have m2 := cpt_cont_memLp hS.μ_cont
  have m3 := cpt_cont_memLp hS.σ_cont
  have i5 : Integrable (fun t => ‖h.Tr (σ t)‖ ^ 2) (tm T) := cpt_sq_int (h.Tr.comp_memLp' m3)
  have i6 : Integrable (fun t => ∑ i, ‖v t i‖ ^ 2) (tm T) :=
    integrable_finsetSum _ fun i _ => cpt_sq_int (hS.v_memLp i)
  have iI := (((cpt_sq_int m2).add (cpt_sq_int m3)).add (i6.const_mul (1 / K))).add (i5.const_mul b)
  have key : ∀ (f : ℝ → ℝ) (c : ℝ), Integrable f (tm T) → 0 < c → (∀ t, c * f t ≤ ‖μ t‖ ^ 2 +
      ‖σ t‖ ^ 2 + 1 / K * ∑ i, ‖v t i‖ ^ 2 + b * ‖h.Tr (σ t)‖ ^ 2) →
      ∫ t in Ioo 0 T, f t ≤ c⁻¹ * C₀ := fun f c hf hc hle => by
    rw [le_inv_mul_iff₀ hc, ← integral_const_mul]
    exact (integral_mono (hf.const_mul c) iI hle).trans hS.int_bd
  have p : ∀ t, 0 ≤ 1 / K * ∑ i, ‖v t i‖ ^ 2 ∧ 0 ≤ b * ‖h.Tr (σ t)‖ ^ 2 := fun t =>
    ⟨by positivity, by positivity⟩
  refine ⟨⟨m1, integral_mono_ae (cpt_sq_int m1) (integrable_const _) ?_⟩, ⟨m2, ?_⟩, ⟨m3, ?_⟩,
    fun i => ⟨hS.v_memLp i, ?_⟩, key _ b i5 hb fun t => ?_⟩
  · filter_upwards [cpt_mem] with t ht
    linarith [hS.bd t ht, sq_nonneg ‖h.J (σ t)‖]
  · simpa using key _ 1 (cpt_sq_int m2) one_pos fun t => by nlinarith [p t, sq_nonneg ‖σ t‖]
  · simpa using key _ 1 (cpt_sq_int m3) one_pos fun t => by nlinarith [p t, sq_nonneg ‖μ t‖]
  · simpa using key _ (1 / K) (cpt_sq_int (hS.v_memLp i)) (by positivity) fun t => by
      have := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ‖v t i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)) (show 0 ≤ 1 / K by positivity)
      nlinarith [p t, sq_nonneg ‖μ t‖, sq_nonneg ‖σ t‖]
  · nlinarith [p t, sq_nonneg ‖μ t‖, sq_nonneg ‖σ t‖]

private theorem cpt_fin {ε C₁ B r t : ℝ} (hε : 0 < ε) (hC : 0 ≤ C₁) (hB0 : 0 ≤ B)
    (hrt : |t - r| ≤ ε / (2 * (B + 1))) :
    ε / (2 * (C₁ + 1)) * C₁ + B * |t - r| ≤ ε := by
  have k1 : ε / (2 * (C₁ + 1)) * C₁ ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have k2 : B * |t - r| ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left hrt hB0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

omit [CompleteSpace V] in
private theorem cpt_Yint (hS : GSol h G M K χ b T C₀ s φ μ σ p v) (hK : 0 < K) (hb : 0 < b)
    {β : ℝ → ℝ}
    (hβi : Integrable β (tm T)) :
    Integrable (fun t => ‖μ t‖ ^ 2 + ‖σ t‖ ^ 2 + (‖v t 0‖ ^ 2 + ‖v t 1‖ ^ 2) + β t) (tm T) ∧
    ∫ t in Ioo 0 T, (‖μ t‖ ^ 2 + ‖σ t‖ ^ 2 + (‖v t 0‖ ^ 2 + ‖v t 1‖ ^ 2) + β t) ≤
      2 * C₀ + 2 * (K * C₀) + ∫ t in Ioo 0 T, β t := by
  obtain ⟨-, ⟨m2, b2⟩, ⟨m3, b3⟩, hv, -⟩ := cpt_bounds hS hK hb
  have i1 := cpt_sq_int m2
  have i2 := cpt_sq_int m3
  have i3 := cpt_sq_int (hv 0).1
  have i4 := cpt_sq_int (hv 1).1
  refine ⟨((i1.add i2).add (i3.add i4)).add hβi, ?_⟩
  refine (integral_add ((i1.add i2).add (i3.add i4)) hβi).trans_le ?_
  rw [integral_add' (i1.add i2) (i3.add i4), integral_add' i1 i2, integral_add' i3 i4]
  linarith [(hv 0).2, (hv 1).2]

omit [CompleteSpace V] in
private theorem cpt_coef_zero (h : H1 Ω V) (G : Eig h.J) (s : Finset G.ι) {i : G.ι} (hi : i ∉ s)
    {z : V}
    (hz : z ∈ Submodule.span ℝ (G.w '' s)) : ⟪G.e i, h.J z⟫ = 0 := by
  rw [cpt_span h G s hz]
  simp only [map_sum, map_smul, G.J_w, inner_sum, inner_smul_right]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [G.e.orthonormal.2 (fun e : i = j => hi (by rw [e]; exact hj)), mul_zero]

private theorem cpt_equi_sol (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) (M : Model 2)
    (hM : DataAssumptions M Ω T) (χ₁ L : ℝ) (hC₀ : 0 ≤ C₀)
    (hc : CoefficientAssumptions M χ₁) (hP : Par M χ₁ L K χ b) (i : G.ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (s : Finset G.ι) (φ μ σ p : ℝ → V) (v : ℝ → Fin 2 → L2 Ω),
      GSol h G M K χ b T C₀ s φ μ σ p v → ∀ r ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |t - r| ≤ δ →
        |⟪G.e i, h.J (φ t)⟫ - ⟪G.e i, h.J (φ r)⟫| ≤ ε ∧
        |⟪G.e i, h.J (σ t)⟫ - ⟪G.e i, h.J (σ r)⟫| ≤ ε := by
  obtain ⟨⟨gw, hgw⟩, -⟩ := eig_reg hΩ h G i
  obtain ⟨hβi, hβm⟩ := cpt_beta hΩ M hM
  have hβ0 : ∀ t, 0 ≤ ∫ x, M.σInfty t x ^ 2 ∂(surfaceMeasure Ω) :=
    fun t => integral_nonneg fun x => sq_nonneg _
  have hK := hP.K_pos
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 2 * C₀ + 2 * (K * C₀) +
    ∫ t in Ioo 0 T, ∫ x, M.σInfty t x ^ 2 ∂(surfaceMeasure Ω) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by
    have : 0 ≤ ∫ t in Ioo 0 T, ∫ x, M.σInfty t x ^ 2 ∂(surfaceMeasure Ω) := integral_nonneg hβ0
    rw [hC₁]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (2 * (C₁ + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨B₁, hF1⟩ := cpt_Fphi hΩ h M hc (G.w i) gw hgw hC₀ hη0
  obtain ⟨B₂, hF2⟩ := cpt_Fsig hΩ h M L hc (G.w i) gw hgw hC₀ (half_pos hη0)
  have hB0 : 0 ≤ |B₁| + |B₂| := by positivity
  refine ⟨ε / (2 * (|B₁| + |B₂| + 1)), by positivity, fun s φ μ σ p v hS r hr t ht hrt => ?_⟩
  by_cases hi : i ∈ s
  swap
  · rw [cpt_coef_zero h G s hi (hS.φ_span t ht), cpt_coef_zero h G s hi (hS.φ_span r hr),
      cpt_coef_zero h G s hi (hS.σ_span t ht), cpt_coef_zero h G s hi (hS.σ_span r hr)]
    simp [hε.le]
  obtain ⟨hYi, hYC⟩ := cpt_Yint hS hK hP.b_pos hβi
  rw [← hC₁] at hYC
  have hfin : η * C₁ + (|B₁| + |B₂|) * |t - r| ≤ ε := by
    rw [hη]; exact cpt_fin hε hC₁0 hB0 hrt
  have hφσ : ∀ t ∈ Icc 0 T, ‖φ t‖ ^ 2 ≤ C₀ ∧ ‖h.J (σ t)‖ ^ 2 ≤ C₀ := fun t ht => by
    have := hS.bd t ht
    constructor <;> linarith [sq_nonneg ‖φ t‖, sq_nonneg ‖h.J (σ t)‖]
  have hY0 : ∀ t, 0 ≤ ‖μ t‖ ^ 2 + ‖σ t‖ ^ 2 + (‖v t 0‖ ^ 2 + ‖v t 1‖ ^ 2) +
      ∫ x, M.σInfty t x ^ 2 ∂(surfaceMeasure Ω) := fun t => by have := hβ0 t; positivity
  constructor
  · refine (cpt_equi (hS.eq_φ i hi) (hS.Fφ_int i hi) hYi hY0 hYC hη0.le ?_ r hr t ht).trans hfin
    filter_upwards [cpt_mem] with t ht
    refine (hF1 _ _ _ _ (hφσ t ht).1).trans ?_
    nlinarith [hβ0 t, le_abs_self B₁, abs_nonneg B₂]
  · refine (cpt_equi (hS.eq_σ i hi) (hS.Fσ_int i hi) hYi hY0 hYC hη0.le ?_ r hr t ht).trans hfin
    filter_upwards [cpt_mem, hβm] with t ht hbt
    exact (hF2 χ b hP.χ_pos hP.χ_le hP.b_pos hP.b_le _ _ _ _ _ hbt (hφσ t ht).1
      (hφσ t ht).2).trans (by
        rw [mul_div_cancel₀ _ two_ne_zero]; linarith [le_abs_self B₂, abs_nonneg B₁])

end

section

variable [CompleteSpace V]

private theorem cpt_sub4 (a b : L2 Ω) : ∫ x in Ω, (a x - b x) ^ 4 = ∫ x in Ω, (a - b) x ^ 4 := by
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub a b] with x hx
  rw [hx, Pi.sub_apply]

private theorem cpt_phi (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) {T C₀ C : ℝ}
    {u : ℕ → ℝ → V} {u' : ℝ → V} {f : ℕ → ℝ → L2 Ω} {f' : ℝ → L2 Ω}
    (hu : ∀ n, MemLp (u n) 2 (tm T)) (hu' : MemLp u' 2 (tm T)) (hf : ∀ n, MemLp (f n) 2 (tm T))
    (hf' : MemLp f' 2 (tm T)) (he : ∀ n, ∀ᵐ t ∂(tm T), ∀ ζ, ⟪u n t, ζ⟫ = ⟪f n t, h.J ζ⟫)
    (hwu : cpt_Wk (tm T) u u') (hwf : cpt_Wk (tm T) f f')
    (hb : ∀ n, ∀ᵐ t ∂(tm T), ‖u n t‖ ^ 2 ≤ C₀) (hC : ∀ n, ∫ t in Ioo 0 T, ‖f n t‖ ^ 2 ≤ C)
    (hl : ∀ i, ∀ᵐ t ∂(tm T), ∃ l, Tendsto (fun n => ⟪G.e i, h.J (u n t)⟫) atTop (𝓝 l)) :
    Tendsto (fun n => ∫ t in Ioo 0 T, ‖u n t - u' t‖ ^ 2) atTop (𝓝 0) ∧
    (∀ i, Tendsto (fun n => ∫ t in Ioo 0 T,
      √(∫ x in Ω, (h.G i (u n t) x - h.G i (u' t) x) ^ 4)) atTop (𝓝 0)) ∧
    ∀ᵐ t ∂(tm T), ∃ g : Fin 2 → V, Reg2 h (u' t) g := by
  have he' := cpt_rel hu' hf' hwu hwf he
  have hJb : ∀ n, ∀ᵐ t ∂(tm T), ‖h.J (u n t)‖ ≤ √C₀ := fun n => by
    filter_upwards [hb n] with t ht
    exact (sob_J_le h _).trans (Real.le_sqrt_of_sq_le ht)
  have hub : ∀ n, ∫ t in Ioo 0 T, ‖u n t‖ ^ 2 ≤ ∫ _ in Ioo 0 T, C₀ := fun n =>
    integral_mono_ae (cpt_sq_int (hu n)) (integrable_const _) (hb n)
  have hd : ∀ n, ∫ t in Ioo 0 T, ‖u n t - u' t‖ ^ 2 ≤
      2 * ((∫ _ in Ioo 0 T, C₀) + ∫ t in Ioo 0 T, ‖u' t‖ ^ 2) := fun n =>
    (cpt_sub_sq (hu n) hu').trans (by linarith [hub n])
  have hs := cpt_strong G hu hu' hwu hd hJb hl
  have hdf : ∀ n, ∫ t in Ioo 0 T, ‖f n t - f' t‖ ^ 2 ≤
      2 * (C + ∫ t in Ioo 0 T, ‖f' t‖ ^ 2) := fun n =>
    (cpt_sub_sq (hf n) hf').trans (by linarith [hC n])
  have hV := cpt_Vstrong hu hu' hf hf' he he' hdf hs
  refine ⟨hV, fun i => ?_, ?_⟩
  · obtain ⟨D, hD, h4⟩ := cpt_L4 hΩ h
    have k1 := cpt_prod_zero (fun n => (hf n).sub hf') (fun n => (hu n).sub hu') hdf hV
    have k2 := cpt_prod_zero (fun n => (hu n).sub hu') (fun n => (hu n).sub hu') hd hV
    have k3 := (k1.add k2).const_mul D
    simp only [add_zero, mul_zero] at k3
    refine squeeze_zero (fun n => integral_nonneg fun t => Real.sqrt_nonneg _) (fun n => ?_) k3
    have j1 := (cpt_cs_mul ((hf n).sub hf') ((hu n).sub hu')).1
    have j2 := (cpt_cs_mul ((hu n).sub hu') ((hu n).sub hu')).1
    rw [← integral_add j1 j2, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun t => Real.sqrt_nonneg _)
      ((j1.add j2).const_mul D) ?_
    filter_upwards [he n, he'] with t h1 h2
    change √(∫ x in Ω, (h.G i (u n t) x - h.G i (u' t) x) ^ 4) ≤
      D * (‖f n t - f' t‖ * ‖u n t - u' t‖ + ‖u n t - u' t‖ * ‖u n t - u' t‖)
    rw [cpt_sub4, ← map_sub]
    refine (h4 _ (f n t - f' t) (fun ζ => ?_) i).trans ?_
    · rw [inner_sub_left, inner_sub_left, h1, h2]
    · refine mul_le_mul_of_nonneg_left ?_ hD
      have := mul_le_mul_of_nonneg_left (sob_J_le h (u n t - u' t)) (norm_nonneg (u n t - u' t))
      linarith
  · obtain ⟨D, -, h4⟩ := cpt_reg hΩ h
    filter_upwards [he'] with t h1
    obtain ⟨g, hg, -⟩ := h4 _ _ h1
    exact ⟨g, hg⟩

omit [CompleteSpace V] in
private theorem cpt_sig (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) {T C₀ : ℝ}
    {u : ℕ → ℝ → V} {u' : ℝ → V} (hu : ∀ n, MemLp (u n) 2 (tm T)) (hu' : MemLp u' 2 (tm T))
    (hwu : cpt_Wk (tm T) u u') (hb : ∀ n, ∀ᵐ t ∂(tm T), ‖h.J (u n t)‖ ^ 2 ≤ C₀)
    (hC : ∀ n, ∫ t in Ioo 0 T, ‖u n t‖ ^ 2 ≤ C₀)
    (hl : ∀ i, ∀ᵐ t ∂(tm T), ∃ l, Tendsto (fun n => ⟪G.e i, h.J (u n t)⟫) atTop (𝓝 l)) :
    Tendsto (fun n => ∫ t in Ioo 0 T, ‖h.J (u n t - u' t)‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ t in Ioo 0 T,
      √(∫ x in Ω, (h.J (u n t) x - h.J (u' t) x) ^ 4)) atTop (𝓝 0) := by
  have hJb : ∀ n, ∀ᵐ t ∂(tm T), ‖h.J (u n t)‖ ≤ √C₀ := fun n => by
    filter_upwards [hb n] with t ht
    exact Real.le_sqrt_of_sq_le ht
  have hd : ∀ n, ∫ t in Ioo 0 T, ‖u n t - u' t‖ ^ 2 ≤
      2 * (C₀ + ∫ t in Ioo 0 T, ‖u' t‖ ^ 2) := fun n =>
    (cpt_sub_sq (hu n) hu').trans (by linarith [hC n])
  have hs := cpt_strong G hu hu' hwu hd hJb hl
  refine ⟨hs, ?_⟩
  obtain ⟨D, hD, h4⟩ := lady hΩ h
  have hJ : ∀ n, MemLp (fun t => h.J (u n t - u' t)) 2 (tm T) := fun n =>
    h.J.comp_memLp' ((hu n).sub hu')
  have k1 := cpt_prod_zero (fun n => (hu n).sub hu') hJ hd hs
  have k3 := k1.const_mul (√D)
  simp only [mul_zero] at k3
  refine squeeze_zero (fun n => integral_nonneg fun t => Real.sqrt_nonneg _) (fun n => ?_) k3
  have j1 := (cpt_cs_mul ((hu n).sub hu') (hJ n)).1
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun t => Real.sqrt_nonneg _)
    (j1.const_mul _) (.of_forall fun t => ?_)
  change √(∫ x in Ω, (h.J (u n t) x - h.J (u' t) x) ^ 4) ≤
    √D * (‖u n t - u' t‖ * ‖h.J (u n t - u' t)‖)
  rw [cpt_sub4, ← map_sub]
  refine (Real.sqrt_le_sqrt (h4 (u n t - u' t))).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hD, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  ring

private theorem cpt_sub_coef (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) (M : Model 2)
    {T : ℝ}
    (hT : 0 < T) (hM : DataAssumptions M Ω T) (χ₁ L C₀ K χ b : ℝ) (hC₀ : 0 ≤ C₀)
    (hc : CoefficientAssumptions M χ₁) (hP : Par M χ₁ L K χ b) (s : ℕ → Finset G.ι)
    (φ μ σ p : ℕ → ℝ → V) (v : ℕ → ℝ → Fin 2 → L2 Ω)
    (hS : ∀ n, GSol h G M K χ b T C₀ (s n) (φ n) (μ n) (σ n) (p n) (v n)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, ∀ t ∈ Icc 0 T,
      (∃ l, Tendsto (fun n => ⟪G.e i, h.J (φ (ψ n) t)⟫) atTop (𝓝 l)) ∧
      ∃ l, Tendsto (fun n => ⟪G.e i, h.J (σ (ψ n) t)⟫) atTop (𝓝 l) := by
  have := G.countable
  have hbd : ∀ n, ∀ t ∈ Icc 0 T, ‖h.J (φ n t)‖ ≤ √C₀ ∧ ‖h.J (σ n t)‖ ≤ √C₀ := fun n t ht => by
    have h1 := (hS n).bd t ht
    refine ⟨(sob_J_le h _).trans (Real.le_sqrt_of_sq_le ?_), Real.le_sqrt_of_sq_le ?_⟩
    · linarith [sq_nonneg ‖h.J (σ n t)‖]
    · linarith [sq_nonneg ‖φ n t‖]
  obtain ⟨ψ, hψ, h1⟩ := cpt_diag hT
    (fun n (k : G.ι ⊕ G.ι) t => Sum.elim (fun i => ⟪G.e i, h.J (φ n t)⟫)
      (fun i => ⟪G.e i, h.J (σ n t)⟫) k)
    (by
      rintro (i | i)
      · exact ⟨√C₀, fun n t ht => (cpt_ei G i _).trans (hbd n t ht).1⟩
      · exact ⟨√C₀, fun n t ht => (cpt_ei G i _).trans (hbd n t ht).2⟩)
    (by
      rintro (i | i) ε hε
      · obtain ⟨δ, hδ, h2⟩ := cpt_equi_sol hΩ h G M hM χ₁ L hC₀ hc hP i hε
        exact ⟨δ, hδ, fun n r hr t ht hrt => (h2 _ _ _ _ _ _ (hS n) r hr t ht hrt).1⟩
      · obtain ⟨δ, hδ, h2⟩ := cpt_equi_sol hΩ h G M hM χ₁ L hC₀ hc hP i hε
        exact ⟨δ, hδ, fun n r hr t ht hrt => (h2 _ _ _ _ _ _ (hS n) r hr t ht hrt).2⟩)
  exact ⟨ψ, hψ, fun i t ht => ⟨h1 (.inl i) t ht, h1 (.inr i) t ht⟩⟩

omit [CompleteSpace V] in
private theorem cpt_lap_bd (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) (M : Model 2)
    {T : ℝ}
    (hT : 0 < T) (χ₁ L C₀ K χ b : ℝ) (hc : CoefficientAssumptions M χ₁)
    (hP : Par M χ₁ L K χ b) : ∃ C : ℝ, ∀ (s : Finset G.ι) (φ μ σ p : ℝ → V)
      (v : ℝ → Fin 2 → L2 Ω), GSol h G M K χ b T C₀ s φ μ σ p v →
      MemLp (fun t => h.J (cpt_lap h G s (φ t))) 2 (tm T) ∧
      (∀ᵐ t ∂(tm T), ∀ ζ, ⟪φ t, ζ⟫ = ⟪h.J (cpt_lap h G s (φ t)), h.J ζ⟫) ∧
      ∫ t in Ioo 0 T, ‖h.J (cpt_lap h G s (φ t))‖ ^ 2 ≤ C := by
  obtain ⟨D, hD, h1⟩ := cpt_h2 hΩ h G M hc C₀
  refine ⟨2 * D ^ 2 * (T + C₀), fun s φ μ σ p v hS => ?_⟩
  have hcl : Continuous (cpt_lap h G s) := by
    unfold cpt_lap
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_const.mul (continuous_const.inner h.J.continuous)).smul continuous_const
  have hm : MemLp (fun t => h.J (cpt_lap h G s (φ t))) 2 (tm T) :=
    h.J.comp_memLp' (cpt_cont_memLp (hcl.comp_continuousOn hS.φ_cont))
  obtain ⟨-, ⟨m2, b2⟩, -⟩ := cpt_bounds hS hP.K_pos hP.b_pos
  refine ⟨hm, ?_, ?_⟩
  · filter_upwards [cpt_mem] with t ht ζ
    exact cpt_lap_eq h G s (hS.φ_span t ht) ζ
  · have h2 : ∀ᵐ t ∂(tm T), ‖h.J (cpt_lap h G s (φ t))‖ ^ 2 ≤ 2 * D ^ 2 * (1 + ‖μ t‖ ^ 2) := by
      filter_upwards [cpt_mem] with t ht
      have k1 := hS.bd t ht
      have k2 := h1 χ hP.χ_pos hP.χ_le s (φ t) (μ t) (σ t)
        (by linarith [sq_nonneg ‖h.J (σ t)‖]) (by linarith [sq_nonneg ‖φ t‖]) (hS.φ_span t ht)
        fun i hi => hS.eq_μ i hi t ht
      refine (pow_le_pow_left₀ (norm_nonneg _) k2 2).trans ?_
      rw [mul_pow]
      have k3 : (1 + ‖μ t‖) ^ 2 ≤ 2 * (1 + ‖μ t‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖μ t‖)]
      have k4 := mul_le_mul_of_nonneg_left k3 (sq_nonneg D)
      linarith
    have h3 : Integrable (fun t => 2 * D ^ 2 * (1 + ‖μ t‖ ^ 2)) (tm T) :=
      ((integrable_const _).add (cpt_sq_int m2)).const_mul _
    refine (integral_mono_ae (cpt_sq_int hm) h3 h2).trans ?_
    rw [integral_const_mul, integral_add (integrable_const _) (cpt_sq_int m2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : ∫ _ in Ioo 0 T, (1 : ℝ) = T := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hT.le, sub_zero]
    rw [h4]
    linarith

/-- Compactness of a sequence of Galerkin solutions. -/
private theorem gal_compact (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) (M : Model 2)
    {T : ℝ}
    (hT : 0 < T) (hM : DataAssumptions M Ω T) (χ₁ L C₀ K χ b : ℝ)
    (hc : CoefficientAssumptions M χ₁) (hP : Par M χ₁ L K χ b) (s : ℕ → Finset G.ι)
    (_hs : ∀ i, ∀ᶠ n in atTop, i ∈ s n) (φ μ σ p : ℕ → ℝ → V) (v : ℕ → ℝ → Fin 2 → L2 Ω)
    (hS : ∀ n, GSol h G M K χ b T C₀ (s n) (φ n) (μ n) (σ n) (p n) (v n)) :
    ∃ (ψ : ℕ → ℕ) (φ' μ' σ' : ℝ → V) (v' : ℝ → Fin 2 → L2 Ω), StrictMono ψ ∧
      AEStronglyMeasurable φ' (tm T) ∧ MemLp μ' 2 (tm T) ∧ MemLp σ' 2 (tm T) ∧
      (∀ i, MemLp (fun t => v' t i) 2 (tm T)) ∧
      (∀ᵐ t ∂(tm T), Tendsto (fun n => φ (ψ n) t) atTop (𝓝 (φ' t))) ∧
      (∀ᵐ t ∂(tm T), Tendsto (fun n => h.J (σ (ψ n) t)) atTop (𝓝 (h.J (σ' t)))) ∧
      (∀ i, Tendsto (fun n => ∫ t in Ioo 0 T,
        √(∫ x in Ω, (h.G i (φ (ψ n) t) x - h.G i (φ' t) x) ^ 4)) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫ t in Ioo 0 T,
        √(∫ x in Ω, (h.J (σ (ψ n) t) x - h.J (σ' t) x) ^ 4)) atTop (𝓝 0) ∧
      (∀ Φ : ℝ → V, MemLp Φ 2 (tm T) → Tendsto (fun n => ∫ t in Ioo 0 T, ⟪μ (ψ n) t, Φ t⟫) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪μ' t, Φ t⟫))) ∧
      (∀ Φ : ℝ → V, MemLp Φ 2 (tm T) → Tendsto (fun n => ∫ t in Ioo 0 T, ⟪σ (ψ n) t, Φ t⟫) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪σ' t, Φ t⟫))) ∧
      (∀ i, ∀ Φ : ℝ → L2 Ω, MemLp Φ 2 (tm T) →
        Tendsto (fun n => ∫ t in Ioo 0 T, ⟪v (ψ n) t i, Φ t⟫) atTop
          (𝓝 (∫ t in Ioo 0 T, ⟪v' t i, Φ t⟫))) ∧
      (∀ᵐ t ∂(tm T), ‖φ' t‖ ^ 2 ≤ C₀) ∧ (∀ᵐ t ∂(tm T), ‖h.J (σ' t)‖ ^ 2 ≤ C₀) ∧
      (∀ᵐ t ∂(tm T), ∃ g : Fin 2 → V, Reg2 h (φ' t) g) ∧
      (∫ t in Ioo 0 T, ‖μ' t‖ ^ 2 ≤ C₀) ∧ (∫ t in Ioo 0 T, ‖σ' t‖ ^ 2 ≤ C₀) ∧
      (∀ i, 1 / K * ∫ t in Ioo 0 T, ‖v' t i‖ ^ 2 ≤ C₀) ∧
      b * ∫ t in Ioo 0 T, ‖h.Tr (σ' t)‖ ^ 2 ≤ C₀ := by
  have hC₀ : 0 ≤ C₀ := by
    have h1 := (hS 0).bd 0 ⟨le_rfl, hT.le⟩
    linarith [sq_nonneg ‖φ 0 0‖, sq_nonneg ‖h.J (σ 0 0)‖]
  have hK := hP.K_pos
  have hb := hP.b_pos
  obtain ⟨C, hC⟩ := cpt_lap_bd hΩ h G M hT χ₁ L C₀ K χ b hc hP
  have hB := fun n => cpt_bounds (hS n) hK hb
  have hF := fun n => hC _ _ _ _ _ _ (hS n)
  have g1 : ∀ n, ∀ᵐ t ∂(tm T), ‖φ n t‖ ^ 2 ≤ C₀ := fun n => by
    filter_upwards [cpt_mem] with t ht
    linarith [(hS n).bd t ht, sq_nonneg ‖h.J (σ n t)‖]
  have g2 : ∀ n, ∀ᵐ t ∂(tm T), ‖h.J (σ n t)‖ ^ 2 ≤ C₀ := fun n => by
    filter_upwards [cpt_mem] with t ht
    linarith [(hS n).bd t ht, sq_nonneg ‖φ n t‖]
  have h0 : cpt_Sub fun ψ => ∀ i, ∀ t ∈ Icc 0 T,
      (∃ l, Tendsto (fun n => ⟪G.e i, h.J (φ (ψ n) t)⟫) atTop (𝓝 l)) ∧
      ∃ l, Tendsto (fun n => ⟪G.e i, h.J (σ (ψ n) t)⟫) atTop (𝓝 l) :=
    ⟨fun ψ ρ hρ a i t ht => ⟨(a i t ht).1.imp fun l hl => hl.comp hρ.tendsto_atTop,
      (a i t ht).2.imp fun l hl => hl.comp hρ.tendsto_atTop⟩,
      cpt_sub_coef hΩ h G M hT hM χ₁ L C₀ K χ b hC₀ hc hP s φ μ σ p v hS⟩
  obtain ⟨-, ψ, hψ, ⟨⟨⟨⟨⟨hl, φ', mφ, wφ⟩, F', mF, wF⟩, μ', mμ, Wμ⟩, σ', mσ, Wσ⟩, v₀, mv₀, wv₀⟩,
    v₁, mv₁, wv₁⟩ := (((((h0.weak fun n => (hB n).1).weak fun n => ⟨(hF n).1, (hF n).2.2⟩).weak
      fun n => (hB n).2.1).weak fun n => (hB n).2.2.1).weak fun n => (hB n).2.2.2.1 0).weak
      fun n => (hB n).2.2.2.1 1
  obtain ⟨S1, S2, S3⟩ := cpt_phi hΩ h G (fun n => (hB (ψ n)).1.1) mφ (fun n => (hF (ψ n)).1) mF
    (fun n => (hF (ψ n)).2.1) wφ wF (fun n => g1 _) (fun n => (hF (ψ n)).2.2) fun i => by
      filter_upwards [cpt_mem] with t ht using (hl i t ht).1
  obtain ⟨S4, S5⟩ := cpt_sig hΩ h G (fun n => (hB (ψ n)).2.2.1.1) mσ Wσ (fun n => g2 _)
    (fun n => (hB (ψ n)).2.2.1.2) fun i => by
      filter_upwards [cpt_mem] with t ht using (hl i t ht).2
  obtain ⟨ρ₈, hρ₈, A1⟩ := cpt_ae (fun n => ((hB (ψ n)).1.1).sub mφ) S1
  obtain ⟨ρ₉, hρ₉, A2⟩ := cpt_ae
    (fun n => h.J.comp_memLp' (((hB (ψ (ρ₈ n))).2.2.1.1).sub mσ)) (S4.comp hρ₈.tendsto_atTop)
  have hρ := hρ₈.comp hρ₉
  have mv : ∀ i, MemLp (![v₀, v₁] i) 2 (tm T) ∧
      cpt_Wk (tm T) (fun n t => v (ψ n) t i) (![v₀, v₁] i) := fun i => by
    fin_cases i
    exacts [⟨mv₀, wv₀⟩, ⟨mv₁, wv₁⟩]
  have B1 : ∀ᵐ t ∂(tm T), Tendsto (fun n => φ (ψ ((ρ₈ ∘ ρ₉) n)) t) atTop (𝓝 (φ' t)) := by
    filter_upwards [A1] with t ht
    exact tendsto_sub_nhds_zero_iff.1 (ht.comp hρ₉.tendsto_atTop)
  have B2 : ∀ᵐ t ∂(tm T), Tendsto (fun n => h.J (σ (ψ ((ρ₈ ∘ ρ₉) n)) t)) atTop
      (𝓝 (h.J (σ' t))) := by
    filter_upwards [A2] with t ht
    refine tendsto_sub_nhds_zero_iff.1 (ht.congr fun n => ?_)
    exact map_sub h.J _ _
  refine ⟨ψ ∘ (ρ₈ ∘ ρ₉), φ', μ', σ', fun t i => ![v₀, v₁] i t, hψ.comp hρ,
    mφ.aestronglyMeasurable, mμ, mσ, fun i => (mv i).1, B1, B2,
    fun i => (S2 i).comp hρ.tendsto_atTop, S5.comp hρ.tendsto_atTop, Wμ.sub hρ, Wσ.sub hρ, fun i
    => (mv i).2.sub hρ, ?_, ?_, S3,
    ?_, ?_, fun i => ?_, ?_⟩
  · filter_upwards [B1, ae_all_iff.2 fun n => g1 n] with t h1 h2
    exact le_of_tendsto (h1.norm.pow 2) (.of_forall fun n => h2 _)
  · filter_upwards [B2, ae_all_iff.2 fun n => g2 n] with t h1 h2
    exact le_of_tendsto (h1.norm.pow 2) (.of_forall fun n => h2 _)
  · exact cpt_lsc (.id ℝ V) (fun n => (hB (ψ n)).2.1.1) mμ Wμ fun n => (hB (ψ n)).2.1.2
  · exact cpt_lsc (.id ℝ V) (fun n => (hB (ψ n)).2.2.1.1) mσ Wσ fun n => (hB (ψ n)).2.2.1.2
  · rw [one_div, inv_mul_le_iff₀ hK]
    exact cpt_lsc (.id ℝ (L2 Ω)) (fun n => (hS (ψ n)).v_memLp i) (mv i).1 (mv i).2
      fun n => ((hB (ψ n)).2.2.2.1 i).2
  · rw [← le_inv_mul_iff₀ hb]
    exact cpt_lsc h.Tr (fun n => (hB (ψ n)).2.2.1.1) mσ Wσ fun n => (hB (ψ n)).2.2.2.2

end

/-! ### Galerkin solutions -/

section

open scoped ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {κ : Type} [Fintype κ]

local notation "mΩ" => volume.restrict Ω
local notation:67 w:68 " ⊛ " z:68 => ∑ k, z k • w k

private noncomputable def gal_tri (c : E 2 → ℝ) (a b : L2 Ω) : ℝ := ∫ y in Ω, c y * (a y * b y)

private theorem gal_lc_ae {S : Measure (E 2)} (L : V →L[ℝ] Lp ℝ 2 S) (w : κ → V)
    (a : κ → ℝ) : L (w ⊛ a) =ᵐ[S] fun y => ∑ k, a k * L (w k) y := by
  rw [map_sum]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h1 : ∀ᵐ y ∂S, ∀ k, L (a k • w k) y = a k * L (w k) y := by
    rw [ae_all_iff]
    intro k
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (a k) (L (w k))] with y hy
    rw [hy]; rfl
  filter_upwards [h1] with y hy
  simp only [Finset.sum_apply, hy]

private theorem gal_tri_comm (c : E 2 → ℝ) (a b : L2 Ω) : gal_tri c a b = gal_tri c b a := by
  unfold gal_tri
  congr 1; ext y; ring

private theorem gal_tri_rep {c : E 2 → ℝ} (hc : AEStronglyMeasurable c mΩ) {R : ℝ}
    (hR : ∀ᵐ y ∂mΩ, |c y| ≤ R) (b : L2 Ω) :
    ∃ P : L2 Ω, P =ᵐ[mΩ] (fun y => c y * b y) ∧
      ∀ a : L2 Ω, gal_tri c a b = ⟪a, P⟫ := by
  have h1 : MemLp (fun y => c y * b y) 2 mΩ := by
    refine MemLp.of_le_mul (c := R) (Lp.memLp b) (hc.mul (Lp.aestronglyMeasurable b)) ?_
    filter_upwards [hR] with y hy
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  refine ⟨h1.toLp _, h1.coeFn_toLp, fun a => ?_⟩
  rw [L2.inner_def]
  unfold gal_tri
  refine integral_congr_ae ?_
  filter_upwards [h1.coeFn_toLp] with y hy
  rw [hy]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem gal_tri_int {c : E 2 → ℝ} (hc : AEStronglyMeasurable c mΩ) {R : ℝ}
    (hR : ∀ᵐ y ∂mΩ, |c y| ≤ R) (a b : L2 Ω) :
    Integrable (fun y => c y * (a y * b y)) mΩ := by
  refine Integrable.bdd_mul (c := R) ?_ hc hR
  exact (Lp.memLp a).integrable_mul (Lp.memLp b)

private theorem gal_tri_sum_left {c : E 2 → ℝ}
    (hc : AEStronglyMeasurable c mΩ) {R : ℝ}
    (hR : ∀ᵐ y ∂mΩ, |c y| ≤ R) (y : κ → ℝ) (a : κ → L2 Ω) (b : L2 Ω) :
    gal_tri c (∑ k, y k • a k) b = ∑ k, y k * gal_tri c (a k) b := by
  obtain ⟨P, -, hP⟩ := gal_tri_rep hc hR b
  simp only [hP, sum_inner, real_inner_smul_left]

private theorem gal_tri_sum_right {c : E 2 → ℝ}
    (hc : AEStronglyMeasurable c mΩ) {R : ℝ}
    (hR : ∀ᵐ y ∂mΩ, |c y| ≤ R) (y : κ → ℝ) (a : κ → L2 Ω) (b : L2 Ω) :
    gal_tri c b (∑ k, y k • a k) = ∑ k, y k * gal_tri c b (a k) := by
  rw [gal_tri_comm, gal_tri_sum_left hc hR]
  simp only [gal_tri_comm c b]

private theorem gal_comp {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H)) (a b : L2 Ω) {R : ℝ}
    (ha : ∀ᵐ y ∂mΩ, |a y| ≤ R) (hb : ∀ᵐ y ∂mΩ, |b y| ≤ R) :
    AEStronglyMeasurable (fun y => H (a y) (b y)) mΩ ∧
      ∃ B : ℝ, ∀ᵐ y ∂mΩ, |H (a y) (b y)| ≤ B := by
  refine ⟨hH.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable a).prodMk (Lp.aestronglyMeasurable b)), ?_⟩
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
    hH.continuousOn
  refine ⟨B, ?_⟩
  filter_upwards [ha, hb] with y h1 h2
  refine hB (a y, b y) ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le h1 h2

private theorem gal_cont {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H))
    (h : H1 Ω V) (w : κ → V) {R : ℝ}
    (hw : ∀ k, ∀ᵐ x ∂mΩ, |h.J (w k) x| ≤ R) (a b : L2 Ω) :
    Continuous fun x : (κ → ℝ) × (κ → ℝ) =>
      gal_tri (fun y => H (h.J (w ⊛ x.1) y) (h.J (w ⊛ x.2) y)) a b := by
  have hw' : ∀ᵐ y ∂mΩ, ∀ k, |h.J (w k) y| ≤ R := ae_all_iff.2 hw
  have hbd : ∀ (r : ℝ) (z : κ → ℝ) (y : E 2), (∀ k, |h.J (w k) y| ≤ R) → ‖z‖ ≤ r →
      |∑ k, z k * h.J (w k) y| ≤ ∑ _k : κ, r * R := by
    intro r z y h1 hz
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul ((norm_le_pi_norm z k).trans hz) (h1 k) (abs_nonneg _)
      ((norm_nonneg z).trans hz)
  have hm : ∀ z : κ → ℝ, AEStronglyMeasurable (fun y => ∑ k, z k * h.J (w k) y)
      mΩ := fun z =>
    Finset.aestronglyMeasurable_fun_sum _ fun k _ => (Lp.aestronglyMeasurable _).const_mul _
  have key : (fun x : (κ → ℝ) × (κ → ℝ) =>
      gal_tri (fun y => H (h.J (w ⊛ x.1) y) (h.J (w ⊛ x.2) y)) a b) =
      fun x => ∫ y in Ω, H (∑ k, x.1 k * h.J (w k) y) (∑ k, x.2 k * h.J (w k) y) *
        (a y * b y) := by
    funext x
    refine integral_congr_ae ?_
    filter_upwards [gal_lc_ae h.J w x.1, gal_lc_ae h.J w x.2] with y h1 h2
    simp only [h1, h2]
  rw [key, continuous_iff_continuousAt]
  intro x₀
  set r := ‖x₀‖ + 1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ × ℝ)
    (∑ _k : κ, r * R)).exists_bound_of_continuousOn hH.continuousOn
  refine continuousAt_of_dominated (bound := fun y => B * |a y * b y|) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun x => ?_
    exact (hH.comp_aestronglyMeasurable ((hm x.1).prodMk (hm x.2))).mul
      ((Lp.aestronglyMeasurable a).mul (Lp.aestronglyMeasurable b))
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    have hx' : ‖x‖ ≤ r := by
      have := norm_le_norm_add_norm_sub' x x₀
      rw [mem_ball_iff_norm] at hx
      linarith
    filter_upwards [hw'] with y hy
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right (hB (_, _) ?_) (abs_nonneg _)
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (hbd r x.1 y hy ((norm_fst_le x).trans hx'))
      (hbd r x.2 y hy ((norm_snd_le x).trans hx'))
  · exact ((Lp.memLp a).integrable_mul (Lp.memLp b)).abs.const_mul B
  · refine ae_of_all _ fun y => Continuous.continuousAt ?_
    have h1 : Continuous fun x : (κ → ℝ) × (κ → ℝ) =>
        (∑ k, x.1 k * h.J (w k) y, ∑ k, x.2 k * h.J (w k) y) := by fun_prop
    exact (hH.comp h1).mul_const _

private theorem gal_int4 {S : Measure (E 2)} {a b c d : E 2 → ℝ} (ha : Integrable a S)
    (hb : Integrable b S) (hc : Integrable c S) (hd : Integrable d S) (r s : ℝ) :
    -(∫ y, a y ∂S) + r * (∫ y, b y ∂S) + s * (∫ y, c y ∂S) + ∫ y, d y ∂S =
      ∫ y, (-a y + r * b y + s * c y + d y) ∂S := by
  have h0 : Integrable (fun y => -a y) S := ha.neg
  have h1 : Integrable (fun y => -a y + r * b y) S := h0.add (hb.const_mul r)
  have h2 : Integrable (fun y => -a y + r * b y + s * c y) S := h1.add (hc.const_mul s)
  rw [integral_add h2 hd, integral_add h1 (hc.const_mul s), integral_add h0 (hb.const_mul r),
    integral_const_mul, integral_const_mul, integral_neg]

private theorem gal_Fphi (h : H1 Ω V) {M : Model 2} {χ : ℝ} (hc : CoefficientAssumptions M χ)
    (φ μ σ : V) (v : Fin 2 → L2 Ω) (ζ : V) {R : ℝ}
    (ha : ∀ᵐ y ∂mΩ, |h.J φ y| ≤ R)
    (hb : ∀ᵐ y ∂mΩ, |h.J σ y| ≤ R) :
    Fphi h M φ μ σ v ζ = -(∑ i, gal_tri (fun y => M.m (h.J φ y)) (h.G i μ) (h.G i ζ)) +
      gal_tri (fun y => M.Λφ (h.J φ y) (h.J σ y)) (h.J h.one) (h.J ζ) -
      gal_tri (fun y => M.Θφ (h.J φ y) (h.J σ y)) (h.J μ) (h.J ζ) +
      ∑ i, gal_tri (fun y => h.J φ y) (v i) (h.G i ζ) := by
  obtain ⟨-, -, -, -, hm, hn, -, h1, h2, h3, h4, -⟩ := hc
  obtain ⟨m1, B1, m2⟩ := gal_comp (H := fun a _ => M.m a) (hm.comp continuous_fst) _ _ ha hb
  obtain ⟨n1, B2, n2⟩ := gal_comp h1 _ _ ha hb
  obtain ⟨p1, B3, p2⟩ := gal_comp h2 _ _ ha hb
  have i1 := fun i => gal_tri_int m1 m2 (h.G i μ) (h.G i ζ)
  have i2 := gal_tri_int n1 n2 (h.J h.one) (h.J ζ)
  have i3 := gal_tri_int p1 p2 (h.J μ) (h.J ζ)
  have i4 := fun i => gal_tri_int (Lp.aestronglyMeasurable (h.J φ)) ha (v i) (h.G i ζ)
  unfold gal_tri Fphi
  beta_reduce
  rw [← integral_finsetSum _ fun i _ => i1 i, ← integral_finsetSum _ fun i _ => i4 i,
    sub_eq_add_neg, ← one_mul (∫ y in Ω, M.Λφ _ _ * _), neg_eq_neg_one_mul (∫ y in Ω, M.Θφ _ _ * _),
    gal_int4 (integrable_finsetSum _ fun i _ => i1 i) i2 i3
      (integrable_finsetSum _ fun i _ => i4 i)]
  refine integral_congr_ae ?_
  filter_upwards [h.one_J] with y hy
  simp only [Model.Γφ, Fin.sum_univ_two, hy]
  ring

private theorem gal_Fsig [IsFiniteMeasure (surfaceMeasure Ω)] (h : H1 Ω V) {M : Model 2} {χ : ℝ}
    (hc : CoefficientAssumptions M χ) (b : ℝ)
    (φ μ σ : V) (v : Fin 2 → L2 Ω) (β : Lp ℝ 2 (surfaceMeasure Ω)) (ζ : V) {R : ℝ}
    (ha : ∀ᵐ y ∂mΩ, |h.J φ y| ≤ R)
    (hb : ∀ᵐ y ∂mΩ, |h.J σ y| ≤ R) :
    Fsig h M χ b φ μ σ v β ζ =
      -(∑ i, gal_tri (fun y => M.n (h.J φ y)) (h.G i (M.D • σ - χ • φ)) (h.G i ζ)) -
      gal_tri (fun y => M.ΛS (h.J φ y) (h.J σ y)) (h.J h.one) (h.J ζ) +
      gal_tri (fun y => M.ΘS (h.J φ y) (h.J σ y)) (h.J μ) (h.J ζ) +
      ∑ i, gal_tri (fun y => h.J σ y) (v i) (h.G i ζ) + b * ⟪β - h.Tr σ, h.Tr ζ⟫ := by
  obtain ⟨-, -, -, -, hm, hn, -, h1, h2, h3, h4, -⟩ := hc
  obtain ⟨m1, B1, m2⟩ := gal_comp (H := fun a _ => M.n a) (hn.comp continuous_fst) _ _ ha hb
  obtain ⟨n1, B2, n2⟩ := gal_comp h3 _ _ ha hb
  obtain ⟨p1, B3, p2⟩ := gal_comp h4 _ _ ha hb
  have i1 := fun i => gal_tri_int m1 m2 (h.G i (M.D • σ - χ • φ)) (h.G i ζ)
  have i2 := gal_tri_int n1 n2 (h.J h.one) (h.J ζ)
  have i3 := gal_tri_int p1 p2 (h.J μ) (h.J ζ)
  have i4 := fun i => gal_tri_int (Lp.aestronglyMeasurable (h.J σ)) hb (v i) (h.G i ζ)
  unfold gal_tri Fsig
  beta_reduce
  congr 1
  · rw [← integral_finsetSum _ fun i _ => i1 i, ← integral_finsetSum _ fun i _ => i4 i,
      sub_eq_add_neg, ← one_mul (∫ y in Ω, M.ΘS _ _ * _),
      neg_eq_neg_one_mul (∫ y in Ω, M.ΛS _ _ * _),
      gal_int4 (integrable_finsetSum _ fun i _ => i1 i) i2 i3
        (integrable_finsetSum _ fun i _ => i4 i)]
    refine integral_congr_ae ?_
    have h5 : ∀ᵐ y ∂mΩ, ∀ i, h.G i (M.D • σ - χ • φ) y =
        M.D * h.G i σ y - χ * h.G i φ y := by
      rw [ae_all_iff]
      intro i
      rw [map_sub, map_smul, map_smul]
      filter_upwards [Lp.coeFn_sub (M.D • h.G i σ) (χ • h.G i φ), Lp.coeFn_smul M.D (h.G i σ),
        Lp.coeFn_smul χ (h.G i φ)] with y e1 e2 e3
      rw [e1, Pi.sub_apply, e2, e3]; rfl
    filter_upwards [h.one_J, h5] with y hy hy'
    simp only [Model.S, Fin.sum_univ_two, hy, hy']
    ring
  · rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub β (h.Tr σ)] with y hy
    rw [hy]
    simp only [RCLike.inner_apply, conj_trivial, Pi.sub_apply]
    ring

private theorem gal_Fphi_sum (h : H1 Ω V) {M : Model 2} {χ : ℝ}
    (hc : CoefficientAssumptions M χ)
    (φ μ σ : V) (v : Fin 2 → L2 Ω) (y : κ → ℝ) (w : κ → V) {R : ℝ}
    (ha : ∀ᵐ y ∂mΩ, |h.J φ y| ≤ R)
    (hb : ∀ᵐ y ∂mΩ, |h.J σ y| ≤ R) :
    Fphi h M φ μ σ v (w ⊛ y) = ∑ k, y k * Fphi h M φ μ σ v (w k) := by
  simp only [gal_Fphi h hc φ μ σ v _ ha hb]
  obtain ⟨-, -, -, -, hm, hn, -, h1, h2, h3, h4, -⟩ := hc
  obtain ⟨m1, B1, m2⟩ := gal_comp (H := fun a _ => M.m a) (hm.comp continuous_fst) _ _ ha hb
  obtain ⟨n1, B2, n2⟩ := gal_comp h1 _ _ ha hb
  obtain ⟨p1, B3, p2⟩ := gal_comp h2 _ _ ha hb
  simp only [map_sum, map_smul, gal_tri_sum_right m1 m2, gal_tri_sum_right n1 n2,
    gal_tri_sum_right p1 p2, gal_tri_sum_right (Lp.aestronglyMeasurable (h.J φ)) ha,
    Fin.sum_univ_two, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem gal_Fsig_sum [IsFiniteMeasure (surfaceMeasure Ω)] (h : H1 Ω V)
    {M : Model 2} {χ : ℝ} (hc : CoefficientAssumptions M χ) (b : ℝ)
    (φ μ σ : V) (v : Fin 2 → L2 Ω) (β : Lp ℝ 2 (surfaceMeasure Ω)) (y : κ → ℝ) (w : κ → V)
    {R : ℝ} (ha : ∀ᵐ y ∂mΩ, |h.J φ y| ≤ R)
    (hb : ∀ᵐ y ∂mΩ, |h.J σ y| ≤ R) :
    Fsig h M χ b φ μ σ v β (w ⊛ y) = ∑ k, y k * Fsig h M χ b φ μ σ v β (w k) := by
  simp only [gal_Fsig h hc b φ μ σ v β _ ha hb]
  obtain ⟨-, -, -, -, hm, hn, -, h1, h2, h3, h4, -⟩ := hc
  obtain ⟨m1, B1, m2⟩ := gal_comp (H := fun a _ => M.n a) (hn.comp continuous_fst) _ _ ha hb
  obtain ⟨n1, B2, n2⟩ := gal_comp h3 _ _ ha hb
  obtain ⟨p1, B3, p2⟩ := gal_comp h4 _ _ ha hb
  simp only [map_sum, map_smul, gal_tri_sum_right m1 m2, gal_tri_sum_right n1 n2,
    gal_tri_sum_right p1 p2, gal_tri_sum_right (Lp.aestronglyMeasurable (h.J σ)) hb,
    inner_sum, real_inner_smul_right, Finset.mul_sum,
    Fin.sum_univ_two, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end

section

open scoped ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {κ : Type} [Fintype κ]

local notation "mΩ" => volume.restrict Ω
local notation:67 w:68 " ⊛ " z:68 => ∑ k, z k • w k

private structure gal_good (T : ℝ) {X : Type} [NormedAddCommGroup X] (q : ℝ → X → ℝ) : Prop where
  cont : ∀ t, Continuous (q t)
  meas : ∀ x, AEStronglyMeasurable (fun t => q t x) (tm T)
  bdd : ∀ R : ℝ, ∃ g : ℝ → ℝ, Integrable g (tm T) ∧ ∀ᵐ t ∂(tm T), ∀ x, ‖x‖ ≤ R → |q t x| ≤ g t

section good

variable {T : ℝ} {X : Type} [NormedAddCommGroup X]

private theorem gal_good.add {p q : ℝ → X → ℝ} (hp : gal_good T p) (hq : gal_good T q) :
    gal_good T fun t x => p t x + q t x := by
  refine ⟨fun t => (hp.cont t).add (hq.cont t), fun x => (hp.meas x).add (hq.meas x), fun R => ?_⟩
  obtain ⟨g, hg, hg'⟩ := hp.bdd R
  obtain ⟨g', hg1, hg1'⟩ := hq.bdd R
  refine ⟨_, hg.add hg1, ?_⟩
  filter_upwards [hg', hg1'] with t h1 h2 x hx
  exact (abs_add_le _ _).trans (add_le_add (h1 x hx) (h2 x hx))

private theorem gal_good.sum {κ : Type} (s : Finset κ) {p : κ → ℝ → X → ℝ}
    (hp : ∀ k ∈ s, gal_good T (p k)) : gal_good T fun t x => ∑ k ∈ s, p k t x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => continuous_const, fun _ => aestronglyMeasurable_const,
      fun R => ⟨fun _ => 0, integrable_zero _ _ _, by simp⟩⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hp a (Finset.mem_insert_self _ _)).add
      (ih fun k hk => hp k (Finset.mem_insert_of_mem hk))

private theorem gal_good.mul [ProperSpace X] {q : ℝ → X → ℝ} (hq : gal_good T q) {B : X → ℝ}
    (hB : Continuous B) : gal_good T fun t x => B x * q t x := by
  refine ⟨fun t => hB.mul (hq.cont t), fun x => (hq.meas x).const_mul _, fun R => ?_⟩
  obtain ⟨g, hg, hg'⟩ := hq.bdd R
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn hB.continuousOn
  refine ⟨_, hg.const_mul C, ?_⟩
  filter_upwards [hg'] with t h1 x hx
  rw [abs_mul]
  have h2 := hC x (by simpa using hx)
  exact mul_le_mul h2 (h1 x hx) (abs_nonneg _) ((norm_nonneg _).trans h2)

private theorem gal_good.of_int {g : ℝ → ℝ} (hg : Integrable g (tm T)) :
    gal_good T fun t (_ : X) => g t :=
  ⟨fun _ => continuous_const, fun _ => hg.aestronglyMeasurable,
    fun _ => ⟨_, hg.abs, ae_of_all _ fun _ _ _ => le_rfl⟩⟩

private theorem gal_good.of_cont [ProperSpace X] {B : X → ℝ} (hB : Continuous B) :
    gal_good T fun _ x => B x := by
  simpa using (gal_good.of_int (T := T) (integrable_const (1 : ℝ))).mul hB

end good

private theorem gal_good_vec {T : ℝ}
    {f : ℝ → (κ → ℝ) × (κ → ℝ) → (κ → ℝ) × (κ → ℝ)}
    (h1 : ∀ k, gal_good T fun t x => (f t x).1 k) (h2 : ∀ k, gal_good T fun t x => (f t x).2 k) :
    (∀ t, Continuous (f t)) ∧ (∀ x, AEStronglyMeasurable (fun t => f t x) (tm T)) ∧
      ∀ R : ℝ, ∃ g : ℝ → ℝ, Integrable g (tm T) ∧
        ∀ᵐ t ∂(tm T), ∀ x, ‖x‖ ≤ R → ‖f t x‖ ≤ g t := by
  refine ⟨fun t => ?_, fun x => ?_, fun R => ?_⟩
  · exact (continuous_pi fun k => (h1 k).cont t).prodMk (continuous_pi fun k => (h2 k).cont t)
  · refine AEStronglyMeasurable.prodMk ?_ ?_
    · exact (AEMeasurable.of_eval fun k => ((h1 k).meas x).aemeasurable).aestronglyMeasurable
    · exact (AEMeasurable.of_eval fun k => ((h2 k).meas x).aemeasurable).aestronglyMeasurable
  · choose g hg hg' using fun k => (h1 k).bdd R
    choose g₂ hg₂ hg₂' using fun k => (h2 k).bdd R
    refine ⟨fun t => ∑ k, |g k t| + ∑ k, |g₂ k t|,
      (integrable_finsetSum _ fun k _ => (hg k).abs).add
        (integrable_finsetSum _ fun k _ => (hg₂ k).abs), ?_⟩
    filter_upwards [ae_all_iff.2 hg', ae_all_iff.2 hg₂'] with t e1 e2 x hx
    have s1 : 0 ≤ ∑ k, |g k t| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have s2 : 0 ≤ ∑ k, |g₂ k t| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_)
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_)
    · have := Finset.single_le_sum (f := fun k => |g k t|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)
      have h3 := (e1 k x hx).trans (le_abs_self _)
      rw [Real.norm_eq_abs]
      linarith
    · have := Finset.single_le_sum (f := fun k => |g₂ k t|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)
      have h3 := (e2 k x hx).trans (le_abs_self _)
      rw [Real.norm_eq_abs]
      linarith

private theorem gal_flux (h : H1 Ω V) (w : κ → V) {R : ℝ}
    (hw : ∀ k, ∀ᵐ x ∂mΩ, |h.J (w k) x| ≤ R) {X : Type} [TopologicalSpace X]
    {y z : X → κ → ℝ} (hy : Continuous y) (hz : Continuous z) :
    ∃ F : X → Fin 2 → L2 Ω, Continuous F ∧ ∀ x i, F x i =ᵐ[mΩ]
      fun a => h.J (w ⊛ y x) a * h.G i (w ⊛ z x) a := by
  choose P hP hP' using fun (k l : κ) (i : Fin 2) =>
    gal_tri_rep (Lp.aestronglyMeasurable (h.J (w k))) (hw k) (h.G i (w l))
  refine ⟨fun x i => ∑ k, ∑ l, (y x k * z x l) • P k l i, ?_, fun x i => ?_⟩
  · refine continuous_pi fun i => ?_
    refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => ?_
    exact (((continuous_apply k).comp hy).mul ((continuous_apply l).comp hz)).smul
      continuous_const
  · refine (Lp.coeFn_finsetSum _ _).trans ?_
    have h1 : ∀ᵐ a ∂mΩ, ∀ k, (∑ l, (y x k * z x l) • P k l i : L2 Ω) a =
        ∑ l, (y x k * z x l) * (h.J (w k) a * h.G i (w l) a) := by
      rw [ae_all_iff]
      intro k
      have h2 := gal_lc_ae (ContinuousLinearMap.id ℝ (L2 Ω)) (fun l => P k l i)
        (fun l => y x k * z x l)
      have h3 : ∀ᵐ a ∂mΩ, ∀ l, P k l i a = h.J (w k) a * h.G i (w l) a :=
        ae_all_iff.2 fun l => hP k l i
      filter_upwards [h2, h3] with a e2 e3
      simp only [ContinuousLinearMap.id_apply] at e2
      rw [e2]
      simp only [e3]
    filter_upwards [h1, gal_lc_ae h.J w (y x), gal_lc_ae (h.G i) w (z x)] with a e1 e2 e3
    rw [Finset.sum_apply, e2, e3, Finset.sum_mul_sum]
    simp only [e1]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring

private theorem gal_conv (h : H1 Ω V) (w : κ → V) {R T : ℝ}
    (hw : ∀ k, ∀ᵐ x ∂mΩ, |h.J (w k) x| ≤ R)
    {X : Type} [NormedAddCommGroup X] [ProperSpace X]
    {y : X → κ → ℝ} (hy : Continuous y) {a : ℝ → L2 Ω} (ha : Integrable a (tm T)) {c : X → L2 Ω}
    (hc : Continuous c) (b : L2 Ω) :
    gal_good T fun t x => gal_tri (h.J (w ⊛ y x)) (a t + c x) b := by
  choose P hP hP' using fun k => gal_tri_rep (Lp.aestronglyMeasurable (h.J (w k))) (hw k) b
  have key : ∀ t x, gal_tri (h.J (w ⊛ y x)) (a t + c x) b =
      ∑ k, y x k * (⟪a t, P k⟫ + ⟪c x, P k⟫) := by
    intro t x
    have h1 : gal_tri (h.J (w ⊛ y x)) (a t + c x) b =
        ∑ k, y x k * gal_tri (h.J (w k)) (a t + c x) b := by
      unfold gal_tri
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun k _ => (gal_tri_int (Lp.aestronglyMeasurable (h.J (w k)))
        (hw k) (a t + c x) b).const_mul _]
      refine integral_congr_ae ?_
      filter_upwards [gal_lc_ae h.J w (y x)] with z hz
      rw [hz, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    simp only [hP', inner_add_left]
  simp only [key]
  refine gal_good.sum _ fun k _ => gal_good.mul (gal_good.add ?_ ?_)
    ((continuous_apply k).comp hy)
  · exact gal_good.of_int (ha.inner_const (𝕜 := ℝ) _)
  · exact gal_good.of_cont (hc.inner continuous_const)

private theorem gal_bdd (h : H1 Ω V) (w : κ → V) {R : ℝ}
    (hw : ∀ k, ∀ᵐ x ∂mΩ, |h.J (w k) x| ≤ R) (z : κ → ℝ) :
    ∀ᵐ y ∂mΩ, |h.J (w ⊛ z) y| ≤ ∑ k, |z k| * R := by
  filter_upwards [ae_all_iff.2 hw, gal_lc_ae h.J w z] with y h1 h2
  rw [h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h1 k) (abs_nonneg _)

private theorem gal_cont' {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H))
    (h : H1 Ω V) (w : κ → V) {R : ℝ}
    (hw : ∀ k, ∀ᵐ x ∂mΩ, |h.J (w k) x| ≤ R) (L : V →L[ℝ] L2 Ω)
    {m : (κ → ℝ) × (κ → ℝ) → κ → ℝ} (hm : Continuous m) (b : L2 Ω) :
    Continuous fun x : (κ → ℝ) × (κ → ℝ) =>
      gal_tri (fun y => H (h.J (w ⊛ x.1) y) (h.J (w ⊛ x.2) y))
        (L (w ⊛ m x)) b := by
  have key : ∀ x : (κ → ℝ) × (κ → ℝ),
      gal_tri (fun y => H (h.J (w ⊛ x.1) y) (h.J (w ⊛ x.2) y))
        (L (w ⊛ m x)) b = ∑ l, m x l *
      gal_tri (fun y => H (h.J (w ⊛ x.1) y) (h.J (w ⊛ x.2) y)) (L (w l)) b := by
    intro x
    have h1 : ∀ᵐ y ∂mΩ, |h.J (w ⊛ x.1) y| ≤
        ∑ k, |x.1 k| * R + ∑ k, |x.2 k| * R := by
      filter_upwards [gal_bdd h w hw x.1, gal_bdd h w hw x.2] with y e1 e2
      linarith [(abs_nonneg _).trans e2]
    have h2 : ∀ᵐ y ∂mΩ, |h.J (w ⊛ x.2) y| ≤
        ∑ k, |x.1 k| * R + ∑ k, |x.2 k| * R := by
      filter_upwards [gal_bdd h w hw x.1, gal_bdd h w hw x.2] with y e1 e2
      linarith [(abs_nonneg _).trans e1]
    obtain ⟨m1, B1, m2⟩ := gal_comp hH _ _ h1 h2
    have e : L (w ⊛ m x) = ∑ k, m x k • L (w k) := by simp only [map_sum, map_smul]
    rw [e]
    exact gal_tri_sum_left m1 m2 (m x) (fun k => L (w k)) b
  simp only [key]
  exact continuous_finsetSum _ fun l _ => ((continuous_apply l).comp hm).mul
    (gal_cont hH h w hw _ _)

private theorem gal_bdd2 (h : H1 Ω V) (w : κ → V) {R : ℝ}
    (hw : ∀ k, ∀ᵐ x ∂mΩ, |h.J (w k) x| ≤ R) (y z : κ → ℝ) :
    ∃ R' : ℝ, (∀ᵐ a ∂mΩ, |h.J (w ⊛ y) a| ≤ R') ∧
      ∀ᵐ a ∂mΩ, |h.J (w ⊛ z) a| ≤ R' := by
  refine ⟨max (∑ k, |y k| * R) (∑ k, |z k| * R), ?_, ?_⟩
  · filter_upwards [gal_bdd h w hw y] with a e1 using e1.trans (le_max_left _ _)
  · filter_upwards [gal_bdd h w hw z] with a e1 using e1.trans (le_max_right _ _)

private theorem gal_good_phi (h : H1 Ω V) (w : κ → V) {R T : ℝ}
    (hw : ∀ k, ∀ᵐ x ∂mΩ, |h.J (w k) x| ≤ R) {M : Model 2} {χ : ℝ}
    (hc : CoefficientAssumptions M χ) {m : (κ → ℝ) × (κ → ℝ) → κ → ℝ} (hm : Continuous m)
    {a : ℝ → Fin 2 → L2 Ω} (ha : ∀ i, Integrable (fun t => a t i) (tm T))
    {c : (κ → ℝ) × (κ → ℝ) → Fin 2 → L2 Ω} (hcc : Continuous c) (ζ : V) :
    gal_good T fun t (x : (κ → ℝ) × (κ → ℝ)) => Fphi h M (w ⊛ x.1) (w ⊛ m x)
      (w ⊛ x.2) (fun i => a t i + c x i) ζ := by
  have key := fun (t : ℝ) (x : (κ → ℝ) × (κ → ℝ)) =>
    gal_Fphi h hc (w ⊛ x.1) (w ⊛ m x) (w ⊛ x.2)
      (fun i => a t i + c x i) ζ (gal_bdd2 h w hw x.1 x.2).choose_spec.1
      (gal_bdd2 h w hw x.1 x.2).choose_spec.2
  simp only [key]
  obtain ⟨-, -, -, -, hm', -, -, h1, h2, -⟩ := hc
  refine gal_good.add (gal_good.of_cont ?_) (gal_good.sum _ fun i _ =>
    gal_conv h w hw continuous_fst (ha i) ((continuous_apply i).comp hcc) _)
  refine ((continuous_finsetSum _ fun i _ => ?_).neg.add ?_).sub ?_
  · exact gal_cont' (H := fun a _ => M.m a) (hm'.comp continuous_fst) h w hw (h.G i) hm _
  · exact gal_cont h1 h w hw _ _
  · exact gal_cont' h2 h w hw h.J hm _

private theorem gal_good_sig [IsFiniteMeasure (surfaceMeasure Ω)] (h : H1 Ω V)
    (w : κ → V) {R T : ℝ}
    (hw : ∀ k, ∀ᵐ x ∂mΩ, |h.J (w k) x| ≤ R) {M : Model 2} {χ : ℝ}
    (hc : CoefficientAssumptions M χ) {m : (κ → ℝ) × (κ → ℝ) → κ → ℝ} (hm : Continuous m)
    {a : ℝ → Fin 2 → L2 Ω} (ha : ∀ i, Integrable (fun t => a t i) (tm T))
    {c : (κ → ℝ) × (κ → ℝ) → Fin 2 → L2 Ω} (hcc : Continuous c) (b : ℝ)
    {β : ℝ → Lp ℝ 2 (surfaceMeasure Ω)} (hβ : Integrable β (tm T)) (ζ : V) :
    gal_good T fun t (x : (κ → ℝ) × (κ → ℝ)) => Fsig h M χ b (w ⊛ x.1)
      (w ⊛ m x) (w ⊛ x.2) (fun i => a t i + c x i) (β t) ζ := by
  have key := fun (t : ℝ) (x : (κ → ℝ) × (κ → ℝ)) =>
    gal_Fsig h hc b (w ⊛ x.1) (w ⊛ m x) (w ⊛ x.2)
      (fun i => a t i + c x i) (β t) ζ (gal_bdd2 h w hw x.1 x.2).choose_spec.1
      (gal_bdd2 h w hw x.1 x.2).choose_spec.2
  simp only [key]
  obtain ⟨-, -, -, -, -, hn', -, -, -, h1, h2, -⟩ := hc
  have e1 : ∀ x : (κ → ℝ) × (κ → ℝ), M.D • (w ⊛ x.2) - χ • (w ⊛ x.1) =
      ∑ k, (M.D * x.2 k - χ * x.1 k) • w k := fun x => by
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, sub_smul, mul_smul]
  refine gal_good.add (gal_good.add (gal_good.of_cont ?_) (gal_good.sum _ fun i _ =>
    gal_conv h w hw continuous_snd (ha i) ((continuous_apply i).comp hcc) _)) ?_
  · refine ((continuous_finsetSum _ fun i _ => ?_).neg.sub ?_).add ?_
    · simp only [e1]
      exact gal_cont' (H := fun a _ => M.n a) (hn'.comp continuous_fst) h w hw (h.G i)
        (m := fun x k => M.D * x.2 k - χ * x.1 k) (by fun_prop) _
    · exact gal_cont h1 h w hw _ _
    · exact gal_cont' h2 h w hw h.J hm _
  · have e2 : ∀ (t : ℝ) (x : (κ → ℝ) × (κ → ℝ)), b * ⟪β t - h.Tr (w ⊛ x.2), h.Tr ζ⟫ =
        b * ⟪β t, h.Tr ζ⟫ + -(b * ⟪h.Tr (w ⊛ x.2), h.Tr ζ⟫) := fun t x => by
      rw [inner_sub_left]; ring
    simp only [e2]
    refine gal_good.add (gal_good.of_int ((hβ.inner_const (𝕜 := ℝ) _).const_mul b))
      (gal_good.of_cont ?_)
    have : Continuous fun x : (κ → ℝ) × (κ → ℝ) => w ⊛ x.2 := by fun_prop
    exact (continuous_const.mul ((h.Tr.continuous.comp this).inner continuous_const)).neg

end

section

open scoped ENNReal ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {κ : Type} [Fintype κ]

local notation "mΩ" => volume.restrict Ω
local notation:67 w:68 " ⊛ " z:68 => ∑ k, z k • w k

private theorem gal_bessel {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ι → H}
    (hb : Orthonormal ℝ b) (s : Finset ι) (y : H) : ‖∑ k : s, ⟪b k, y⟫ • b k‖ ≤ ‖y‖ := by
  set P := ∑ k : s, ⟪b k, y⟫ • b k
  have h1 : ∀ k : s, ⟪b k, P⟫ = ⟪b k, y⟫ := fun k => by
    have := (hb.comp ((↑) : s → ι) Subtype.val_injective).inner_right_fintype
      (fun k : s => ⟪b k, y⟫) k
    exact this
  have h2 : ⟪P, P⟫ = ⟪P, y⟫ := by
    change ⟪∑ k : s, ⟪b k, y⟫ • b k, P⟫ = ⟪∑ k : s, ⟪b k, y⟫ • b k, y⟫
    simp only [sum_inner, real_inner_smul_left, h1]
  have h3 : ‖P‖ * ‖P‖ ≤ ‖P‖ * ‖y‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, h2]
    exact real_inner_le_norm _ _
  rcases (norm_nonneg P).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h3 h0

private theorem gal_coef (h : H1 Ω V) (G : Eig h.J) (s : Finset G.ι) (a : s → ℝ) (i : s) :
    ⟪G.e i, h.J (G.w ⊛ a)⟫ = a i := by
  have := (G.e.orthonormal.comp ((↑) : s → G.ι) Subtype.val_injective).inner_right_fintype a i
  simpa [map_sum, map_smul, G.J_w] using this

private theorem gal_one (h : H1 Ω V) (G : Eig h.J) (s : Finset G.ι)
    (hs : ∀ i, G.lam i = 1 → i ∈ s) :
    h.one = ∑ k : s, ⟪G.e k, h.J h.one⟫ • G.w k := by
  apply h.inj
  apply G.e.repr.injective
  ext i
  rw [G.e.repr_apply_apply, G.e.repr_apply_apply]
  by_cases hi : i ∈ s
  · exact (gal_coef h G s (fun k => ⟪G.e k, h.J h.one⟫) ⟨i, hi⟩).symm
  · have h1 : ⟪G.e i, h.J h.one⟫ = 0 := by
      have e1 := G.inner_w i h.one
      have e2 := h.inner_eq (G.w i) h.one
      simp only [h.one_G, inner_zero_right, Finset.sum_const_zero, add_zero, G.J_w] at e2
      have e3 : (G.lam i - 1) * ⟪G.e i, h.J h.one⟫ = 0 := by rw [sub_mul, ← e1, e2]; ring
      rcases mul_eq_zero.1 e3 with h4 | h4
      · exact absurd (hs i (by linarith)) hi
      · exact h4
    rw [h1, map_sum, inner_sum]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, G.J_w, real_inner_smul_right, G.e.orthonormal.2, mul_zero]
    rintro rfl
    exact hi k.2

private theorem gal_reg (h : H1 Ω V) (w : κ → V)
    (hw : ∀ k, ∃ g : Fin 2 → V, Reg2 h (w k) g) (a : κ → ℝ) :
    ∃ g : Fin 2 → V, Reg2 h (w ⊛ a) g := by
  choose g hg using hw
  refine ⟨fun i => ∑ k, a k • g k i, fun i => ?_⟩
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [hg k i]

private theorem gal_mean (h : H1 Ω V) (G : Eig h.J) (s : Finset G.ι) (hs : ∀ i, G.lam i = 1 → i ∈ s)
    [IsFiniteMeasure mΩ] {M : Model 2} {χ : ℝ} {φ σ : V} {m : s → ℝ}
    (hm : ∀ y : s → ℝ, Fmu h M χ φ σ (G.w ⊛ y) = ∑ k, y k * m k) :
    ∫ x in Ω, h.J (G.w ⊛ m) x = Fmu h M χ φ σ h.one := by
  rw [gal_one h G s hs, hm]
  have h1 : ∫ x in Ω, h.J (G.w ⊛ m) x = ⟪h.J h.one, h.J (G.w ⊛ m)⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h.one_J] with y hy
    rw [hy]; simp
  rw [h1]
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, G.J_w]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]; ring

private theorem gal_darcy_congr {h : H1 Ω V} {K χ : ℝ} {γ γ' : E 2 → ℝ} {φ μ σ p : V}
    {v : Fin 2 → L2 Ω} (hd : Darcy h K χ γ φ μ σ p v) (hγ : γ =ᵐ[mΩ] γ') :
    Darcy h K χ γ' φ μ σ p v := by
  refine ⟨hd.1, hd.2.1, fun ζ => ?_, hd.2.2.2⟩
  rw [hd.2.2.1 ζ]
  refine integral_congr_ae ?_
  filter_upwards [hγ] with x hx
  rw [hx]

private theorem gal_darcy (h : H1 Ω V) {K χ : ℝ} {N : (L2 Ω × (Fin 2 → L2 Ω)) →L[ℝ] V}
    (hN : ∀ (γ : L2 Ω) (F : Fin 2 → L2 Ω), (∫ x in Ω, h.J (N (γ, F)) x = 0) ∧
      ((∫ x in Ω, γ x = 0) → ∀ ζ, ∑ i, ⟪h.G i (N (γ, F)), h.G i ζ⟫ =
        ⟪γ, h.J ζ⟫ + ∑ i, ⟪F i, h.G i ζ⟫)) {φ μ σ : V} {γ : L2 Ω} (hγ : ∫ x in Ω, γ x = 0)
    {F : Fin 2 → L2 Ω}
    (hF : ∀ i, F i =ᵐ[mΩ] fun a => h.J (μ + χ • σ) a * h.G i φ a) :
    Darcy h K χ γ φ μ σ (N ((1 / K) • γ, F))
      (fun i => -(K • (h.G i (N ((1 / K) • γ, F)) - F i))) := by
  have e0 : ∀ᵐ a ∂mΩ, h.J (μ + χ • σ) a = h.J μ a + χ * h.J σ a := by
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (h.J μ) (χ • h.J σ), Lp.coeFn_smul χ (h.J σ)] with a e1 e2
    rw [e1, Pi.add_apply, e2]; rfl
  have hF' : ∀ i, F i =ᵐ[mΩ]
      fun a => (h.J μ a + χ * h.J σ a) * h.G i φ a := fun i => by
    filter_upwards [hF i, e0] with a e1 e2
    rw [e1, e2]
  have h1 : ∀ᵐ a ∂mΩ, ((1 / K) • γ : L2 Ω) a = 1 / K * γ a := by
    filter_upwards [Lp.coeFn_smul (1 / K) γ] with a e1
    rw [e1]; rfl
  refine ⟨fun i => (Lp.memLp (F i)).ae_eq (hF' i), (hN _ _).1, fun ζ => ?_, fun i => ?_⟩
  · rw [(hN _ _).2 (by rw [integral_congr_ae h1, integral_const_mul, hγ, mul_zero]) ζ]
    simp only [L2.inner_def, Fin.sum_univ_two]
    have i1 := fun a b : L2 Ω => L2.integrable_inner (𝕜 := ℝ) a b
    have i2 : Integrable (fun a => ⟪F 0 a, h.G 0 ζ a⟫ + ⟪F 1 a, h.G 1 ζ a⟫)
        mΩ := (i1 _ _).add (i1 _ _)
    rw [← integral_add (i1 _ _) (i1 _ _), ← integral_add (i1 _ _) i2]
    refine integral_congr_ae ?_
    filter_upwards [h1, hF' 0, hF' 1] with a e1 e2 e3
    simp only [RCLike.inner_apply, conj_trivial, e1, e2, e3]
    ring
  · filter_upwards [hF' i, Lp.coeFn_neg (K • (h.G i (N ((1 / K) • γ, F)) - F i)),
      Lp.coeFn_smul K (h.G i (N ((1 / K) • γ, F)) - F i),
      Lp.coeFn_sub (h.G i (N ((1 / K) • γ, F))) (F i)] with a e1 e2 e3 e4
    rw [e2, Pi.neg_apply, e3, Pi.smul_apply, e4, Pi.sub_apply, e1, smul_eq_mul]

private theorem gal_slice {S : Measure (E 2)} [IsFiniteMeasure S] {T : ℝ} {f : ℝ → E 2 → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) ((tm T).prod S))
    (hm : ∀ᵐ t ∂(tm T), MemLp (f t) 2 S) {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hb : eLpNorm (fun t => eLpNorm (f t) 2 S) q (tm T) < ⊤) :
    ∃ g : ℝ → Lp ℝ 2 S, MemLp g 2 (tm T) ∧ (∀ᵐ t ∂(tm T), g t =ᵐ[S] f t) := by
  classical
  let g : ℝ → Lp ℝ 2 S := fun t => if ht : MemLp (f t) 2 S then ht.toLp (f t) else 0
  have hg : ∀ᵐ t ∂(tm T), g t =ᵐ[S] f t := by
    filter_upwards [hm] with t ht
    simp only [g, dite_eq_left ht]
    exact ht.coeFn_toLp
  have hgm : AEStronglyMeasurable g (tm T) := by
    refine NeumannToolkit.aesm_of_inner fun z => ?_
    have h1 : AEStronglyMeasurable (fun y : ℝ × E 2 => z y.2 * f y.1 y.2) ((tm T).prod S) :=
      (Lp.aestronglyMeasurable z).comp_snd.mul hf
    refine h1.integral_prod_right'.congr ?_
    filter_upwards [hg] with t ht
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ht] with y hy
    rw [hy]
    simp [mul_comm]
  suffices h1 : eLpNorm g q (tm T) ≤ eLpNorm (fun t => eLpNorm (f t) 2 S) q (tm T) from
    ⟨g, MemLp.mono_exponent (show MemLp g q (tm T) from
      (memLp_iff_eLpNorm_of_ne_zero (two_pos.trans_le hq).ne').2 (h1.trans_lt hb)) hq, hg⟩
  refine eLpNorm_mono_eNorm_ae hgm ?_
  filter_upwards [hg] with t ht
  rw [Lp.eNorm_def, eLpNorm_congr_ae ht]
  exact le_rfl

private theorem gal_memae {S : Measure (E 2)} {T : ℝ} {f : ℝ → E 2 → ℝ}
    (hb : eLpNorm (fun t => eLpNorm (f t) 2 S) 2 (tm T) < ⊤) :
    ∀ᵐ t ∂(tm T), MemLp (f t) 2 S := by
  have h2 : AEStronglyMeasurable (fun t => eLpNorm (f t) 2 S) (tm T) :=
    ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hb).aestronglyMeasurable
  have h3 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by simp) (by simp)
    h2).1 hb
  have h4 := ae_lt_top' (h2.aemeasurable.eNorm.pow_const _) h3.ne
  filter_upwards [h4] with t ht
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  by_contra h5
  rw [not_lt, top_le_iff] at h5
  simp [h5] at ht

private theorem gal_sumcongr (w : κ → V) (m a : κ → ℝ) (χ : ℝ) :
    ∑ k, (m k + χ * a k) • w k = (w ⊛ m) + χ • (w ⊛ a) := by
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, add_smul, mul_smul]

private theorem gal_test [IsFiniteMeasure (surfaceMeasure Ω)] (h : H1 Ω V) (G : Eig h.J)
    (s : Finset G.ι)
    (hs : ∀ i, G.lam i = 1 → i ∈ s) {M : Model 2} {χ : ℝ} (hc : CoefficientAssumptions M χ)
    {R' : ℝ} {φ μ σ : V} {x1 x2 m : s → ℝ} (hφ : G.w ⊛ x1 = φ)
    (hμ : G.w ⊛ m = μ) (hσ : G.w ⊛ x2 = σ)
    (r1 : ∀ᵐ y ∂mΩ, |h.J φ y| ≤ R')
    (r2 : ∀ᵐ y ∂mΩ, |h.J σ y| ≤ R')
    (hm : ∀ y : s → ℝ, Fmu h M χ φ σ (G.w ⊛ y) = ∑ k, y k * m k) (b : ℝ)
    (v : Fin 2 → L2 Ω) (β : Lp ℝ 2 (surfaceMeasure Ω)) :
    Fmu h M χ φ σ (∑ k : s, Fphi h M φ μ σ v (G.w k) • G.w k) +
      ⟪h.J (M.D • σ + χ • (h.one - φ)),
        h.J (∑ k : s, Fsig h M χ b φ μ σ v β (G.w k) • G.w k)⟫ =
      Fphi h M φ μ σ v μ + Fsig h M χ b φ μ σ v β (M.D • σ + χ • (h.one - φ)) := by
  rw [hm]
  have hz : M.D • σ + χ • (h.one - φ) =
      ∑ k : s, ⟪G.e k, h.J (M.D • σ + χ • (h.one - φ))⟫ • G.w k := by
    have e1 : M.D • σ + χ • (h.one - φ) =
        ∑ k : s, (M.D * x2 k + χ * (⟪G.e k, h.J h.one⟫ - x1 k)) • G.w k := by
      conv_lhs => rw [gal_one h G s hs, ← hφ, ← hσ]
      simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      module
    conv_lhs => rw [e1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e1, gal_coef]
  have e1 : Fphi h M φ μ σ v μ = ∑ k, m k * Fphi h M φ μ σ v (G.w k) := by
    have e0 := gal_Fphi_sum h hc φ μ σ v m (fun k : s => G.w k) r1 r2
    rwa [hμ] at e0
  have e2 : Fsig h M χ b φ μ σ v β (M.D • σ + χ • (h.one - φ)) =
      ∑ k : s, ⟪G.e k, h.J (M.D • σ + χ • (h.one - φ))⟫ * Fsig h M χ b φ μ σ v β (G.w k) := by
    conv_lhs => rw [hz]
    exact gal_Fsig_sum h hc b φ μ σ v β _ (fun k : s => G.w k) r1 r2
  rw [e1, e2]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, G.J_w, real_inner_smul_right, real_inner_comm, mul_comm]

private theorem gal_init (h : H1 Ω V) (G : Eig h.J) (s : Finset G.ι) (φ₀ : V) (σ₁ : L2 Ω) :
    ‖∑ k : s, ⟪G.e k, h.J φ₀⟫ • G.w k‖ ≤ ‖φ₀‖ ∧
      ‖h.J (∑ k : s, ⟪G.e k, σ₁⟫ • G.w k)‖ ≤ ‖σ₁‖ := by
  constructor
  · have e2 : ∑ k : s, ⟪G.e k, h.J φ₀⟫ • G.w k = ∑ k : s, ⟪G.f k, φ₀⟫ • G.f k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hl := G.lam_pos k
      rw [G.f_eq, real_inner_smul_left, G.inner_w, smul_smul]
      congr 1
      have h6 : (√(G.lam k))⁻¹ * (√(G.lam k))⁻¹ * G.lam k = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hl.le, inv_mul_cancel₀ hl.ne']
      linear_combination (-⟪G.e k, h.J φ₀⟫) * h6
    rw [e2]
    exact gal_bessel G.f.orthonormal s φ₀
  · have e2 : h.J (∑ k : s, ⟪G.e k, σ₁⟫ • G.w k) = ∑ k : s, ⟪G.e k, σ₁⟫ • G.e k := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, G.J_w]
    rw [e2]
    exact gal_bessel G.e.orthonormal s σ₁

private theorem gal_coer (h : H1 Ω V) (G : Eig h.J) (s : Finset G.ι) (x : (s → ℝ) × (s → ℝ)) {B : ℝ}
    (hB : ‖G.w ⊛ x.1‖ ^ 2 + ‖h.J (G.w ⊛ x.2)‖ ^ 2 ≤ B) : ‖x‖ ≤ √B := by
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_)
    ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_)
  · refine Real.le_sqrt_of_sq_le ?_
    have e1 : ‖x.1 k‖ ≤ ‖G.w ⊛ x.1‖ := by
      rw [← gal_coef h G s x.1 k]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [G.e.orthonormal.1, one_mul]
      exact sob_J_le h _
    have e2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    have e3 : 0 ≤ ‖h.J (G.w ⊛ x.2)‖ ^ 2 := by positivity
    linarith
  · refine Real.le_sqrt_of_sq_le ?_
    have e1 : ‖x.2 k‖ ≤ ‖h.J (G.w ⊛ x.2)‖ := by
      rw [← gal_coef h G s x.2 k]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [G.e.orthonormal.1, one_mul]
    have e2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    have e3 : 0 ≤ ‖G.w ⊛ x.1‖ ^ 2 := by positivity
    linarith

private theorem gal_Elin (h : H1 Ω V) [DecidableEq κ] (w : κ → V) {M : Model 2}
    {χ : ℝ} {x : (κ → ℝ) × (κ → ℝ)} {E' : ((κ → ℝ) × (κ → ℝ)) →L[ℝ] ℝ}
    (hE : ∀ y, E' y = Fmu h M χ (w ⊛ x.1) (w ⊛ x.2) (w ⊛ y.1) +
        ⟪h.J (M.D • (w ⊛ x.2) + χ • (h.one - w ⊛ x.1)),
          h.J (w ⊛ y.2)⟫) (y : κ → ℝ) :
    Fmu h M χ (w ⊛ x.1) (w ⊛ x.2) (w ⊛ y) =
      ∑ k, y k * E' (Pi.single k 1, 0) := by
  have e1 := hE (y, 0)
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero, inner_zero_right,
    add_zero] at e1
  rw [← e1]
  have e2 : (y, (0 : κ → ℝ)) = ∑ k, y k • ((Pi.single k 1 : κ → ℝ), (0 : κ → ℝ)) := by
    rw [Prod.ext_iff]
    constructor
    · ext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [e2, map_sum]
  simp only [map_smul, smul_eq_mul]

end

section

open scoped ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable [CompleteSpace V]

local notation "mΩ" => volume.restrict Ω
local notation:67 w:68 " ⊛ " z:68 => ∑ k, z k • w k

set_option maxHeartbeats 4000000 in
-- the assembly of the Galerkin system is one long proof
private theorem galerkin (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) (M : Model 2) {T : ℝ}
    (hT : 0 < T) (hM : DataAssumptions M Ω T) (φ₀ : V)
    (hφ₀ : h.J φ₀ =ᵐ[volume.restrict Ω] M.φ₀) (χ₁ L : ℝ) (hc : CoefficientAssumptions M χ₁) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ K χ b, Par M χ₁ L K χ b → ∀ s : Finset G.ι,
      (∀ i, G.lam i = 1 → i ∈ s) →
        ∃ (φ μ σ p : ℝ → V) (v : ℝ → Fin 2 → L2 Ω), GSol h G M K χ b T C₀ s φ μ σ p v := by
  classical
  obtain ⟨_, _, _, hΩm⟩ := finite_measures hΩ
  obtain ⟨N, hN⟩ := neumann_solver hΩ h
  obtain ⟨c₁, C₁, hc₁, hC₁, hdiss⟩ := energy_diss hΩ h M χ₁ L hc
  obtain ⟨c₂, C₂, hc₂, hC₂, hlow⟩ := energy_lower hΩ h M χ₁ hc
  obtain ⟨C₃, hC₃, hupp⟩ := energy_upper hΩ h M χ₁ hc
  obtain ⟨hM1, hM2, hM3, hM4, hM5, hM6, -⟩ := hM
  have hprod : volume.restrict (Ioo 0 T ×ˢ Ω) = (tm T).prod mΩ := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  rw [hprod] at hM1
  obtain ⟨Γ, hΓ, hΓ'⟩ := gal_slice hM1 (hM2.mono fun t ht => ht.1) (by norm_num) hM3
  obtain ⟨β, hβ, hβ'⟩ := gal_slice (S := surfaceMeasure Ω) hM4.aestronglyMeasurable
    (gal_memae hM5) le_rfl hM5
  set va := (mΩ).real univ
  have hva : 0 ≤ va := measureReal_nonneg
  set A : ℝ → ℝ := fun t => C₁ * (1 + (‖Γ t‖ ^ 2 + va * ‖β t‖ ^ 2)) * (1 + 1 / c₂) with hAdef
  have hA0 : ∀ t, 0 ≤ A t := fun t => by positivity
  have hAi : Integrable A (tm T) :=
    (((integrable_const _).add (hΓ.integrable_norm_pow'.add
      (hβ.integrable_norm_pow'.const_mul va))).const_mul C₁).mul_const _
  set I := ∫ t in Ioo 0 T, A t with hI
  have hI0 : 0 ≤ I := integral_nonneg hA0
  set σ₁ : L2 Ω := hM6.toLp M.σ₀ with hσ₁
  set B₀ := C₃ * (1 + ‖φ₀‖ ^ 6 + ‖σ₁‖ ^ 2) + C₂ with hB₀
  have hB₀0 : 0 ≤ B₀ := by positivity
  set B := (1 + B₀) * Real.exp I with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B / c₂ + (I * B + B₀) / c₁, by positivity, fun K χ b hP s hs => ?_⟩
  have hcχ := hc.mono hP.χ_pos hP.χ_le
  choose Rr hRr using fun i => (eig_reg hΩ h G i).2
  have hreg : ∀ k : s, ∃ g : Fin 2 → V, Reg2 h (G.w k) g := fun k => (eig_reg hΩ h G k).1
  have hwR : ∀ k : s, ∀ᵐ x ∂mΩ, |h.J (G.w k) x| ≤ ∑ k : s, |Rr k| := by
    intro k
    filter_upwards [hRr k] with x hx
    exact (hx.trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun k : s => |Rr k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k))
  obtain ⟨E', hE'c, hE'd, hE'f⟩ := energy_deriv hΩ h M χ hcχ (fun k : s => G.w k)
    (fun k => ⟨_, hRr k⟩)
  let m : (s → ℝ) × (s → ℝ) → s → ℝ := fun x k => E' x (Pi.single k 1, 0)
  have hmc : Continuous m := continuous_pi fun k => hE'c.clm_apply continuous_const
  have hm : ∀ (x : (s → ℝ) × (s → ℝ)) (y : s → ℝ),
      Fmu h M χ (G.w ⊛ x.1) (G.w ⊛ x.2) (G.w ⊛ y) =
        ∑ k, y k * m x k := by
    exact fun x y => gal_Elin h (fun k : s => G.w k) (hE'f x) y
  obtain ⟨F, hFc, hF⟩ := gal_flux h (fun k : s => G.w k) hwR
    (X := (s → ℝ) × (s → ℝ)) (y := fun x k => m x k + χ * x.2 k) (z := fun x => x.1)
    (by fun_prop) continuous_fst
  let a : ℝ → Fin 2 → L2 Ω := fun t i => -(K • h.G i (N ((1 / K) • Γ t, 0)))
  let c : (s → ℝ) × (s → ℝ) → Fin 2 → L2 Ω := fun x i => -(K • (h.G i (N (0, F x)) - F x i))
  let pp : ℝ → (s → ℝ) × (s → ℝ) → V := fun t x => N ((1 / K) • Γ t, F x)
  let vv : ℝ → (s → ℝ) × (s → ℝ) → Fin 2 → L2 Ω := fun t x i => a t i + c x i
  have hvv : ∀ t x i, vv t x i = -(K • (h.G i (pp t x) - F x i)) := by
    intro t x i
    have e1 : ((1 / K) • Γ t, F x) = ((1 / K) • Γ t, (0 : Fin 2 → L2 Ω)) + (0, F x) := by simp
    simp only [vv, a, c, pp]
    rw [e1, map_add, map_add]
    module
  have ha : ∀ i, MemLp (fun t => a t i) 2 (tm T) := by
    intro i
    let Λ : L2 Ω →L[ℝ] L2 Ω := -(K • (h.G i ∘L N ∘L
      ContinuousLinearMap.inl ℝ (L2 Ω) (Fin 2 → L2 Ω) ∘L
        ((1 / K) • ContinuousLinearMap.id ℝ (L2 Ω))))
    exact Λ.comp_memLp' hΓ
  have hcc : Continuous c := by
    refine continuous_pi fun i => ?_
    have h1 : Continuous fun x => N ((0 : L2 Ω), F x) :=
      N.continuous.comp (continuous_const.prodMk hFc)
    exact ((((h.G i).continuous.comp h1).sub ((continuous_apply i).comp hFc)).const_smul K).neg
  let f : ℝ → (s → ℝ) × (s → ℝ) → (s → ℝ) × (s → ℝ) := fun t x =>
    (fun k => Fphi h M (G.w ⊛ x.1) (G.w ⊛ m x) (G.w ⊛ x.2) (vv t x)
      (G.w k),
    fun k => Fsig h M χ b (G.w ⊛ x.1) (G.w ⊛ m x) (G.w ⊛ x.2)
      (vv t x) (β t) (G.w k))
  obtain ⟨hf1, hf2, hf3⟩ := gal_good_vec (T := T) (f := f)
    (fun k => gal_good_phi h (fun k : s => G.w k) hwR hcχ hmc
      (fun i => (ha i).integrable (by norm_num)) hcc (G.w k))
    (fun k => gal_good_sig h (fun k : s => G.w k) hwR hcχ hmc
      (fun i => (ha i).integrable (by norm_num)) hcc b (hβ.integrable (by norm_num)) (G.w k))
  let W : (s → ℝ) × (s → ℝ) → ℝ := fun x =>
    En h M χ (G.w ⊛ x.1) (G.w ⊛ x.2) + C₂
  let Dis : ℝ → (s → ℝ) × (s → ℝ) → ℝ := fun t x => ‖G.w ⊛ m x‖ ^ 2 +
    ‖G.w ⊛ x.2‖ ^ 2 + 1 / K * ∑ i, ‖vv t x i‖ ^ 2 + b * ‖h.Tr (G.w ⊛ x.2)‖ ^ 2
  have hlow' : ∀ x : (s → ℝ) × (s → ℝ), c₂ * (‖G.w ⊛ x.1‖ ^ 2 +
      ‖h.J (G.w ⊛ x.2)‖ ^ 2) ≤ W x := fun x => hlow χ hP.χ_pos hP.χ_le _ _
  have hW0 : ∀ x, 0 ≤ W x := fun x => le_trans (by positivity) (hlow' x)
  have hdarcy : ∀ᵐ t ∂(tm T), ∀ x : (s → ℝ) × (s → ℝ), Darcy h K χ (M.Γv t)
      (G.w ⊛ x.1) (G.w ⊛ m x) (G.w ⊛ x.2) (pp t x) (vv t x) := by
    filter_upwards [hΓ', hM2] with t ht ht2 x
    have e1 : ∫ y in Ω, Γ t y = 0 := by rw [integral_congr_ae ht]; exact ht2.2
    have e2 : vv t x = fun i => -(K • (h.G i (pp t x) - F x i)) := funext fun i => hvv t x i
    rw [e2]
    refine gal_darcy_congr (gal_darcy h hN e1 fun i => ?_) ht
    rw [← gal_sumcongr]
    exact hF x i
  have hlyap : ∀ᵐ t ∂(tm T), ∀ x, E' x (f t x) + c₁ * Dis t x ≤ A t * (1 + W x) := by
    filter_upwards [hΓ', hM2, hdarcy] with t ht ht2 hd x
    set φ := G.w ⊛ x.1 with hφ
    set μ := G.w ⊛ m x with hμ
    set σ := G.w ⊛ x.2 with hσ
    obtain ⟨gφ, hgφ⟩ := gal_reg h (fun k : s => G.w k) hreg x.1
    obtain ⟨gμ, hgμ⟩ := gal_reg h (fun k : s => G.w k) hreg (m x)
    obtain ⟨gσ, hgσ⟩ := gal_reg h (fun k : s => G.w k) hreg x.2
    have h1 := hdiss K χ b hP (M.Γv t) (β t) φ μ σ (pp t x) (vv t x) gφ gμ gσ hgφ hgμ hgσ ht2.1
      ht2.2 (hP.K_inv.imp (fun h0 => h0 t) id) (Lp.memLp _) (hd x)
      (gal_mean h G s hs fun y => hm x y)
    have h2 : E' x (f t x) = Fphi h M φ μ σ (vv t x) μ +
        Fsig h M χ b φ μ σ (vv t x) (β t) (M.D • σ + χ • (h.one - φ)) := by
      rw [hE'f]
      obtain ⟨R', r1, r2⟩ := gal_bdd2 h (fun k : s => G.w k) hwR x.1 x.2
      exact gal_test h G s hs hcχ hφ.symm hμ.symm hσ.symm r1 r2 (hm x) b (vv t x) (β t)
    rw [h2]
    refine h1.trans ?_
    have h3 : ∀ {S : Measure (E 2)} (z : Lp ℝ 2 S), ∫ y, z y ^ 2 ∂S = ‖z‖ ^ 2 := fun z => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp [sq]
    have h4 : (1 + ∫ y in Ω, M.Γv t y ^ 2 + ∫ y, β t y ^ 2 ∂(surfaceMeasure Ω)) =
        1 + (‖Γ t‖ ^ 2 + va * ‖β t‖ ^ 2) := by
      rw [integral_add ht2.1.integrable_sq (integrable_const _), h3 (β t), integral_const,
        ← h3 (Γ t), smul_eq_mul]
      congr 2
      refine integral_congr_ae ?_
      filter_upwards [ht] with y hy
      rw [hy]
    rw [h4]
    have h5 : 1 + ‖φ‖ ^ 2 + ‖h.J σ‖ ^ 2 ≤ (1 + 1 / c₂) * (1 + W x) := by
      have e1 : ‖φ‖ ^ 2 + ‖h.J σ‖ ^ 2 ≤ 1 / c₂ * W x := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₂, mul_comm]
        exact hlow' x
      have e2 : 0 ≤ 1 / c₂ := by positivity
      have e3 := hW0 x
      nlinarith
    calc _ ≤ C₁ * (1 + (‖Γ t‖ ^ 2 + va * ‖β t‖ ^ 2)) * ((1 + 1 / c₂) * (1 + W x)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = A t * (1 + W x) := by simp only [hAdef]; ring
  have hDis0 : ∀ t x, 0 ≤ Dis t x := fun t x => by
    have := hP.K_pos; have := hP.b_pos; positivity
  have hWc : ∀ B : ℝ, ∃ R : ℝ, ∀ x, W x ≤ B → ‖x‖ ≤ R := by
    intro B
    refine ⟨√(B / c₂), fun x hx => gal_coer h G s x ?_⟩
    rw [le_div_iff₀ hc₂, mul_comm]; exact (hlow' x).trans hx
  let x₀ : (s → ℝ) × (s → ℝ) := (fun k => ⟪G.e k, h.J φ₀⟫, fun k => ⟪G.e k, σ₁⟫)
  have hW₀ : W x₀ ≤ B₀ := by
    obtain ⟨e1, e3⟩ := gal_init h G s φ₀ σ₁
    have e4 := hupp χ hP.χ_pos hP.χ_le (G.w ⊛ x₀.1) (G.w ⊛ x₀.2)
    have e5 : C₃ * (1 + ‖G.w ⊛ x₀.1‖ ^ 6 + ‖h.J (G.w ⊛ x₀.2)‖ ^ 2) ≤
        C₃ * (1 + ‖φ₀‖ ^ 6 + ‖σ₁‖ ^ 2) := by gcongr
    exact add_le_add_left (e4.trans e5) C₂
  obtain ⟨x, hx1, -, hx3, hx4, hx5, hx6, hx7⟩ := ode_global hT f hf1 hf2 hf3 W E' hE'c
    (fun x => (hE'd x).add_const C₂) hW0 hWc A hAi hA0
    (hlyap.mono fun t ht x => by
      have e1 := ht x
      have e2 := mul_nonneg hc₁.le (hDis0 t x)
      linarith) x₀
  have hWB : ∀ t ∈ Icc 0 T, 1 + W (x t) ≤ B := fun t ht =>
    (hx7 t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
  have hxm : AEStronglyMeasurable x (tm T) :=
    (hx1.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hvm : ∀ i, MemLp (fun t => vv t (x t) i) 2 (tm T) := by
    intro i
    refine (ha i).add ?_
    have e1 : ContinuousOn (fun t => c (x t) i) (Icc 0 T) :=
      ((continuous_apply i).comp hcc).comp_continuousOn hx1
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn e1
    refine MemLp.of_bound ((e1.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t (Ioo_subset_Icc_self ht)
  have hIoc : volume.restrict (Ioo 0 T) = volume.restrict (Ioc 0 T) :=
    restrict_Ioo_eq_restrict_Ioc
  have hβc : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ φ μ σ (v : Fin 2 → L2 Ω) ζ,
      Fsig h M χ b φ μ σ v (β t) ζ = Fsig h M χ b φ μ σ v (M.σInfty t) ζ := by
    rw [← hIoc]
    filter_upwards [hβ'] with t ht φ μ σ v ζ
    unfold Fsig
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ht] with y hy
    rw [hy]
  let Λ₁ : s → ((s → ℝ) × (s → ℝ)) →L[ℝ] ℝ := fun k =>
    (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (s → ℝ) (s → ℝ))
  let Λ₂ : s → ((s → ℝ) × (s → ℝ)) →L[ℝ] ℝ := fun k =>
    (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (s → ℝ) (s → ℝ))
  have hΛ : ∀ (Λ : ((s → ℝ) × (s → ℝ)) →L[ℝ] ℝ), ∀ t ∈ Icc 0 T,
      Λ (x t) = Λ x₀ + ∫ r in Ioc 0 t, Λ (f r (x r)) := by
    intro Λ t ht
    rw [Λ.integral_comp_comm (hx3.mono_set (Ioc_subset_Ioc_right ht.2)), ← map_add, ← hx4 t ht]
  have hinner : ∀ (z : L2 Ω) (g : E 2 → ℝ) (i : G.ι), z =ᵐ[mΩ] g →
      ⟪G.e i, z⟫ = ∫ y in Ω, g y * G.e i y := by
    intro z g i hz
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hz] with y hy
    rw [hy]
    simp
  refine ⟨fun t => G.w ⊛ (x t).1, fun t => G.w ⊛ m (x t),
    fun t => G.w ⊛ (x t).2, fun t => pp t (x t), fun t => vv t (x t), ?_⟩
  have hsp : ∀ y : s → ℝ, G.w ⊛ y ∈ Submodule.span ℝ (G.w '' s) := fun y =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, k.2, rfl⟩)
  constructor
  case φ_cont =>
    exact (by fun_prop : Continuous fun y : (s → ℝ) × (s → ℝ) =>
      G.w ⊛ y.1).comp_continuousOn hx1
  case μ_cont =>
    exact (by fun_prop : Continuous fun y : (s → ℝ) × (s → ℝ) =>
      G.w ⊛ m y).comp_continuousOn hx1
  case σ_cont =>
    exact (by fun_prop : Continuous fun y : (s → ℝ) × (s → ℝ) =>
      G.w ⊛ y.2).comp_continuousOn hx1
  case p_meas =>
    have e1 : AEStronglyMeasurable (fun t => (1 / K) • Γ t) (tm T) :=
      (continuous_const_smul (1 / K)).comp_aestronglyMeasurable hΓ.aestronglyMeasurable
    exact N.continuous.comp_aestronglyMeasurable
      (e1.prodMk (hFc.comp_aestronglyMeasurable hxm))
  case v_meas => exact fun i => (hvm i).aestronglyMeasurable
  case φ_span => exact fun t _ => hsp _
  case μ_span => exact fun t _ => hsp _
  case σ_span => exact fun t _ => hsp _
  case Fφ_int => exact fun i hi => (Λ₁ ⟨i, hi⟩).integrable_comp hx3
  case Fσ_int =>
    intro i hi
    refine Integrable.congr ((Λ₂ ⟨i, hi⟩).integrable_comp hx3) ?_
    filter_upwards [hβc] with t ht
    exact ht _ _ _ _ _
  case eq_φ =>
    intro i hi t ht
    refine (gal_coef h G s (x t).1 ⟨i, hi⟩).trans ((hΛ (Λ₁ ⟨i, hi⟩) t ht).trans ?_)
    congr 1
    exact hinner _ _ i hφ₀
  case eq_σ =>
    intro i hi t ht
    refine (gal_coef h G s (x t).2 ⟨i, hi⟩).trans ((hΛ (Λ₂ ⟨i, hi⟩) t ht).trans ?_)
    congr 1
    · exact hinner _ _ i hM6.coeFn_toLp
    · refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) hβc]
        with r hr
      exact hr _ _ _ _ _
  case eq_μ =>
    intro i hi t ht
    rw [real_inner_comm]
    refine (gal_coef h G s (m (x t)) ⟨i, hi⟩).trans ?_
    have e1 := hm (x t) (Pi.single ⟨i, hi⟩ 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e1
    exact e1.symm
  case darcy => exact hdarcy.mono fun t ht => ht (x t)
  case bd =>
    intro t ht
    have e1 := hlow' (x t)
    have e2 := hWB t ht
    have e3 : ‖G.w ⊛ (x t).1‖ ^ 2 + ‖h.J (G.w ⊛ (x t).2)‖ ^ 2 ≤ B / c₂ := by
      rw [le_div_iff₀ hc₂, mul_comm]; linarith
    have e4 : 0 ≤ (I * B + B₀) / c₁ := by positivity
    linarith
  case v_memLp => exact hvm
  case int_bd =>
    have e0 : Integrable (fun t => E' (x t) (f t (x t))) (tm T) :=
      hx5.mono_set Ioo_subset_Ioc_self
    have e1 : ∫ t in Ioo 0 T, Dis t (x t) ≤
        ∫ t in Ioo 0 T, 1 / c₁ * (A t * B - E' (x t) (f t (x t))) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun t => hDis0 t (x t))
        (((hAi.mul_const B).sub e0).const_mul _) ?_
      filter_upwards [hlyap, ae_restrict_mem measurableSet_Ioo] with t ht ht'
      have e2 := ht (x t)
      have e3 := mul_le_mul_of_nonneg_left (hWB t (Ioo_subset_Icc_self ht')) (hA0 t)
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₁]
      linarith
    have e2 : ∫ t in Ioo 0 T, E' (x t) (f t (x t)) = W (x T) - W x₀ := by
      rw [hx6 T ⟨hT.le, le_rfl⟩, hIoc]; ring
    rw [integral_const_mul, integral_sub (hAi.mul_const B) e0, integral_mul_const, e2] at e1
    have e3 : 1 / c₁ * (I * B - (W (x T) - W x₀)) ≤ (I * B + B₀) / c₁ := by
      rw [one_div, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hc₁.le
      linarith [hW0 (x T)]
    have e4 : 0 ≤ B / c₂ := by positivity
    exact (e1.trans e3).trans (by linarith)

end

/-! ### The limit of the Galerkin solutions -/

section

private theorem lmt_ibp {T c₀ : ℝ} (hT : 0 < T) {f c θ : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T))
    (hc : ∀ t ∈ Icc 0 T, c t = c₀ + ∫ r in Ioc 0 t, f r)
    (hθ : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (hsT : tsupport θ ⊆ Iio T) :
    -(∫ t in Ioo 0 T, deriv θ t * c t) - θ 0 * c₀ = ∫ t in Ioo 0 T, θ t * f t := by
  have hdc : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  have hdi : IntegrableOn (deriv θ) (Ioc 0 T) :=
    (hdc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hθT : θ T = 0 := by
    by_contra hne
    exact lt_irrefl T (hsT (subset_tsupport _ hne))
  have hθe : ∀ t ∈ Icc 0 T, θ 0 + ∫ s in Ioc 0 t, deriv θ s = θ t := by
    intro t ht
    rw [← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_deriv_eq_sub' θ rfl
        (fun x _ => (hθ.differentiable (by simp)) x) hdc.continuousOn]
    ring
  have hp := NeumannToolkit.sc_prod
    (a := θ 0) (b := c₀) hT.le hdi hf
  rw [hθe T ⟨hT.le, le_rfl⟩, hθT, zero_mul, zero_sub] at hp
  have h1 : ∫ t in Ioc 0 T, (deriv θ t * (c₀ + ∫ s in Ioc 0 t, f s) +
      (θ 0 + ∫ s in Ioc 0 t, deriv θ s) * f t) =
      ∫ t in Ioc 0 T, (deriv θ t * c t + θ t * f t) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    simp only [hθe t ht', ← hc t ht']
  have hθc : Continuous θ := hθ.continuous
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hθc
  have i2 : IntegrableOn (fun t => θ t * f t) (Ioc 0 T) :=
    hf.bdd_mul (c := B) hθc.aestronglyMeasurable (ae_of_all _ hB)
  have hcc : ContinuousOn c (Icc 0 T) := by
    have h3 : ContinuousOn (fun t => c₀ + ∫ r in Ioc 0 t, f r) (Icc 0 T) :=
      continuousOn_const.add
        (intervalIntegral.continuousOn_primitive
          ((integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 hf))
    exact h3.congr hc
  have i1 : IntegrableOn (fun t => deriv θ t * c t) (Ioc 0 T) :=
    ((hdc.continuousOn.mul hcc).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [h1, integral_add i1 i2] at hp
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
  linarith

section Nem

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

private theorem lmt_nem [IsFiniteMeasure m] (Q : X → ℝ → ℝ → ℝ)
    (hQc : ∀ x, Continuous (Function.uncurry (Q x)))
    (hQm : ∀ f g : X → ℝ, AEStronglyMeasurable f m → AEStronglyMeasurable g m →
      AEStronglyMeasurable (fun x => Q x (f x) (g x)) m)
    {k : X → ℝ} (hk : MemLp k 2 m) {R : ℝ} (hR : 0 ≤ R)
    (hQ : ∀ x a b, |Q x a b| ≤ |k x| + R * (|a| + |b|)) :
    ∃ N : Lp ℝ 2 m × Lp ℝ 2 m → Lp ℝ 2 m, Continuous N ∧
      (∀ f g : Lp ℝ 2 m, N (f, g) =ᵐ[m] fun x => Q x (f x) (g x)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : Lp ℝ 2 m, ‖N (f, g)‖ ≤ C * (1 + ‖f‖ + ‖g‖) := by
  let Y : Lp ℝ 2 m × Lp ℝ 2 m → Lp ℝ 2 m := fun p => |hk.toLp k| + R • (|p.1| + |p.2|)
  have hY : Continuous Y := by
    have ha : Continuous fun f : Lp ℝ 2 m => |f| := continuous_id.sup continuous_neg
    exact continuous_const.add
      (((ha.comp continuous_fst).add (ha.comp continuous_snd)).const_smul R)
  have hle : ∀ p : Lp ℝ 2 m × Lp ℝ 2 m, ∀ᵐ x ∂m, ‖Q x (p.1 x) (p.2 x)‖ ≤ ‖Y p x‖ := fun p => by
    filter_upwards [Lp.coeFn_add |hk.toLp k| (R • (|p.1| + |p.2|)),
      Lp.coeFn_smul R (|p.1| + |p.2|), Lp.coeFn_add |p.1| |p.2|, Lp.coeFn_abs (hk.toLp k),
      Lp.coeFn_abs p.1, Lp.coeFn_abs p.2, hk.coeFn_toLp] with x a2 a3 a4 a5 a6 a7 a8
    rw [a2, Pi.add_apply, a3, Pi.smul_apply, a4, Pi.add_apply, a5, a6, a7, a8]
    exact (hQ x _ _).trans (le_abs_self _)
  have hmem : ∀ p : Lp ℝ 2 m × Lp ℝ 2 m, MemLp (fun x => Q x (p.1 x) (p.2 x)) 2 m := fun p =>
    (Lp.memLp (Y p)).mono (hQm _ _ (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)) (hle p)
  refine ⟨fun p => (hmem p).toLp _, ?_, fun f g => (hmem (f, g)).coeFn_toLp,
    ‖hk.toLp k‖ + R, by positivity, fun f g => ?_⟩
  · rw [continuous_iff_seqContinuous]
    intro u p hu
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    have hv := hu.comp hns
    have e1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((continuous_fst.tendsto p).comp hv)
    have e2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((continuous_snd.tendsto p).comp hv)
    obtain ⟨a, ha, ha'⟩ := (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by simp)
      (by simp) e1).exists_seq_tendsto_ae
    obtain ⟨c, hc, hc'⟩ := (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by simp)
      (by simp) (e2.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨fun n => a (c n), ?_⟩
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have u3 := unifIntegrable_of_tendsto_Lp (p := 2) (by simp) (by simp) (fun n => Lp.memLp _)
      (Lp.memLp (Y p)) ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((hY.tendsto p).comp
        (hv.comp (ha.tendsto_atTop.comp hc.tendsto_atTop))))
    have key : Tendsto (fun n => eLpNorm ((fun x => Q x ((u (ns (a (c n)))).1 x)
        ((u (ns (a (c n)))).2 x)) - fun x => Q x (p.1 x) (p.2 x)) 2 m) atTop (𝓝 0) := by
      refine tendsto_Lp_finite_of_tendsto_ae (by simp) (by simp)
        (fun n => (hmem _).aestronglyMeasurable) (hmem p) ?_ ?_
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u3
          (fun _ => zero_le) fun ε => ?_
        exact iSup_mono fun n => iSup_mono fun s => iSup_mono fun _ => eLpNorm_mono_ae
          (hmem _).aestronglyMeasurable.restrict (ae_restrict_of_ae (hle _))
      · filter_upwards [hc', ha'] with x h2 h1
        exact ((hQc x).tendsto (p.1 x, p.2 x)).comp ((h1.comp hc.tendsto_atTop).prodMk_nhds h2)
    refine key.congr fun n => eLpNorm_congr_ae ?_
    exact ((hmem _).coeFn_toLp.sub (hmem _).coeFn_toLp).symm
  · have h2 : ‖(hmem (f, g)).toLp _‖ ≤ ‖Y (f, g)‖ := Lp.norm_le_norm_of_ae_le (by
      filter_upwards [(hmem (f, g)).coeFn_toLp, hle (f, g)] with x a b
      rwa [a])
    have h3 := norm_add_le |hk.toLp k| (R • (|f| + |g|))
    have h4 := mul_le_mul_of_nonneg_left (norm_add_le |f| |g|) hR
    rw [norm_smul, Real.norm_of_nonneg hR, norm_abs_eq_norm] at h3
    rw [norm_abs_eq_norm, norm_abs_eq_norm] at h4
    have := mul_nonneg (norm_nonneg (hk.toLp k)) (add_nonneg (norm_nonneg f) (norm_nonneg g))
    linarith

end Nem

section Weak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {τ : Measure ℝ}

private theorem lmt_int_inner {A B : ℝ → H} (hA : MemLp A 2 τ) (hB : MemLp B 2 τ) :
    Integrable (fun t => ⟪A t, B t⟫) τ := by
  have h1 : MemLp (fun t => ‖A t‖ * ‖B t‖) 1 τ := hA.norm.fun_mul hB.norm
  exact (memLp_one_iff_integrable.1 h1).mono (hA.aestronglyMeasurable.inner hB.aestronglyMeasurable)
    (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖A t‖ * ‖B t‖)]
      exact abs_real_inner_le_norm _ _)

private theorem lmt_cs {A B : ℝ → H} (hA : MemLp A 2 τ) (hB : MemLp B 2 τ) :
    |∫ t, ⟪A t, B t⟫ ∂τ| ≤ √(∫ t, ‖A t‖ ^ 2 ∂τ) * √(∫ t, ‖B t‖ ^ 2 ∂τ) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le (le_trans ?_ (sob_cs hA.norm hB.norm))
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  exact abs_integral_le_integral_abs.trans (integral_mono (lmt_int_inner hA hB).abs
    (hA.norm.integrable_mul hB.norm) fun t => abs_real_inner_le_norm _ _)

omit [InnerProductSpace ℝ H] in
private theorem lmt_sq {A B : ℝ → H} (hA : MemLp A 2 τ) (hB : MemLp B 2 τ) :
    ∫ t, ‖A t + B t‖ ^ 2 ∂τ ≤ 2 * ∫ t, ‖A t‖ ^ 2 ∂τ + 2 * ∫ t, ‖B t‖ ^ 2 ∂τ := by
  have i1 := hA.norm.integrable_sq.const_mul 2
  have i2 := hB.norm.integrable_sq.const_mul 2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  refine integral_mono (hA.add hB).norm.integrable_sq (i1.add i2) fun t => ?_
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A t) (B t)) 2
  simp only
  nlinarith [sq_nonneg (‖A t‖ - ‖B t‖)]

/-- Strong convergence in `L²(τ; H)`. -/
private def lmt_SL (τ : Measure ℝ) (A : ℕ → ℝ → H) (A' : ℝ → H) : Prop :=
  (∀ n, MemLp (A n) 2 τ) ∧ MemLp A' 2 τ ∧
    Tendsto (fun n => ∫ t, ‖A n t - A' t‖ ^ 2 ∂τ) atTop (𝓝 0)

/-- Weak convergence in `L²(τ; H)` with a bound. -/
private def lmt_WL (τ : Measure ℝ) (B : ℕ → ℝ → H) (B' : ℝ → H) : Prop :=
  (∀ n, MemLp (B n) 2 τ) ∧ MemLp B' 2 τ ∧ (∃ C, ∀ n, ∫ t, ‖B n t‖ ^ 2 ∂τ ≤ C) ∧
    ∀ Φ : ℝ → H, MemLp Φ 2 τ →
      Tendsto (fun n => ∫ t, ⟪B n t, Φ t⟫ ∂τ) atTop (𝓝 (∫ t, ⟪B' t, Φ t⟫ ∂τ))

/-- Convergence of integrals against bounded weights. -/
private def lmt_T (τ : Measure ℝ) (D : ℕ → ℝ → ℝ) (D' : ℝ → ℝ) : Prop :=
  (∀ n, Integrable (D n) τ) ∧ Integrable D' τ ∧ ∀ (ρ : ℝ → ℝ) (P : ℝ),
    AEStronglyMeasurable ρ τ → (∀ t, |ρ t| ≤ P) →
      Tendsto (fun n => ∫ t, ρ t * D n t ∂τ) atTop (𝓝 (∫ t, ρ t * D' t ∂τ))

private theorem lmt_T.congr {D F : ℕ → ℝ → ℝ} {D' F' : ℝ → ℝ} (h : lmt_T τ D D')
    (h1 : ∀ n, D n =ᵐ[τ] F n) (h2 : D' =ᵐ[τ] F') : lmt_T τ F F' := by
  refine ⟨fun n => (h.1 n).congr (h1 n), h.2.1.congr h2, fun ρ P a b => ?_⟩
  have e : ∀ {f g : ℝ → ℝ}, f =ᵐ[τ] g → ∫ t, ρ t * f t ∂τ = ∫ t, ρ t * g t ∂τ := fun hfg =>
    integral_congr_ae (hfg.mono fun t ht => by simp only [ht])
  rw [← e h2]
  exact (h.2.2 ρ P a b).congr fun n => e (h1 n)

private theorem lmt_T.const {D : ℝ → ℝ} (h : Integrable D τ) : lmt_T τ (fun _ => D) D :=
  ⟨fun _ => h, h, fun _ _ _ _ => tendsto_const_nhds⟩

private theorem lmt_T.lin {D F : ℕ → ℝ → ℝ} {D' F' : ℝ → ℝ} (h : lmt_T τ D D') (k : lmt_T τ F F')
    (a b : ℝ) : lmt_T τ (fun n t => a * D n t + b * F n t) fun t => a * D' t + b * F' t := by
  refine ⟨fun n => ((h.1 n).const_mul a).add ((k.1 n).const_mul b),
    (h.2.1.const_mul a).add (k.2.1.const_mul b), fun ρ P c d => ?_⟩
  have e : ∀ {f g : ℝ → ℝ}, Integrable f τ → Integrable g τ →
      a * (∫ t, ρ t * f t ∂τ) + b * ∫ t, ρ t * g t ∂τ = ∫ t, ρ t * (a * f t + b * g t) ∂τ :=
    fun hf hg => by
    have i : ∀ {f : ℝ → ℝ} (a : ℝ), Integrable f τ → Integrable (fun t => a * (ρ t * f t)) τ :=
      fun a hf => (hf.bdd_mul (c := P) c (ae_of_all _ d)).const_mul a
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i a hf) (i b hg)]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [← e h.2.1 k.2.1]
  exact (((h.2.2 ρ P c d).const_mul a).add ((k.2.2 ρ P c d).const_mul b)).congr
    fun n => e (h.1 n) (k.1 n)

private theorem lmt_T.zero [IsFiniteMeasure τ] {D : ℕ → ℝ → ℝ} {D' : ℝ → ℝ} (h : lmt_T τ D D')
    (h0 : ∀ᶠ n in atTop, D n =ᵐ[τ] 0) : D' =ᵐ[τ] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ => h.2.1.integrableOn)
    fun s hs _ => ?_
  have h1 := h.2.2 (s.indicator 1) 1
    ((stronglyMeasurable_const.indicator hs).aestronglyMeasurable) fun t => by
      by_cases ht : t ∈ s <;> simp [ht]
  have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h0.mono fun n hn =>
    (integral_eq_zero_of_ae (hn.mono fun t ht => by simp [ht])).symm))
  rw [← integral_indicator hs, ← h2]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ s <;> simp [ht]

/-- The product of a weakly and a strongly convergent sequence. -/
private theorem lmt_pair {A B : ℕ → ℝ → H} {A' B' : ℝ → H} (hA : lmt_SL τ A A')
    (hB : lmt_WL τ B B') : lmt_T τ (fun n t => ⟪B n t, A n t⟫) fun t => ⟪B' t, A' t⟫ := by
  obtain ⟨hA, hA', hAc⟩ := hA
  obtain ⟨hB, hB', ⟨C, hBC⟩, hw⟩ := hB
  refine ⟨fun n => lmt_int_inner (hB n) (hA n), lmt_int_inner hB' hA', fun ρ R hρ hρR => ?_⟩
  have hm : ∀ {F : ℝ → H}, MemLp F 2 τ → MemLp (fun t => ρ t • F t) 2 τ := fun hF =>
    hF.of_le_mul (c := R) (hρ.smul hF.aestronglyMeasurable) (ae_of_all _ fun t => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hρR t) (norm_nonneg _))
  have h2 : Tendsto (fun n => ∫ t, ⟪B n t, ρ t • (A n t - A' t)⟫ ∂τ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have h3 : Tendsto (fun n => √C * √(R ^ 2 * ∫ t, ‖A n t - A' t‖ ^ 2 ∂τ)) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto _).comp (hAc.const_mul (R ^ 2))).const_mul (√C)
    refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) h3
    have hd := (hA n).sub hA'
    refine (lmt_cs (hB n) (hm hd)).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt (hBC n)) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    rw [← integral_const_mul]
    refine integral_mono (hm hd).norm.integrable_sq (hd.norm.integrable_sq.const_mul _) fun t => ?_
    simp only [Pi.sub_apply, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hρR t) 2) (sq_nonneg _)
  have h4 := (hw _ (hm hA')).add h2
  rw [add_zero] at h4
  refine (h4.congr fun n => ?_).trans (le_of_eq ?_)
  · have hs : MemLp (fun t => ρ t • (A n t - A' t)) 2 τ := hm ((hA n).sub hA')
    rw [← integral_add (lmt_int_inner (hB n) (hm hA')) (lmt_int_inner (hB n) hs)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [inner_smul_right, inner_sub_right]
    ring
  · simp only [inner_smul_right]

omit [InnerProductSpace ℝ H] in
private theorem lmt_dct [IsFiniteMeasure τ] {A : ℕ → ℝ → H} {A' : ℝ → H} {C : ℝ}
    (hA : ∀ n, AEStronglyMeasurable (A n) τ) (hC : ∀ n, ∀ᵐ t ∂τ, ‖A n t‖ ≤ C)
    (hl : ∀ᵐ t ∂τ, Tendsto (fun n => A n t) atTop (𝓝 (A' t))) : lmt_SL τ A A' := by
  have hm' : AEStronglyMeasurable A' τ := aestronglyMeasurable_of_tendsto_ae _ hA hl
  have hC' : ∀ᵐ t ∂τ, ‖A' t‖ ≤ C := by
    filter_upwards [hl, ae_all_iff.2 hC] with t h1 h2
    exact le_of_tendsto' h1.norm h2
  refine ⟨fun n => MemLp.of_bound (hA n) C (hC n), MemLp.of_bound hm' C hC', ?_⟩
  have h0 : ∫ _, (0 : ℝ) ∂τ = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence (fun _ => (C + C) ^ 2)
    (fun n => ((hA n).sub hm').norm.pow 2) (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [hC n, hC'] with t h1 h2
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h1 h2)) 2
  · filter_upwards [hl] with t h1
    simpa using ((h1.sub_const (A' t)).norm).pow 2

omit [InnerProductSpace ℝ H] in
private theorem lmt_img [IsFiniteMeasure τ] {K : Type*} [NormedAddCommGroup K]
    {A : ℕ → ℝ → H} {A' : ℝ → H} (N : H → K) (hN : Continuous N) {S C : ℝ}
    (hC : ∀ u, ‖u‖ ≤ S → ‖N u‖ ≤ C) (hA : ∀ n, AEStronglyMeasurable (A n) τ)
    (hS : ∀ n, ∀ᵐ t ∂τ, ‖A n t‖ ≤ S)
    (hl : ∀ᵐ t ∂τ, Tendsto (fun n => A n t) atTop (𝓝 (A' t))) :
    lmt_SL τ (fun n t => N (A n t)) fun t => N (A' t) :=
  lmt_dct (fun n => hN.comp_aestronglyMeasurable (hA n)) (fun n => (hS n).mono fun _ => hC _)
    (hl.mono fun _ ht => (hN.tendsto _).comp ht)

private theorem lmt_SL.wl {A : ℕ → ℝ → H} {A' : ℝ → H} (hA : lmt_SL τ A A') : lmt_WL τ A A' := by
  refine ⟨hA.1, hA.2.1, ?_, fun Φ hΦ => ?_⟩
  · obtain ⟨C, hC⟩ := hA.2.2.bddAbove_range
    refine ⟨2 * C + 2 * ∫ t, ‖A' t‖ ^ 2 ∂τ, fun n => ?_⟩
    have h1 := lmt_sq ((hA.1 n).sub hA.2.1) hA.2.1
    simp only [Pi.sub_apply, sub_add_cancel] at h1
    linarith [hC (mem_range_self n)]
  · have h1 := (lmt_pair hA (B := fun _ => Φ) (B' := Φ) ⟨fun _ => hΦ, hΦ, ⟨_, fun _ => le_rfl⟩,
      fun Ψ _ => tendsto_const_nhds⟩).2.2 (fun _ => 1) 1 aestronglyMeasurable_const (by simp)
    simpa only [one_mul, real_inner_comm] using h1

omit [InnerProductSpace ℝ H] in
private theorem lmt_SL.const [IsFiniteMeasure τ] (a : H) : lmt_SL τ (fun _ _ => a) fun _ => a :=
  ⟨fun _ => memLp_const a, memLp_const a, by simp⟩

private theorem lmt_WL.map {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace H] [CompleteSpace K] {B : ℕ → ℝ → H} {B' : ℝ → H} (hB : lmt_WL τ B B')
    (S : H →L[ℝ] K) : lmt_WL τ (fun n t => S (B n t)) fun t => S (B' t) := by
  obtain ⟨C, hC⟩ := hB.2.2.1
  refine ⟨fun n => S.comp_memLp' (hB.1 n), S.comp_memLp' hB.2.1, ⟨‖S‖ ^ 2 * C, fun n => ?_⟩,
    fun Φ hΦ => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC n) (sq_nonneg _))
    rw [← integral_const_mul]
    refine integral_mono (S.comp_memLp' (hB.1 n)).norm.integrable_sq
      ((hB.1 n).norm.integrable_sq.const_mul _) fun t => ?_
    simp only
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) 2
  · simpa only [ContinuousLinearMap.adjoint_inner_right] using hB.2.2.2
      (fun t => ContinuousLinearMap.adjoint S (Φ t))
      ((ContinuousLinearMap.adjoint S).comp_memLp' hΦ)

private theorem lmt_WL.add {B D : ℕ → ℝ → H} {B' D' : ℝ → H} (hB : lmt_WL τ B B')
    (hD : lmt_WL τ D D') : lmt_WL τ (fun n t => B n t + D n t) fun t => B' t + D' t := by
  obtain ⟨C, hC⟩ := hB.2.2.1
  obtain ⟨C', hC'⟩ := hD.2.2.1
  refine ⟨fun n => (hB.1 n).add (hD.1 n), hB.2.1.add hD.2.1, ⟨2 * C + 2 * C', fun n => ?_⟩,
    fun Φ hΦ => ?_⟩
  · linarith [lmt_sq (hB.1 n) (hD.1 n), hC n, hC' n]
  · have h2 : ∀ {B D : ℝ → H}, MemLp B 2 τ → MemLp D 2 τ →
        ∫ t, ⟪B t, Φ t⟫ ∂τ + ∫ t, ⟪D t, Φ t⟫ ∂τ = ∫ t, ⟪B t + D t, Φ t⟫ ∂τ := fun hB hD => by
      rw [← integral_add (lmt_int_inner hB hΦ) (lmt_int_inner hD hΦ)]
      simp only [inner_add_left]
    rw [← h2 hB.2.1 hD.2.1]
    exact ((hB.2.2.2 Φ hΦ).add (hD.2.2.2 Φ hΦ)).congr fun n => h2 (hB.1 n) (hD.1 n)

end Weak

end

section

private theorem lmt_int {m : Measure (E 2)} (a b : Lp ℝ 2 m) : Integrable (fun x => a x * b x) m :=
  (Lp.memLp a).integrable_mul (Lp.memLp b)

/-- `B` is the product of functions of `H¹(Ω)`. -/
private def lmt_M (h : H1 Ω V) (B : V →L[ℝ] V →L[ℝ] L2 Ω) : Prop :=
  ∀ u g, B u g =ᵐ[volume.restrict Ω] fun x => h.J u x * h.J g x

private theorem lmt_mulB (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) :
    ∃ B : V →L[ℝ] V →L[ℝ] L2 Ω, lmt_M h B := by
  obtain ⟨C, hC0, hC⟩ := mul_l2 hΩ h (ε := 1) one_pos le_rfl
  have hT : ∀ u g : V, ∃ t : L2 Ω, t =ᵐ[volume.restrict Ω] (fun x => h.J u x * h.J g x) ∧
      ‖t‖ ≤ C * ‖u‖ * ‖g‖ := fun u g => by
    refine ⟨(hC u g).1.toLp _, (hC u g).1.coeFn_toLp, ?_⟩
    have h1 : ‖(hC u g).1.toLp _‖ ^ 2 ≤ (C * ‖u‖ * ‖g‖) ^ 2 := by
      rw [lp_norm_sq (hC u g).1.coeFn_toLp]
      simpa using (hC u g).2
    exact le_of_sq_le_sq h1 (by positivity)
  choose S hS hSC using hT
  have key : ∀ (u g : V) (t : L2 Ω),
      t =ᵐ[volume.restrict Ω] (fun x => h.J u x * h.J g x) → S u g = t :=
    fun u g t ht => Lp.ext ((hS u g).trans ht.symm)
  let f : V →ₗ[ℝ] V →ₗ[ℝ] L2 Ω := LinearMap.mk₂ ℝ S
    (fun u u' g => key _ _ _ (by
      filter_upwards [hS u g, hS u' g, Lp.coeFn_add (S u g) (S u' g),
        Lp.coeFn_add (h.J u) (h.J u')] with x a2 a3 a4 a5
      rw [a4, Pi.add_apply, a2, a3, map_add, a5, Pi.add_apply, add_mul]))
    (fun c u g => key _ _ _ (by
      filter_upwards [hS u g, Lp.coeFn_smul c (S u g), Lp.coeFn_smul c (h.J u)] with x a2 a3 a4
      rw [a3, Pi.smul_apply, a2, map_smul, a4, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_assoc]))
    (fun u g g' => key _ _ _ (by
      filter_upwards [hS u g, hS u g', Lp.coeFn_add (S u g) (S u g'),
        Lp.coeFn_add (h.J g) (h.J g')] with x a2 a3 a4 a5
      rw [a4, Pi.add_apply, a2, a3, map_add, a5, Pi.add_apply, mul_add]))
    (fun c u g => key _ _ _ (by
      filter_upwards [hS u g, Lp.coeFn_smul c (S u g), Lp.coeFn_smul c (h.J g)] with x a2 a3 a4
      rw [a3, Pi.smul_apply, a2, map_smul, a4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring))
  exact ⟨f.mkContinuous₂ C hSC, hS⟩

private theorem lmt_B_sq {h : H1 Ω V} {B : V →L[ℝ] V →L[ℝ] L2 Ω}
    (hB : lmt_M h B) (u : V) :
    √(∫ x in Ω, h.J u x ^ 4) = ‖B u u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (B u u)), lp_norm_sq (hB u u)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  ring

private theorem lmt_B_le {h : H1 Ω V} {B : V →L[ℝ] V →L[ℝ] L2 Ω}
    (hB : lmt_M h B) (u g : V) :
    ‖B u g‖ ^ 2 ≤ ‖B u u‖ * ‖B g g‖ := by
  refine le_trans (le_of_eq ?_) (real_inner_le_norm (B u u) (B g g))
  rw [lp_norm_sq (hB u g), inner_toFun (hB u u) (hB g g)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  ring

private theorem lmt_lin {α : Type*} [MeasurableSpace α] {m : Measure α} {f g : Fin 2 → α → ℝ}
    {a b : α → ℝ} (hf : ∀ i, Integrable (f i) m) (hg : ∀ i, Integrable (g i) m)
    (ha : Integrable a m) (hb : Integrable b m) :
    Integrable (fun x => -(∑ i, f i x) + a x - b x + ∑ i, g i x) m ∧
    ∫ x, (-(∑ i, f i x) + a x - b x + ∑ i, g i x) ∂m =
      -(∑ i, ∫ x, f i x ∂m) + (∫ x, a x ∂m) - (∫ x, b x ∂m) + ∑ i, ∫ x, g i x ∂m := by
  have h1 : Integrable (fun x => ∑ i, f i x) m := integrable_finsetSum _ fun i _ => hf i
  have h2 : Integrable (fun x => ∑ i, g i x) m := integrable_finsetSum _ fun i _ => hg i
  have h3 : Integrable (fun x => -(∑ i, f i x)) m := h1.neg
  have h4 : Integrable (fun x => -(∑ i, f i x) + a x) m := h3.add ha
  have h5 : Integrable (fun x => -(∑ i, f i x) + a x - b x) m := h4.sub hb
  refine ⟨h5.add h2, ?_⟩
  rw [integral_add h5 h2, integral_sub h4 hb, integral_add h3 ha, integral_neg,
    integral_finsetSum _ fun i _ => hf i, integral_finsetSum _ fun i _ => hg i]

/-- The right-hand side of a transport-reaction-diffusion equation, tested with `w`. -/
private noncomputable def lmt_F (h : H1 Ω V) (κ : ℝ → ℝ) (Λ Θ : ℝ → ℝ → ℝ) (φ σ μ X Y : V)
    (v : Fin 2 → L2 Ω) (w : V) : ℝ :=
  ∫ x in Ω, (-(κ (h.J φ x) * ∑ i, h.G i X x * h.G i w x) +
    (Λ (h.J φ x) (h.J σ x) - Θ (h.J φ x) (h.J σ x) * h.J μ x) * h.J w x +
    h.J Y x * ∑ i, v i x * h.G i w x)

/-- A continuous map of linear growth. -/
private def lmt_N (N : L2 Ω × L2 Ω → L2 Ω) : Prop :=
  Continuous N ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ f g, ‖N (f, g)‖ ≤ C * (1 + ‖f‖ + ‖g‖)

private theorem lmt_F_eq [IsFiniteMeasure (volume.restrict Ω)] {h : H1 Ω V}
    {B : V →L[ℝ] V →L[ℝ] L2 Ω} (hB : lmt_M h B)
    {κ : ℝ → ℝ} {Λ Θ : ℝ → ℝ → ℝ} {k R : ℝ} (hκ : Continuous κ)
    (hκk : ∀ t, |κ t| ≤ k) (hΛ : Continuous (Function.uncurry Λ))
    (hΘ : Continuous (Function.uncurry Θ)) (hΛR : ∀ a b, |Λ a b| ≤ R * (1 + |a| + |b|))
    (hΘR : ∀ a b, |Θ a b| ≤ R) (w : V) {γ : Fin 2 → V} (hγ : Reg2 h w γ) :
    ∃ (Nk : Fin 2 → L2 Ω × L2 Ω → L2 Ω) (Nl Nt : L2 Ω × L2 Ω → L2 Ω),
      (∀ i, lmt_N (Nk i)) ∧ lmt_N Nl ∧ lmt_N Nt ∧
      ∀ (φ σ μ X Y : V) (v : Fin 2 → L2 Ω), lmt_F h κ Λ Θ φ σ μ X Y v w =
        -(∑ i, ⟪h.G i X, Nk i (h.J φ, h.J σ)⟫) + ⟪Nl (h.J φ, h.J σ), h.J w⟫ -
          ⟪h.J μ, Nt (h.J φ, h.J σ)⟫ + ∑ i, ⟪v i, B Y (γ i)⟫ := by
  have hk0 : 0 ≤ k := (abs_nonneg _).trans (hκk 0)
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hΘR 0 0)
  have m1 : ∀ i, MemLp (fun x => k * h.G i w x) 2 (volume.restrict Ω) :=
    fun i => (Lp.memLp _).const_mul k
  have m3 : MemLp (fun x => R * h.J w x) 2 (volume.restrict Ω) := (Lp.memLp _).const_mul R
  have a1 := fun i => lmt_nem (fun x a _ => κ a * h.G i w x)
    (fun x => (hκ.comp continuous_fst).mul continuous_const)
    (fun f g hf _ => (hκ.comp_aestronglyMeasurable hf).mul (Lp.aestronglyMeasurable _)) (m1 i)
    le_rfl fun x a b => by
      rw [abs_mul, abs_mul, abs_of_nonneg hk0, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_right (hκk a) (abs_nonneg _)
  obtain ⟨Nl, hl1, hl2, hl3⟩ := lmt_nem (m := volume.restrict Ω) (fun _ a b => Λ a b) (fun x => hΛ)
    (fun f g hf hg => hΛ.comp_aestronglyMeasurable (hf.prodMk hg)) (memLp_const R) hR0
    fun x a b => by
      rw [abs_of_nonneg hR0]
      linarith [hΛR a b]
  obtain ⟨Nt, ht1, ht2, ht3⟩ := lmt_nem (m := volume.restrict Ω) (fun x a b => Θ a b * h.J w x)
    (fun x => hΘ.mul continuous_const)
    (fun f g hf hg => (hΘ.comp_aestronglyMeasurable (hf.prodMk hg)).mul
      (Lp.aestronglyMeasurable _)) m3 le_rfl
    fun x a b => by
      rw [abs_mul, abs_mul, abs_of_nonneg hR0, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_right (hΘR a b) (abs_nonneg _)
  choose Nk hk1 hk2 hk3 using a1
  refine ⟨Nk, Nl, Nt, fun i => ⟨hk1 i, hk3 i⟩, ⟨hl1, hl3⟩, ⟨ht1, ht3⟩, fun φ σ μ X Y v => ?_⟩
  have e1 : ∀ i, ⟪h.G i X, Nk i (h.J φ, h.J σ)⟫ =
      ∫ x in Ω, h.G i X x * (κ (h.J φ x) * h.G i w x) := fun i =>
    inner_toFun (ae_eq_refl _) (hk2 i _ _)
  have e2 : ⟪Nl (h.J φ, h.J σ), h.J w⟫ = ∫ x in Ω, Λ (h.J φ x) (h.J σ x) * h.J w x :=
    inner_toFun (hl2 _ _) (ae_eq_refl _)
  have e3 : ⟪h.J μ, Nt (h.J φ, h.J σ)⟫ =
      ∫ x in Ω, h.J μ x * (Θ (h.J φ x) (h.J σ x) * h.J w x) :=
    inner_toFun (ae_eq_refl _) (ht2 _ _)
  have e4 : ∀ i, ⟪v i, B Y (γ i)⟫ = ∫ x in Ω, v i x * (h.J Y x * h.G i w x) := fun i => by
    refine inner_toFun (ae_eq_refl _) ?_
    filter_upwards [hB Y (γ i)] with x hx
    rw [hx, hγ i]
  have i1 : ∀ i, Integrable (fun x => h.G i X x * (κ (h.J φ x) * h.G i w x))
      (volume.restrict Ω) := fun i => (lmt_int (h.G i X) (Nk i (h.J φ, h.J σ))).congr (by
    filter_upwards [hk2 i (h.J φ) (h.J σ)] with x hx
    rw [hx])
  have i2 : Integrable (fun x => Λ (h.J φ x) (h.J σ x) * h.J w x) (volume.restrict Ω) :=
    (lmt_int (Nl (h.J φ, h.J σ)) (h.J w)).congr (by
      filter_upwards [hl2 (h.J φ) (h.J σ)] with x hx
      rw [hx])
  have i3 : Integrable (fun x => h.J μ x * (Θ (h.J φ x) (h.J σ x) * h.J w x))
      (volume.restrict Ω) := (lmt_int (h.J μ) (Nt (h.J φ, h.J σ))).congr (by
      filter_upwards [ht2 (h.J φ) (h.J σ)] with x hx
      rw [hx])
  have i4 : ∀ i, Integrable (fun x => v i x * (h.J Y x * h.G i w x)) (volume.restrict Ω) :=
    fun i => (lmt_int (v i) (B Y (γ i))).congr (by
      filter_upwards [hB Y (γ i)] with x hx
      rw [hx, hγ i])
  simp only [e1, e2, e3, e4]
  rw [← (lmt_lin i1 i4 i2 i3).2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Fin.sum_univ_two]
  ring

private theorem lmt_F_lim [CompleteSpace V] {τ : Measure ℝ} [IsFiniteMeasure τ]
    [IsFiniteMeasure (volume.restrict Ω)] {h : H1 Ω V} {B : V →L[ℝ] V →L[ℝ] L2 Ω}
    (hB : lmt_M h B)
    {κ : ℝ → ℝ} {Λ Θ : ℝ → ℝ → ℝ} {k R : ℝ} (hκ : Continuous κ)
    (hκk : ∀ t, |κ t| ≤ k) (hΛ : Continuous (Function.uncurry Λ))
    (hΘ : Continuous (Function.uncurry Θ)) (hΛR : ∀ a b, |Λ a b| ≤ R * (1 + |a| + |b|))
    (hΘR : ∀ a b, |Θ a b| ≤ R) (w : V) {γ : Fin 2 → V} (hγ : Reg2 h w γ)
    {φ σ μ X Y : ℕ → ℝ → V} {v : ℕ → ℝ → Fin 2 → L2 Ω} {φ' σ' μ' X' Y' : ℝ → V}
    {v' : ℝ → Fin 2 → L2 Ω} {S : ℝ}
    (mφ : ∀ n, AEStronglyMeasurable (φ n) τ) (mσ : ∀ n, AEStronglyMeasurable (σ n) τ)
    (bφ : ∀ n, ∀ᵐ t ∂τ, ‖h.J (φ n t)‖ ≤ S) (bσ : ∀ n, ∀ᵐ t ∂τ, ‖h.J (σ n t)‖ ≤ S)
    (lφ : ∀ᵐ t ∂τ, Tendsto (fun n => h.J (φ n t)) atTop (𝓝 (h.J (φ' t))))
    (lσ : ∀ᵐ t ∂τ, Tendsto (fun n => h.J (σ n t)) atTop (𝓝 (h.J (σ' t))))
    (wμ : lmt_WL τ μ μ') (wX : lmt_WL τ X X')
    (wv : ∀ i, lmt_WL τ (fun n t => v n t i) fun t => v' t i)
    (sY : ∀ i, lmt_SL τ (fun n t => B (Y n t) (γ i)) fun t => B (Y' t) (γ i)) :
    lmt_T τ (fun n t => lmt_F h κ Λ Θ (φ n t) (σ n t) (μ n t) (X n t) (Y n t) (v n t) w)
      fun t => lmt_F h κ Λ Θ (φ' t) (σ' t) (μ' t) (X' t) (Y' t) (v' t) w := by
  obtain ⟨Nk, Nl, Nt, k1, l1, t1, hF⟩ := lmt_F_eq hB hκ hκk hΛ hΘ hΛR hΘR w hγ
  have hS : ∀ {N : L2 Ω × L2 Ω → L2 Ω}, lmt_N N →
      lmt_SL τ (fun n t => N (h.J (φ n t), h.J (σ n t)))
        fun t => N (h.J (φ' t), h.J (σ' t)) := by
    intro N ⟨hN, C, hC0, hNC⟩
    refine lmt_dct (C := C * (1 + S + S)) (fun n => hN.comp_aestronglyMeasurable
      ((h.J.continuous.comp_aestronglyMeasurable (mφ n)).prodMk
        (h.J.continuous.comp_aestronglyMeasurable (mσ n)))) (fun n => ?_) ?_
    · filter_upwards [bφ n, bσ n] with t a1 a2
      exact (hNC _ _).trans (mul_le_mul_of_nonneg_left (by linarith) hC0)
    · filter_upwards [lφ, lσ] with t a1 a2
      exact (hN.tendsto _).comp (a1.prodMk_nhds a2)
  have p1 := fun i => lmt_pair (hS (k1 i)) (wX.map (h.G i))
  have p4 := fun i => lmt_pair (sY i) (wv i)
  refine ((((p1 0).lin (p1 1) (-1) (-1)).lin ((lmt_pair (lmt_SL.const (h.J w))
    (hS l1).wl).lin (lmt_pair (hS t1) (wμ.map h.J)) 1 (-1)) 1 1).lin
    ((p4 0).lin (p4 1) 1 1) 1 1).congr (fun n => ae_of_all _ fun t => ?_)
    (ae_of_all _ fun t => ?_) <;>
  · simp only [hF, Fin.sum_univ_two]
    ring

end

/-! ### Tangential derivatives and the div-curl estimate -/

section

/-- A continuous function is bounded on a bounded domain. -/
private theorem gaf_bdd (D : C2Domain 2) {c : E 2 → ℝ} (hc : Continuous c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ D.carrier, |c x| ≤ M := by
  obtain ⟨M, hM⟩ := (D.isBounded.isCompact_closure.exists_bound_of_continuousOn
    (f := c) hc.continuousOn)
  exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x (subset_closure hx)).trans (le_max_left _ _)⟩

/-- Multiplication by a continuous function on `L²(Ω)`. -/
private theorem gaf_M (D : C2Domain 2) {c : E 2 → ℝ} (hc : Continuous c) :
    ∃ A : L2 D.carrier →L[ℝ] L2 D.carrier,
      ∀ f, A f =ᵐ[volume.restrict D.carrier] fun x => c x * f x := by
  obtain ⟨M, hM0, hM⟩ := gaf_bdd D hc
  have hae : ∀ f : L2 D.carrier, ∀ᵐ x ∂(volume.restrict D.carrier), ‖c x * f x‖ ≤ M * ‖f x‖ := by
    intro f
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
  have hm : ∀ f : L2 D.carrier, MemLp (fun x => c x * f x) 2 (volume.restrict D.carrier) :=
    fun f => (Lp.memLp f).of_le_mul (c := M)
      (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (hae f)
  let A₀ : L2 D.carrier →ₗ[ℝ] L2 D.carrier :=
    { toFun := fun f => (hm f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(hm (f + g)).coeFn_toLp, (hm f).coeFn_toLp, (hm g).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun r f => by
        refine Lp.ext ?_
        filter_upwards [(hm (r • f)).coeFn_toLp, (hm f).coeFn_toLp,
          Lp.coeFn_smul r f, Lp.coeFn_smul r ((hm f).toLp _)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
  refine ⟨A₀.mkContinuous M fun f => ?_, fun f => (hm f).coeFn_toLp⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(hm f).coeFn_toLp, hae f] with x h1 h2
  change ‖((hm f).toLp _ : L2 D.carrier) x‖ ≤ _
  rw [h1]
  exact h2

private theorem gaf_M_symm {c : E 2 → ℝ} {A : L2 Ω →L[ℝ] L2 Ω}
    (hA : ∀ f, A f =ᵐ[volume.restrict Ω] fun x => c x * f x) (f g : L2 Ω) :
    ⟪A f, g⟫ = ⟪f, A g⟫ := by
  rw [inner_toFun (hA f) (ae_eq_refl _), inner_toFun (ae_eq_refl _) (hA g)]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- Every `C¹` function is an element of `H¹(Ω)`. -/
private theorem gaf_c1 (D : C2Domain 2) (h : H1 D.carrier V) {t : E 2 → ℝ} (ht : ContDiff ℝ 1 t) :
    ∃ v : V, h.J v =ᵐ[volume.restrict D.carrier] t ∧
      ∀ i, h.G i v =ᵐ[volume.restrict D.carrier] partialDeriv i t := by
  obtain ⟨R, hR⟩ := D.isBounded.subset_closedBall (0 : E 2)
  let κ : ContDiffBump (0 : E 2) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hκ1 : ∀ x ∈ D.carrier, (fun y => κ y * t y) =ᶠ[𝓝 x] t := by
    intro x hx
    have h1 : x ∈ Metric.ball (0 : E 2) (|R| + 1) := by
      have := hR hx
      rw [Metric.mem_closedBall] at this
      rw [Metric.mem_ball]
      linarith [le_abs_self R]
    filter_upwards [Metric.isOpen_ball.mem_nhds h1] with y hy
    rw [κ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  have hf : ContDiff ℝ 1 fun y => κ y * t y := κ.contDiff.mul ht
  have hc : HasCompactSupport fun y => κ y * t y := κ.hasCompactSupport.mul_right
  have hm := h2_c1_memLp hf hc (volume.restrict D.carrier)
  obtain ⟨v, hv1, hv2⟩ := h.full _ _ hm.1 hm.2 fun i =>
    h2_restrict (h2_c1_weak hf hc i) (subset_univ _)
  refine ⟨v, ?_, fun i => ?_⟩
  · filter_upwards [hv1, ae_restrict_mem D.isOpen.measurableSet] with x h1 h2
    rw [h1]
    exact (hκ1 x h2).eq_of_nhds
  · filter_upwards [hv2 i, ae_restrict_mem D.isOpen.measurableSet] with x h1 h2
    rw [h1, partialDeriv, partialDeriv, (hκ1 x h2).fderiv_eq]

/-- Multiplication by a `C¹` function on `L²(Ω)` and on `H¹(Ω)`. -/
private theorem gaf_op (D : C2Domain 2) (hΩ : IsBoundedC3Domain D.carrier)
    (h : H1 D.carrier V)
    {t : E 2 → ℝ} (ht : ContDiff ℝ 1 t) :
    ∃ (A : L2 D.carrier →L[ℝ] L2 D.carrier) (A' : Fin 2 → L2 D.carrier →L[ℝ] L2 D.carrier)
      (L : V → V), (∀ f, A f =ᵐ[volume.restrict D.carrier] fun x => t x * f x) ∧
      (∀ i f, A' i f =ᵐ[volume.restrict D.carrier] fun x => partialDeriv i t x * f x) ∧
      (∀ u, h.J (L u) = A (h.J u)) ∧ ∀ u i, h.G i (L u) = A (h.G i u) + A' i (h.J u) := by
  obtain ⟨A, hA⟩ := gaf_M D ht.continuous
  choose A' hA' using fun i => gaf_M D (h2_pd_cont ht i)
  obtain ⟨τ, hτ1, hτ2⟩ := gaf_c1 D h ht
  have key : ∀ u : V, ∃ w : V, h.J w = A (h.J u) ∧ ∀ i, h.G i w = A (h.G i u) + A' i (h.J u) := by
    intro u
    have e1 : (fun x => h.J τ x * h.J u x) =ᵐ[volume.restrict D.carrier] A (h.J u) := by
      filter_upwards [hτ1, hA (h.J u)] with x h1 h2
      rw [h1, h2]
    have e2 : ∀ i, (fun x => h.J τ x * h.G i u x + h.J u x * h.G i τ x)
        =ᵐ[volume.restrict D.carrier] (A (h.G i u) + A' i (h.J u) : L2 D.carrier) := by
      intro i
      filter_upwards [hτ1, hτ2 i, hA (h.G i u), hA' i (h.J u),
        Lp.coeFn_add (A (h.G i u)) (A' i (h.J u))] with x h1 h2 h3 h4 h5
      rw [h1, h2, h5, Pi.add_apply, h3, h4]
      ring
    obtain ⟨w, hw1, hw2⟩ := h1_mul hΩ h τ u ((Lp.memLp _).ae_eq e1.symm)
      fun i => (Lp.memLp _).ae_eq (e2 i).symm
    exact ⟨w, Lp.ext (hw1.trans e1), fun i => Lp.ext ((hw2 i).trans (e2 i))⟩
  choose L hL1 hL2 using key
  exact ⟨A, A', L, hA, hA', hL1, hL2⟩

/-- A closed condition holds on the space when it holds for the test functions. -/
private theorem gaf_dense (h : H1 Ω V) {P : V → Prop} (hP : IsClosed {v | P v})
    (ht : ∀ v : V, ∀ η : E 2 → ℝ, IsTestFunctionOn univ η → h.J v =ᵐ[volume.restrict Ω] η →
      (∀ i, h.G i v =ᵐ[volume.restrict Ω] partialDeriv i η) → P v) (v : V) : P v :=
  (hP.closure_subset_iff (s := {v | ∃ η : E 2 → ℝ, IsTestFunctionOn univ η ∧
    h.J v =ᵐ[volume.restrict Ω] η ∧ (∀ i, h.G i v =ᵐ[volume.restrict Ω] partialDeriv i η) ∧
    h.Tr v =ᵐ[surfaceMeasure Ω] η})).2
    (by rintro w ⟨η, h1, h2, h3, -⟩; exact ht w η h1 h2 h3) (h.dense v)

/-- `tang` with multiplication operators. -/
private theorem gaf_tang (D : C2Domain 2) (h : H1 D.carrier V) (i k : Fin 2)
    {A B : L2 D.carrier →L[ℝ] L2 D.carrier}
    (hA : ∀ f, A f =ᵐ[volume.restrict D.carrier] fun x => partialDeriv i D.ρ x * f x)
    (hB : ∀ f, B f =ᵐ[volume.restrict D.carrier] fun x => partialDeriv k D.ρ x * f x) (u v : V) :
    ⟪A (h.J u), h.G k v⟫ + ⟪A (h.J v), h.G k u⟫ =
      ⟪B (h.J u), h.G i v⟫ + ⟪B (h.J v), h.G i u⟫ := by
  refine gaf_dense h (P := fun v => ⟪A (h.J u), h.G k v⟫ + ⟪A (h.J v), h.G k u⟫ =
      ⟪B (h.J u), h.G i v⟫ + ⟪B (h.J v), h.G i u⟫) (isClosed_eq (by fun_prop) (by fun_prop))
    (fun v ξ hξ hv1 hv2 => ?_) v
  refine gaf_dense h (P := fun u => ⟪A (h.J u), h.G k v⟫ + ⟪A (h.J v), h.G k u⟫ =
      ⟪B (h.J u), h.G i v⟫ + ⟪B (h.J v), h.G i u⟫) (isClosed_eq (by fun_prop) (by fun_prop))
    (fun u η hη hu1 hu2 => ?_) u
  have h1 : ∀ x, partialDeriv k (fun y => η y * ξ y) x =
      partialDeriv k η x * ξ x + η x * partialDeriv k ξ x :=
    h2_pd_mul (hη.1.of_le (by simp)) (hξ.1.of_le (by simp)) k
  have h2 : ∀ x, partialDeriv i (fun y => η y * ξ y) x =
      partialDeriv i η x * ξ x + η x * partialDeriv i ξ x :=
    h2_pd_mul (hη.1.of_le (by simp)) (hξ.1.of_le (by simp)) i
  have h3 := gmt_tan D (g := fun y => η y * ξ y) ((hη.1.mul hξ.1).of_le (by simp))
    hη.2.1.mul_right (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
  have hi : ∀ a b : L2 D.carrier, Integrable (fun x => a x * b x) (volume.restrict D.carrier) :=
    fun a b => (Lp.memLp a).integrable_mul (Lp.memLp b)
  have e : ∀ a b : L2 D.carrier, ⟪a, b⟫ = ∫ x in D.carrier, a x * b x := fun a b =>
    inner_toFun (ae_eq_refl _) (ae_eq_refl _)
  have hi2 : ∀ a b c d : L2 D.carrier, Integrable (fun x => a x * b x + c x * d x)
    (volume.restrict D.carrier) := fun a b c d => (hi a b).add (hi c d)
  have e2 : ∀ a b c d : L2 D.carrier, ⟪a, b⟫ + ⟪c, d⟫ =
      ∫ x in D.carrier, (a x * b x + c x * d x) := fun a b c d => by
    rw [e a b, e c d]
    exact (integral_add (hi a b) (hi c d)).symm
  rw [e2 (A (h.J u)) (h.G k v) (A (h.J v)) (h.G k u), e2 (B (h.J u)) (h.G i v) (B (h.J v))
    (h.G i u), ← sub_eq_zero]
  refine (integral_sub (hi2 _ _ _ _) (hi2 _ _ _ _)).symm.trans (Eq.trans ?_ h3)
  refine integral_congr_ae ?_
  filter_upwards [hA (h.J u), hA (h.J v), hB (h.J u), hB (h.J v), hu1, hu2 i, hu2 k, hv1, hv2 i,
    hv2 k] with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  change A (h.J u) x * h.G k v x + A (h.J v) x * h.G k u x -
    (B (h.J u) x * h.G i v x + B (h.J v) x * h.G i u x) =
    partialDeriv k (fun y => η y * ξ y) x * partialDeriv i D.ρ x -
      partialDeriv i (fun y => η y * ξ y) x * partialDeriv k D.ρ x
  rw [h1, h2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
  ring

/-- The extension of `f` by zero is weakly differentiable. -/
private def gaf_Z (h : H1 Ω V) (f : V) : Prop := ∀ k v, ⟪h.J f, h.G k v⟫ + ⟪h.G k f, h.J v⟫ = 0

private theorem gaf_Z_op {h : H1 Ω V} {t : E 2 → ℝ} {A : L2 Ω →L[ℝ] L2 Ω}
    {A' : Fin 2 → L2 Ω →L[ℝ] L2 Ω}
    {L : V → V} (hA : ∀ f, A f =ᵐ[volume.restrict Ω] fun x => t x * f x)
    (hA' : ∀ i f, A' i f =ᵐ[volume.restrict Ω] fun x => partialDeriv i t x * f x)
    (hL : ∀ u, h.J (L u) = A (h.J u)) (hL' : ∀ u i, h.G i (L u) = A (h.G i u) + A' i (h.J u))
    {f : V} (hf : gaf_Z h f) : gaf_Z h (L f) := by
  intro k v
  have h1 := hf k (L v)
  rw [hL, hL', inner_add_right] at h1
  rw [hL, hL', inner_add_left, gaf_M_symm hA, gaf_M_symm hA, gaf_M_symm (hA' k)]
  linarith

private theorem gaf_Z_add {h : H1 Ω V} {f g : V} (hf : gaf_Z h f) (hg : gaf_Z h g) : gaf_Z h
    (f + g) := by
  intro k v
  have h1 := hf k v
  have h2 := hg k v
  rw [map_add, map_add, inner_add_left, inner_add_left]
  linarith

/-- The null Lagrangian vanishes when one function has zero boundary values. -/
private theorem gaf_null {h : H1 Ω V} {f : V} (hf : gaf_Z h f) (g : V) :
    ⟪h.G 0 f, h.G 1 g⟫ - ⟪h.G 1 f, h.G 0 g⟫ = 0 := by
  refine gaf_dense h (P := fun g => ⟪h.G 0 f, h.G 1 g⟫ - ⟪h.G 1 f, h.G 0 g⟫ = 0)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun v η hη _ hv => ?_) g
  obtain ⟨v0, a1, a2, -⟩ := h.test _ (h2_pd_test hη 0)
  obtain ⟨v1, b1, b2, -⟩ := h.test _ (h2_pd_test hη 1)
  have e1 : h.G 1 v = h.J v1 := Lp.ext ((hv 1).trans b1.symm)
  have e0 : h.G 0 v = h.J v0 := Lp.ext ((hv 0).trans a1.symm)
  have e2 : h.G 0 v1 = h.G 1 v0 := by
    refine Lp.ext ((b2 0).trans (EventuallyEq.trans ?_ (a2 1).symm))
    exact ae_of_all _ fun x => h2_test_pd hη 0 1 x
  have h1 := hf 0 v1
  have h2 := hf 1 v0
  rw [e2] at h1
  rw [e0, e1]
  linarith

/-- A function that vanishes outside the domain and is `C¹` gives zero boundary values. -/
private theorem gaf_Z_cut (D : C2Domain 2) {h : H1 D.carrier V} {t : E 2 → ℝ} (ht : ContDiff ℝ 1 t)
    (ht1 : ∀ x, 0 ≤ t x) (ht0 : ∀ x, x ∉ D.carrier → t x = 0)
    {A : L2 D.carrier →L[ℝ] L2 D.carrier} {A' : Fin 2 → L2 D.carrier →L[ℝ] L2 D.carrier}
    {L : V → V} (hA : ∀ f, A f =ᵐ[volume.restrict D.carrier] fun x => t x * f x)
    (hA' : ∀ i f, A' i f =ᵐ[volume.restrict D.carrier] fun x => partialDeriv i t x * f x)
    (hL : ∀ u, h.J (L u) = A (h.J u)) (hL' : ∀ u i, h.G i (L u) = A (h.G i u) + A' i (h.J u))
    (u : V) : gaf_Z h (L u) := by
  intro k v
  rw [hL, hL']
  refine gaf_dense h (P := fun v => ⟪A (h.J u), h.G k v⟫ +
      ⟪A (h.G k u) + A' k (h.J u), h.J v⟫ = 0) (isClosed_eq (by fun_prop) (by fun_prop))
    (fun v ξ hξ hv1 hv2 => ?_) v
  refine gaf_dense h (P := fun u => ⟪A (h.J u), h.G k v⟫ +
      ⟪A (h.G k u) + A' k (h.J u), h.J v⟫ = 0) (isClosed_eq (by fun_prop) (by fun_prop))
    (fun u η hη hu1 hu2 => ?_) u
  have hp : ContDiff ℝ 1 fun y => η y * ξ y := (hη.1.mul hξ.1).of_le (by simp)
  have h1 : ∀ x, partialDeriv k (fun y => η y * ξ y) x =
      partialDeriv k η x * ξ x + η x * partialDeriv k ξ x :=
    h2_pd_mul (hη.1.of_le (by simp)) (hξ.1.of_le (by simp)) k
  have h2 : ∀ x, partialDeriv k (fun y => t y * (η y * ξ y)) x =
      partialDeriv k t x * (η x * ξ x) + t x * partialDeriv k (fun y => η y * ξ y) x :=
    h2_pd_mul ht hp k
  have hs : HasCompactSupport fun y => t y * (η y * ξ y) :=
    HasCompactSupport.mul_left (HasCompactSupport.mul_right hη.2.1)
  have h3 : ∫ x, partialDeriv k (fun y => t y * (η y * ξ y)) x = 0 :=
    gmt_zero (ht.mul hp) hs (EuclideanSpace.single k 1)
  have hi : ∀ a b : L2 D.carrier, Integrable (fun x => a x * b x) (volume.restrict D.carrier) :=
    fun a b => (Lp.memLp a).integrable_mul (Lp.memLp b)
  have e : ∀ a b : L2 D.carrier, ⟪a, b⟫ = ∫ x in D.carrier, a x * b x := fun a b =>
    inner_toFun (ae_eq_refl _) (ae_eq_refl _)
  have h4 : ∫ x in D.carrier, partialDeriv k (fun y => t y * (η y * ξ y)) x = 0 := by
    rw [← h3]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h6 : fderiv ℝ t x = 0 := by
      refine IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
      rw [ht0 x hx]
      exact ht1 y
    rw [h2, partialDeriv, h6, ht0 x hx]
    simp
  rw [e (A (h.J u)) (h.G k v), e (A (h.G k u) + A' k (h.J u)) (h.J v)]
  refine (integral_add (hi (A (h.J u)) (h.G k v)) (hi (A (h.G k u) + A' k (h.J u))
    (h.J v))).symm.trans (Eq.trans ?_ h4)
  refine integral_congr_ae ?_
  filter_upwards [hA (h.J u), hA (h.G k u), hA' k (h.J u), Lp.coeFn_add (A (h.G k u))
    (A' k (h.J u)), hu1, hu2 k, hv1, hv2 k] with x a1 a2 a3 a4 a5 a6 a7 a8
  rw [h2, h1, a1, a4, Pi.add_apply, a2, a3, a5, a6, a7, a8]
  ring

end

section

/-- The source of a field in the weak sense is its divergence. -/
private theorem gaf_div (hO : IsOpen Ω) (h : H1 Ω V) {W : Fin 2 → V} {g : L2 Ω}
    (hW : ∀ ζ, ∑ i, ⟪h.J (W i), h.G i ζ⟫ = -⟪g, h.J ζ⟫) : h.G 0 (W 0) + h.G 1 (W 1) = g := by
  have key : ∀ φ : E 2 → ℝ, IsTestFunctionOn Ω φ →
      ∫ x in Ω, (h.G 0 (W 0) + h.G 1 (W 1) - g : L2 Ω) x * φ x = 0 := by
    intro φ hφ
    obtain ⟨ζ, z1, z2, -⟩ := h.test φ (test_univ hφ)
    have h1 : ∀ i, ⟪h.J (W i), h.G i ζ⟫ = -⟪h.G i (W i), h.J ζ⟫ := fun i => by
      rw [inner_toFun (ae_eq_refl _) (z2 i), inner_toFun (ae_eq_refl _) z1]
      exact h.weak (W i) i φ hφ
    have h2 := hW ζ
    rw [Fin.sum_univ_two, h1, h1] at h2
    rw [← inner_toFun (ae_eq_refl _) z1, inner_sub_left, inner_add_left]
    linarith
  have h0 : IsWeakPartialDerivOn Ω 0 (fun _ => 0) (h.G 0 (W 0) + h.G 1 (W 1) - g : L2 Ω) := by
    intro φ hφ
    rw [key φ hφ]
    simp
  have h1 : IsWeakPartialDerivOn Ω 0 (fun _ => 0) (fun _ => 0) := by
    intro φ _
    simp
  have h2 := weak_unique hO (Lp.memLp _) MemLp.zero' h0 h1
  rw [← sub_eq_zero]
  refine Lp.ext (h2.trans ?_)
  exact (Lp.coeFn_zero ℝ 2 _).symm

private theorem gaf_alg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N₀ N₁ N P₀ P₁ : H →L[ℝ] H} (h₀ : ∀ f g, ⟪N₀ f, g⟫ = ⟪f, N₀ g⟫)
    (h₁ : ∀ f g, ⟪N₁ f, g⟫ = ⟪f, N₁ g⟫) (hk : ∀ f g, ⟪N f, g⟫ = ⟪f, N g⟫)
    (p₀ : ∀ f g, ⟪P₀ f, g⟫ = ⟪f, P₀ g⟫) (p₁ : ∀ f g, ⟪P₁ f, g⟫ = ⟪f, P₁ g⟫)
    {w₀ w₁ a₀ a₁ d₀ d₁ v v₀ v₁ y : H}
    (t₀ : ⟪N₀ w₀, y⟫ + ⟪N₀ v, a₀⟫ = ⟪N w₀, v₀⟫ + ⟪N v, d₀⟫)
    (t₁ : ⟪N₁ w₁, y⟫ + ⟪N₁ v, a₁⟫ = ⟪N w₁, v₁⟫ + ⟪N v, d₁⟫)
    (e : ⟪w₀, N v₀ + P₀ v⟫ + ⟪w₁, N v₁ + P₁ v⟫ = -⟪d₀ + d₁, N v⟫) :
    ⟪N₀ w₀ + N₁ w₁, y⟫ + ⟪(N₀ a₀ + P₀ w₀) + (N₁ a₁ + P₁ w₁), v⟫ = 0 := by
  simp only [inner_add_left, inner_add_right] at e ⊢
  have e0 := real_inner_comm d₀ (N v)
  have e1 := real_inner_comm d₁ (N v)
  have e2 := real_inner_comm a₀ (N₀ v)
  have e3 := real_inner_comm a₁ (N₁ v)
  rw [h₀ a₀, h₁ a₁, p₀ w₀, p₁ w₁]
  rw [hk w₀, hk w₁] at *
  linarith

/-- The normal component of a tangential field has zero boundary values. -/
private theorem gaf_Z_normal (D : C2Domain 2) (h : H1 D.carrier V) {W : Fin 2 → V}
    {g : L2 D.carrier}
    (hW : ∀ ζ, ∑ i, ⟪h.J (W i), h.G i ζ⟫ = -⟪g, h.J ζ⟫)
    {A : Fin 2 → L2 D.carrier →L[ℝ] L2 D.carrier}
    {A' : Fin 2 → Fin 2 → L2 D.carrier →L[ℝ] L2 D.carrier} {L : Fin 2 → V → V}
    (hA : ∀ i f, A i f =ᵐ[volume.restrict D.carrier] fun x => partialDeriv i D.ρ x * f x)
    (hA' : ∀ i j f, A' i j f =ᵐ[volume.restrict D.carrier]
      fun x => partialDeriv j (partialDeriv i D.ρ) x * f x)
    (hL : ∀ i u, h.J (L i u) = A i (h.J u))
    (hL' : ∀ i u j, h.G j (L i u) = A i (h.G j u) + A' i j (h.J u)) :
    gaf_Z h (L 0 (W 0) + L 1 (W 1)) := by
  have hs : ∀ i j x, partialDeriv j (partialDeriv i D.ρ) x =
      partialDeriv i (partialDeriv j D.ρ) x := by
    intro i j x
    have h1 : ∀ i j, partialDeriv j (partialDeriv i D.ρ) x = fderiv ℝ (fderiv ℝ D.ρ) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
      intro i j
      have h2 := gmt_mul D (g := fun _ => 1) contDiff_const (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) x
      simp only [one_mul] at h2
      rw [partialDeriv]
      refine h2.trans ?_
      simp
    rw [h1, h1]
    exact gmt_symm D _ _ x
  have hAA : ∀ i j, A' i j = A' j i := fun i j => by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [hA' i j f, hA' j i f] with x h1 h2
    rw [h1, h2, hs]
  have hdiv := gaf_div D.isOpen h hW
  intro k v
  have h1 := hW (L k v)
  rw [Fin.sum_univ_two, hL, hL', hL', ← hdiv] at h1
  have g1 : h.J (L 0 (W 0) + L 1 (W 1)) = A 0 (h.J (W 0)) + A 1 (h.J (W 1)) :=
    (h.J.map_add _ _).trans (congrArg₂ _ (hL _ _) (hL _ _))
  have g2 : h.G k (L 0 (W 0) + L 1 (W 1)) = (A 0 (h.G k (W 0)) + A' k 0 (h.J (W 0))) +
      (A 1 (h.G k (W 1)) + A' k 1 (h.J (W 1))) := by
    rw [← hAA 0 k, ← hAA 1 k]
    exact ((h.G k).map_add _ _).trans (congrArg₂ _ (hL' _ _ _) (hL' _ _ _))
  rw [g1, g2]
  exact gaf_alg (gaf_M_symm (hA 0)) (gaf_M_symm (hA 1)) (gaf_M_symm (hA k))
    (gaf_M_symm (hA' k 0)) (gaf_M_symm (hA' k 1)) (gaf_tang D h 0 k (hA 0) (hA k) (W 0) v)
    (gaf_tang D h 1 k (hA 1) (hA k) (W 1) v) h1

/-- The auxiliary functions of the decomposition of a field in the normal and the tangential
direction. -/
private theorem gaf_fun (D : C2Domain 2) : ∃ s r : E 2 → ℝ, ContDiff ℝ 1 s ∧ ContDiff ℝ 1 r ∧
    (∀ x, 0 ≤ s x) ∧ (∀ x, x ∉ D.carrier → s x = 0) ∧ ∀ x ∈ D.carrier,
      (partialDeriv 0 D.ρ x ^ 2 + partialDeriv 1 D.ρ x ^ 2 + s x) * r x = 1 := by
  have hρ : ContDiff ℝ 1 D.ρ := D.contDiff_ρ.of_le (by norm_num)
  have hn : ∀ i, ContDiff ℝ 1 (partialDeriv i D.ρ) := fun i => gmt_c1 D _
  have hg0 : ∀ y : ℝ, 0 ≤ expNegInvGlue y := expNegInvGlue.nonneg
  have h1 : ContDiff ℝ 1 fun x => expNegInvGlue (-D.ρ x) :=
    (expNegInvGlue.contDiff (n := 1)).comp hρ.neg
  have h2 : ContDiff ℝ 1 fun x => expNegInvGlue (D.ρ x) :=
    (expNegInvGlue.contDiff (n := 1)).comp hρ
  have hq : ∀ x, 0 < partialDeriv 0 D.ρ x ^ 2 + partialDeriv 1 D.ρ x ^ 2 +
      expNegInvGlue (-D.ρ x) + expNegInvGlue (D.ρ x) := by
    intro x
    have a1 := hg0 (-D.ρ x)
    have a2 := hg0 (D.ρ x)
    have a3 := sq_nonneg (partialDeriv 0 D.ρ x)
    have a4 := sq_nonneg (partialDeriv 1 D.ρ x)
    rcases lt_trichotomy (D.ρ x) 0 with hx | hx | hx
    · have := expNegInvGlue.pos_of_pos (neg_pos.2 hx)
      linarith
    · by_contra hc
      have b0 : partialDeriv 0 D.ρ x = 0 := by
        by_contra hb
        have : 0 < partialDeriv 0 D.ρ x ^ 2 := by positivity
        linarith
      have b1 : partialDeriv 1 D.ρ x = 0 := by
        by_contra hb
        have : 0 < partialDeriv 1 D.ρ x ^ 2 := by positivity
        linarith
      refine D.fderiv_ne_zero x hx ?_
      refine ContinuousLinearMap.coe_injective ?_
      refine (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_
      fin_cases i
      · simpa [partialDeriv] using b0
      · simpa [partialDeriv] using b1
    · have := expNegInvGlue.pos_of_pos hx
      linarith
  refine ⟨_, fun x => (partialDeriv 0 D.ρ x ^ 2 + partialDeriv 1 D.ρ x ^ 2 +
      expNegInvGlue (-D.ρ x) + expNegInvGlue (D.ρ x))⁻¹, h1,
    ((((hn 0).pow 2).add ((hn 1).pow 2)).add h1 |>.add h2).inv fun x => (hq x).ne',
    fun x => hg0 _, fun x hx => ?_, fun x hx => ?_⟩
  · refine expNegInvGlue.zero_of_nonpos ?_
    have h3 : ¬D.ρ x < 0 := by
      rw [D.carrier_eq] at hx
      exact hx
    linarith [not_lt.1 h3]
  · have h3 : expNegInvGlue (D.ρ x) = 0 := expNegInvGlue.zero_of_nonpos (by
      rw [D.carrier_eq] at hx
      exact le_of_lt hx)
    have h4 := hq x
    simp only [h3, add_zero] at h4 ⊢
    exact mul_inv_cancel₀ h4.ne'

end

section

variable [CompleteSpace V]

private theorem gaf_bil {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T₀ T₁ P₀₀ P₀₁ P₁₀ P₁₁ : H →L[ℝ] H} {κ : ℝ} (h0 : ‖T₀‖ ≤ κ) (h1 : ‖T₁‖ ≤ κ)
    (h2 : ‖P₀₀‖ ≤ κ) (h3 : ‖P₀₁‖ ≤ κ) (h4 : ‖P₁₀‖ ≤ κ) (h5 : ‖P₁₁‖ ≤ κ) {b b₀ b₁ : H}
    (e : ⟪T₀ b₀, T₁ b₁⟫ = ⟪T₀ b₁, T₁ b₀⟫) :
    |⟪T₀ b₀ + P₀₀ b, T₁ b₁ + P₁₁ b⟫ - ⟪T₀ b₁ + P₀₁ b, T₁ b₀ + P₁₀ b⟫| ≤
      2 * κ ^ 2 * ‖b‖ * (‖b‖ + ‖b₀‖ + ‖b₁‖) := by
  have key : ∀ {A B : H →L[ℝ] H}, ‖A‖ ≤ κ → ‖B‖ ≤ κ → ∀ x y : H,
      |⟪A x, B y⟫| ≤ κ ^ 2 * (‖x‖ * ‖y‖) := by
    intro A B hA hB x y
    have hκ : 0 ≤ κ := (norm_nonneg _).trans hA
    calc |⟪A x, B y⟫| ≤ ‖A x‖ * ‖B y‖ := abs_real_inner_le_norm _ _
      _ ≤ (κ * ‖x‖) * (κ * ‖y‖) := mul_le_mul (A.le_of_opNorm_le hA x) (B.le_of_opNorm_le hB y)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have k1 := abs_le.1 (key h0 h5 b₀ b)
  have k2 := abs_le.1 (key h2 h1 b b₁)
  have k3 := abs_le.1 (key h2 h5 b b)
  have k4 := abs_le.1 (key h0 h4 b₁ b)
  have k5 := abs_le.1 (key h3 h1 b b₀)
  have k6 := abs_le.1 (key h3 h4 b b)
  simp only [inner_add_left, inner_add_right, e]
  rw [abs_le]
  constructor <;> nlinarith

private theorem gaf_lin {a b : E 2 → ℝ} {A B : L2 Ω →L[ℝ] L2 Ω}
    (hA : ∀ f, A f =ᵐ[volume.restrict Ω] fun x => a x * f x)
    (hB : ∀ f, B f =ᵐ[volume.restrict Ω] fun x => b x * f x) (f g : L2 Ω) :
    (A f + B g : L2 Ω) =ᵐ[volume.restrict Ω] (fun x => a x * f x + b x * g x) ∧
      (A f - B g : L2 Ω) =ᵐ[volume.restrict Ω] fun x => a x * f x - b x * g x := by
  constructor
  · filter_upwards [hA f, hB g, Lp.coeFn_add (A f) (B g)] with x h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2]
  · filter_upwards [hA f, hB g, Lp.coeFn_sub (A f) (B g)] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]

private theorem gaf_dec {n s r t : E 2 → ℝ} {N S R T : L2 Ω →L[ℝ] L2 Ω}
    (h0 : ∀ f, N f =ᵐ[volume.restrict Ω] fun x => n x * f x)
    (hs : ∀ f, S f =ᵐ[volume.restrict Ω] fun x => s x * f x)
    (hr : ∀ f, R f =ᵐ[volume.restrict Ω] fun x => r x * f x)
    (ht : ∀ f, T f =ᵐ[volume.restrict Ω] fun x => t x * f x) {a b w : L2 Ω} {a' b' : E 2 → ℝ}
    (ha : a =ᵐ[volume.restrict Ω] a') (hb : b =ᵐ[volume.restrict Ω] b')
    (hq : ∀ᵐ x ∂(volume.restrict Ω), r x * (n x * a' x + s x * w x) + t x * b' x = w x) :
    R (N a + S w) + T b = w := by
  refine Lp.ext ?_
  filter_upwards [(gaf_lin hr ht (N a + S w) b).1, (gaf_lin h0 hs a w).1, ha, hb, hq]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

private theorem gaf_swap {t₀ t₁ : E 2 → ℝ} {T₀ T₁ : L2 Ω →L[ℝ] L2 Ω}
    (h0 : ∀ f, T₀ f =ᵐ[volume.restrict Ω] fun x => t₀ x * f x)
    (h1 : ∀ f, T₁ f =ᵐ[volume.restrict Ω] fun x => t₁ x * f x) (a b : L2 Ω) :
    ⟪T₀ a, T₁ b⟫ = ⟪T₀ b, T₁ a⟫ := by
  rw [inner_toFun (h0 a) (h1 b), inner_toFun (h0 b) (h1 a)]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

private theorem gaf_sup {Y : Type*} [SeminormedAddCommGroup Y] (T₀ T₁ : Y) (P₀ P₁ N : Fin 2 → Y)
    (N' : Fin 2 → Fin 2 → Y) : ∃ κ : ℝ, 0 ≤ κ ∧ (‖T₀‖ ≤ κ ∧ ‖T₁‖ ≤ κ) ∧
      (∀ i, ‖P₀ i‖ ≤ κ ∧ ‖P₁ i‖ ≤ κ) ∧ (∀ i, ‖N i‖ ≤ κ) ∧ ∀ i j, ‖N' i j‖ ≤ κ := by
  have a1 : ∀ (P : Fin 2 → Y) i, ‖P i‖ ≤ ∑ i, ‖P i‖ := fun P i =>
    Finset.single_le_sum (f := fun i => ‖P i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have a4 : ∀ i j, ‖N' i j‖ ≤ ∑ i, ∑ j, ‖N' i j‖ := fun i j =>
    (a1 (N' i) j).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖N' i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have b1 := norm_nonneg T₀
  have b2 := norm_nonneg T₁
  have b3 := (norm_nonneg _).trans (a1 P₀ 0)
  have b4 := (norm_nonneg _).trans (a1 P₁ 0)
  have b5 := (norm_nonneg _).trans (a1 N 0)
  have b6 := (norm_nonneg _).trans (a4 0 0)
  exact ⟨‖T₀‖ + ‖T₁‖ + ∑ i, ‖P₀ i‖ + ∑ i, ‖P₁ i‖ + ∑ i, ‖N i‖ + ∑ i, ∑ j, ‖N' i j‖,
    by linarith, ⟨by linarith, by linarith⟩,
    fun i => ⟨by linarith [a1 P₀ i], by linarith [a1 P₁ i]⟩,
    fun i => by linarith [a1 N i], fun i j => by linarith [a4 i j]⟩

omit [CompleteSpace V] in
/-- Only the tangential part contributes to the null Lagrangian. -/
private theorem gaf_split {h : H1 Ω V} {w₀ w₁ z₀ z₁ r₀ r₁ : V} (h0 : gaf_Z h z₀) (h1 : gaf_Z h z₁)
    (d0 : w₀ = z₀ + r₀) (d1 : w₁ = z₁ + r₁) :
    ⟪h.G 0 w₀, h.G 1 w₁⟫ - ⟪h.G 1 w₀, h.G 0 w₁⟫ =
      ⟪h.G 0 r₀, h.G 1 r₁⟫ - ⟪h.G 1 r₀, h.G 0 r₁⟫ := by
  have n0 := gaf_null h0 w₁
  have n1 := gaf_null h1 r₀
  have x4 : ⟪h.G 0 r₀, h.G 1 w₁⟫ = ⟪h.G 0 r₀, h.G 1 z₁⟫ + ⟪h.G 0 r₀, h.G 1 r₁⟫ := by
    rw [d1, map_add]
    exact inner_add_right _ _ _
  have x5 : ⟪h.G 1 r₀, h.G 0 w₁⟫ = ⟪h.G 1 r₀, h.G 0 z₁⟫ + ⟪h.G 1 r₀, h.G 0 r₁⟫ := by
    rw [d1, map_add]
    exact inner_add_right _ _ _
  have y4 : ⟪h.G 0 w₀, h.G 1 w₁⟫ = ⟪h.G 0 z₀, h.G 1 w₁⟫ + ⟪h.G 0 r₀, h.G 1 w₁⟫ := by
    conv_lhs => rw [d0, map_add]
    exact inner_add_left _ _ _
  have y5 : ⟪h.G 1 w₀, h.G 0 w₁⟫ = ⟪h.G 1 z₀, h.G 0 w₁⟫ + ⟪h.G 1 r₀, h.G 0 w₁⟫ := by
    conv_lhs => rw [d0, map_add]
    exact inner_add_left _ _ _
  have x6 := real_inner_comm (h.G 0 r₀) (h.G 1 z₁)
  have x7 := real_inner_comm (h.G 1 r₀) (h.G 0 z₁)
  linarith

/-- Multiplication operators for the function `t` on `L²(Ω)` and on `H¹(Ω)`. -/
private structure gaf_O (h : H1 Ω V) (t : E 2 → ℝ) (A : L2 Ω →L[ℝ] L2 Ω)
    (A' : Fin 2 → L2 Ω →L[ℝ] L2 Ω)
    (L : V → V) : Prop where
  a : ∀ f, A f =ᵐ[volume.restrict Ω] fun x => t x * f x
  a' : ∀ i f, A' i f =ᵐ[volume.restrict Ω] fun x => partialDeriv i t x * f x
  j : ∀ u, h.J (L u) = A (h.J u)
  g : ∀ u i, h.G i (L u) = A (h.G i u) + A' i (h.J u)

omit [CompleteSpace V] in
private theorem gaf_O_ex (D : C2Domain 2) (hΩ : IsBoundedC3Domain D.carrier) (h : H1 D.carrier V)
    {t : E 2 → ℝ} (ht : ContDiff ℝ 1 t) : ∃ A A' L, gaf_O h t A A' L := by
  obtain ⟨A, A', L, h1, h2, h3, h4⟩ := gaf_op D hΩ h ht
  exact ⟨A, A', L, h1, h2, h3, h4⟩

omit [CompleteSpace V] in
private theorem gaf_partW (D : C2Domain 2) (h : H1 D.carrier V) {s r : E 2 → ℝ}
    (hs : ContDiff ℝ 1 s) (hs0 : ∀ x, 0 ≤ s x) (hs1 : ∀ x, x ∉ D.carrier → s x = 0)
    (hq : ∀ x ∈ D.carrier,
      (partialDeriv 0 D.ρ x ^ 2 + partialDeriv 1 D.ρ x ^ 2 + s x) * r x = 1)
    {T₀ T₁ S R : L2 D.carrier →L[ℝ] L2 D.carrier}
    {P₀ P₁ S' R' N : Fin 2 → L2 D.carrier →L[ℝ] L2 D.carrier}
    {N' : Fin 2 → Fin 2 → L2 D.carrier →L[ℝ] L2 D.carrier} {L₀ L₁ LS LR : V → V}
    {LN : Fin 2 → V → V} (oN : ∀ i, gaf_O h (partialDeriv i D.ρ) (N i) (N' i) (LN i))
    (oS : gaf_O h s S S' LS) (oR : gaf_O h r R R' LR)
    (o0 : gaf_O h (fun x => -partialDeriv 1 D.ρ x * r x) T₀ P₀ L₀)
    (o1 : gaf_O h (fun x => partialDeriv 0 D.ρ x * r x) T₁ P₁ L₁)
    {W : Fin 2 → V} {g : L2 D.carrier}
    (hW : ∀ ζ, ∑ i, ⟪h.J (W i), h.G i ζ⟫ = -⟪g, h.J ζ⟫) {a b : V}
    (ha : a = LN 0 (W 0) + LN 1 (W 1)) (hb : b = LN 0 (W 1) - LN 1 (W 0)) :
    (∀ i, gaf_Z h (LR (LN i a + LS (W i)))) ∧ W 0 = LR (LN 0 a + LS (W 0)) + L₀ b ∧
      W 1 = LR (LN 1 a + LS (W 1)) + L₁ b := by
  have hZa : gaf_Z h a := by
    rw [ha]
    exact gaf_Z_normal D h hW (fun i => (oN i).a) (fun i => (oN i).a') (fun i => (oN i).j)
      fun i => (oN i).g
  have hJa : h.J a = N 0 (h.J (W 0)) + N 1 (h.J (W 1)) := by
    rw [ha]
    exact (h.J.map_add _ _).trans (congrArg₂ _ ((oN 0).j _) ((oN 1).j _))
  have hJb : h.J b = N 0 (h.J (W 1)) - N 1 (h.J (W 0)) := by
    rw [hb]
    exact (h.J.map_sub _ _).trans (congrArg₂ _ ((oN 0).j _) ((oN 1).j _))
  have hJZ : ∀ i, h.J (LR (LN i a + LS (W i))) = R (N i (h.J a) + S (h.J (W i))) := fun i =>
    (oR.j _).trans (congrArg R ((h.J.map_add _ _).trans (congrArg₂ _ ((oN i).j _) (oS.j _))))
  have ea := (gaf_lin (oN 0).a (oN 1).a (h.J (W 0)) (h.J (W 1))).1
  have eb := (gaf_lin (oN 0).a (oN 1).a (h.J (W 1)) (h.J (W 0))).2
  rw [← hJa] at ea
  rw [← hJb] at eb
  have hqe : ∀ᵐ x ∂(volume.restrict D.carrier),
      (partialDeriv 0 D.ρ x ^ 2 + partialDeriv 1 D.ρ x ^ 2 + s x) * r x = 1 :=
    (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx => hq x hx
  refine ⟨fun i => gaf_Z_op oR.a oR.a' oR.j oR.g (gaf_Z_add
    (gaf_Z_op (oN i).a (oN i).a' (oN i).j (oN i).g hZa)
      (gaf_Z_cut D hs hs0 hs1 oS.a oS.a' oS.j oS.g (W i))), h.inj ?_, h.inj ?_⟩
  · refine Eq.trans ?_ ((h.J.map_add _ _).trans (congrArg₂ _ (hJZ 0) (o0.j b))).symm
    refine (gaf_dec (oN 0).a oS.a oR.a o0.a ea eb ?_).symm
    filter_upwards [hqe] with x hx
    linear_combination h.J (W 0) x * hx
  · refine Eq.trans ?_ ((h.J.map_add _ _).trans (congrArg₂ _ (hJZ 1) (o1.j b))).symm
    refine (gaf_dec (oN 1).a oS.a oR.a o1.a ea eb ?_).symm
    filter_upwards [hqe] with x hx
    linear_combination h.J (W 1) x * hx

private theorem gaf_num {κ P Q b c d : ℝ} (hκ : 0 ≤ κ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hb0 : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hb : b ≤ κ * P) (h : b + c + d ≤ κ * (3 * P + Q)) :
    2 * κ ^ 2 * b * (b + c + d) ≤ 6 * κ ^ 4 * P * (P + Q) := by
  calc 2 * κ ^ 2 * b * (b + c + d) ≤ 2 * κ ^ 2 * (κ * P) * (κ * (3 * P + Q)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) h (by positivity)
          (by positivity)
    _ ≤ 6 * κ ^ 4 * P * (P + Q) := by
        have : 0 ≤ κ ^ 4 * (P * Q) := by positivity
        nlinarith

private theorem gaf_nrm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B A' B' : H →L[ℝ] H} {κ : ℝ} (h1 : ‖A‖ ≤ κ) (h2 : ‖B‖ ≤ κ) (h3 : ‖A'‖ ≤ κ)
    (h4 : ‖B'‖ ≤ κ) (x y x' y' : H) : ‖A x - A' x'‖ ≤ κ * (‖x'‖ + ‖x‖) ∧
      ‖(A x + B y) - (A' x' + B' y')‖ ≤ κ * (‖x‖ + ‖x'‖ + (‖y'‖ + ‖y‖)) := by
  have a1 := A.le_of_opNorm_le h1 x
  have a2 := B.le_of_opNorm_le h2 y
  have a3 := A'.le_of_opNorm_le h3 x'
  have a4 := B'.le_of_opNorm_le h4 y'
  constructor
  · linarith [norm_sub_le (A x) (A' x')]
  · linarith [norm_sub_le (A x + B y) (A' x' + B' y'), norm_add_le (A x) (B y),
      norm_add_le (A' x') (B' y')]

omit [CompleteSpace V] in
private theorem gaf_detW (D : C2Domain 2) (h : H1 D.carrier V) {s r : E 2 → ℝ}
    (hs : ContDiff ℝ 1 s) (hs0 : ∀ x, 0 ≤ s x) (hs1 : ∀ x, x ∉ D.carrier → s x = 0)
    (hq : ∀ x ∈ D.carrier,
      (partialDeriv 0 D.ρ x ^ 2 + partialDeriv 1 D.ρ x ^ 2 + s x) * r x = 1)
    {T₀ T₁ S R : L2 D.carrier →L[ℝ] L2 D.carrier}
    {P₀ P₁ S' R' N : Fin 2 → L2 D.carrier →L[ℝ] L2 D.carrier}
    {N' : Fin 2 → Fin 2 → L2 D.carrier →L[ℝ] L2 D.carrier} {L₀ L₁ LS LR : V → V}
    {LN : Fin 2 → V → V} (oN : ∀ i, gaf_O h (partialDeriv i D.ρ) (N i) (N' i) (LN i))
    (oS : gaf_O h s S S' LS) (oR : gaf_O h r R R' LR)
    (o0 : gaf_O h (fun x => -partialDeriv 1 D.ρ x * r x) T₀ P₀ L₀)
    (o1 : gaf_O h (fun x => partialDeriv 0 D.ρ x * r x) T₁ P₁ L₁) {κ : ℝ} (hκ : 0 ≤ κ)
    (k0 : ‖T₀‖ ≤ κ ∧ ‖T₁‖ ≤ κ) (k2 : ∀ i, ‖P₀ i‖ ≤ κ ∧ ‖P₁ i‖ ≤ κ) (k3 : ∀ i, ‖N i‖ ≤ κ)
    (k4 : ∀ i j, ‖N' i j‖ ≤ κ) {W : Fin 2 → V} {g : L2 D.carrier}
    (hW : ∀ ζ, ∑ i, ⟪h.J (W i), h.G i ζ⟫ = -⟪g, h.J ζ⟫) :
    |⟪h.G 0 (W 0), h.G 1 (W 1)⟫ - ⟪h.G 1 (W 0), h.G 0 (W 1)⟫| ≤
      6 * κ ^ 4 * (‖h.J (W 0)‖ + ‖h.J (W 1)‖) * (‖h.J (W 0)‖ + ‖h.J (W 1)‖ +
        (‖h.G 0 (W 0)‖ + ‖h.G 1 (W 0)‖ + ‖h.G 0 (W 1)‖ + ‖h.G 1 (W 1)‖)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = LN 0 (W 0) + LN 1 (W 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = LN 0 (W 1) - LN 1 (W 0) := ⟨_, rfl⟩
  obtain ⟨hZ, d0, d1⟩ := gaf_partW D h hs hs0 hs1 hq oN oS oR o0 o1 hW ha hb
  have m1 : ‖h.J b‖ ≤ κ * (‖h.J (W 0)‖ + ‖h.J (W 1)‖) := by
    have e : h.J b = N 0 (h.J (W 1)) - N 1 (h.J (W 0)) := by
      rw [hb]
      exact (h.J.map_sub _ _).trans (congrArg₂ _ ((oN 0).j _) ((oN 1).j _))
    rw [e]
    exact (gaf_nrm (k3 0) (k3 0) (k3 1) (k3 1) _ 0 _ 0).1
  have m2 : ∀ j, ‖h.G j b‖ ≤ κ * (‖h.G j (W 1)‖ + ‖h.G j (W 0)‖ +
      (‖h.J (W 0)‖ + ‖h.J (W 1)‖)) := by
    intro j
    have e : h.G j b = (N 0 (h.G j (W 1)) + N' 0 j (h.J (W 1))) -
        (N 1 (h.G j (W 0)) + N' 1 j (h.J (W 0))) := by
      rw [hb]
      exact ((h.G j).map_sub _ _).trans (congrArg₂ _ ((oN 0).g _ _) ((oN 1).g _ _))
    rw [e]
    exact (gaf_nrm (k3 0) (k4 0 j) (k3 1) (k4 1 j) _ _ _ _).2
  have key := gaf_bil k0.1 k0.2 (k2 0).1 (k2 1).1 (k2 0).2 (k2 1).2 (b := h.J b)
    (gaf_swap o0.a o1.a (h.G 0 b) (h.G 1 b))
  rw [gaf_split (hZ 0) (hZ 1) d0 d1, o0.g, o0.g, o1.g, o1.g]
  refine key.trans (gaf_num hκ (by positivity) (by positivity) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) m1 ?_)
  have m3 := m2 0
  have m4 := m2 1
  linarith

omit [CompleteSpace V] in
/-- The null Lagrangian of a field that is tangential on the boundary is of lower order. -/
private theorem gaf_det (D : C2Domain 2) (hΩ : IsBoundedC3Domain D.carrier) (h : H1 D.carrier V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Fin 2 → V) (g : L2 D.carrier),
      (∀ ζ, ∑ i, ⟪h.J (W i), h.G i ζ⟫ = -⟪g, h.J ζ⟫) →
      |⟪h.G 0 (W 0), h.G 1 (W 1)⟫ - ⟪h.G 1 (W 0), h.G 0 (W 1)⟫| ≤
        C * (‖h.J (W 0)‖ + ‖h.J (W 1)‖) * (‖h.J (W 0)‖ + ‖h.J (W 1)‖ +
          (‖h.G 0 (W 0)‖ + ‖h.G 1 (W 0)‖ + ‖h.G 0 (W 1)‖ + ‖h.G 1 (W 1)‖)) := by
  obtain ⟨s, r, hs, hr, hs0, hs1, hq⟩ := gaf_fun D
  have hn : ∀ i, ContDiff ℝ 1 (partialDeriv i D.ρ) := fun i => gmt_c1 D _
  choose N N' LN oN using fun i => gaf_O_ex D hΩ h (hn i)
  obtain ⟨S, S', LS, oS⟩ := gaf_O_ex D hΩ h hs
  obtain ⟨R, R', LR, oR⟩ := gaf_O_ex D hΩ h hr
  obtain ⟨T₀, P₀, L₀, o0⟩ := gaf_O_ex D hΩ h ((hn 1).neg.mul hr)
  obtain ⟨T₁, P₁, L₁, o1⟩ := gaf_O_ex D hΩ h ((hn 0).mul hr)
  obtain ⟨κ, hκ, k0, k2, k3, k4⟩ := gaf_sup T₀ T₁ P₀ P₁ N N'
  exact ⟨6 * κ ^ 4, by positivity, fun W g hW =>
    gaf_detW D h hs hs0 hs1 hq oN oS oR o0 o1 hκ k0 k2 k3 k4 hW⟩

private theorem gaf_num2 {C γ κ j₀ j₁ a b c d t : ℝ} (hC0 : 0 ≤ C) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    (h1 : -(C * (j₀ + j₁) * (j₀ + j₁ + (a + b + c + d))) ≤ t)
    (h2 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = γ + κ - 2 * t) :
    a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2) ≤
      (2 + 8 * C + 128 * C ^ 2) * (γ + κ + (j₀ ^ 2 + j₁ ^ 2)) := by
  have q1 : 2 * (C * (j₀ + j₁) * (a + b + c + d)) ≤
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 + 16 * C ^ 2 * (j₀ ^ 2 + j₁ ^ 2) := by
    have x1 : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
        sq_nonneg (b - d), sq_nonneg (c - d)]
    have x2 : (j₀ + j₁) ^ 2 ≤ 2 * (j₀ ^ 2 + j₁ ^ 2) := by nlinarith [sq_nonneg (j₀ - j₁)]
    have x3 : C ^ 2 * (j₀ + j₁) ^ 2 ≤ C ^ 2 * (2 * (j₀ ^ 2 + j₁ ^ 2)) :=
      mul_le_mul_of_nonneg_left x2 (sq_nonneg C)
    nlinarith [sq_nonneg ((a + b + c + d) - 8 * (C * (j₀ + j₁)))]
  have q2 : C * (j₀ + j₁) * (j₀ + j₁) ≤ C * (2 * (j₀ ^ 2 + j₁ ^ 2)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (j₀ - j₁)]) hC0
  have q3 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤
      2 * (γ + κ) + (8 * C + 32 * C ^ 2) * (j₀ ^ 2 + j₁ ^ 2) := by
    linarith
  have q4 : 0 ≤ (8 * C + 128 * C ^ 2) * (γ + κ) := by positivity
  have q5 : 0 ≤ (2 + 96 * C ^ 2) * (j₀ ^ 2 + j₁ ^ 2) := by positivity
  linarith

omit [CompleteSpace V] in
/-- Tangential derivatives have mean zero. -/
private theorem tang (h : H1 Ω V) (D : C2Domain 2) (hD : D.carrier = Ω) (u v : V) (i k : Fin 2) :
    ∫ x in Ω, (partialDeriv i D.ρ x * (h.J u x * h.G k v x + h.J v x * h.G k u x) -
      partialDeriv k D.ρ x * (h.J u x * h.G i v x + h.J v x * h.G i u x)) = 0 := by
  subst hD
  have hn : ∀ i, Continuous (partialDeriv i D.ρ) := fun i => (gmt_c1 D _).continuous
  obtain ⟨A, hA⟩ := gaf_M D (hn i)
  obtain ⟨B, hB⟩ := gaf_M D (hn k)
  have h1 := gaf_tang D h i k hA hB u v
  have hi : ∀ a b c d : L2 D.carrier, Integrable (fun x => a x * b x + c x * d x)
    (volume.restrict D.carrier) := fun a b c d =>
      ((Lp.memLp a).integrable_mul (Lp.memLp b)).add ((Lp.memLp c).integrable_mul (Lp.memLp d))
  have e2 : ∀ a b c d : L2 D.carrier, ⟪a, b⟫ + ⟪c, d⟫ =
      ∫ x in D.carrier, (a x * b x + c x * d x) := fun a b c d => by
    rw [inner_toFun (ae_eq_refl a) (ae_eq_refl b), inner_toFun (ae_eq_refl c) (ae_eq_refl d)]
    exact (integral_add ((Lp.memLp a).integrable_mul (Lp.memLp b))
      ((Lp.memLp c).integrable_mul (Lp.memLp d))).symm
  rw [e2 (A (h.J u)) (h.G k v) (A (h.J v)) (h.G k u), e2 (B (h.J u)) (h.G i v) (B (h.J v))
    (h.G i u), ← sub_eq_zero] at h1
  refine Eq.trans ?_ ((integral_sub (hi _ _ _ _) (hi _ _ _ _)).trans h1)
  refine integral_congr_ae ?_
  filter_upwards [hA (h.J u), hA (h.J v), hB (h.J u), hB (h.J v)] with x a1 a2 a3 a4
  rw [a1, a2, a3, a4]
  ring

omit [CompleteSpace V] in
/-- The div-curl estimate for fields that are tangential on the boundary. -/
private theorem gaffney (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (W : Fin 2 → V) (g : L2 Ω), (∀ ζ, ∑ i, ⟪h.J (W i), h.G i ζ⟫ = -⟪g, h.J ζ⟫) →
      ∑ i, ∑ j, ‖h.G j (W i)‖ ^ 2 ≤
        C * (‖g‖ ^ 2 + ‖h.G 0 (W 1) - h.G 1 (W 0)‖ ^ 2 + ∑ i, ‖h.J (W i)‖ ^ 2) := by
  obtain ⟨D, hD, -⟩ := exists_C2Domain hΩ
  subst hD
  obtain ⟨C, hC0, hC⟩ := gaf_det D hΩ h
  refine ⟨2 + 8 * C + 128 * C ^ 2, by positivity, fun W g hW => ?_⟩
  have h1 := hC W g hW
  have h2 := gaf_div D.isOpen h hW
  have h3 := norm_add_sq_real (h.G 0 (W 0)) (h.G 1 (W 1))
  have h4 := norm_sub_sq_real (h.G 0 (W 1)) (h.G 1 (W 0))
  have h5 := real_inner_comm (h.G 0 (W 1)) (h.G 1 (W 0))
  rw [h2] at h3
  have h6 := (abs_le.1 h1).1
  simp only [Fin.sum_univ_two]
  refine gaf_num2 hC0 (sq_nonneg _) (sq_nonneg _) h6 ?_
  linarith

end

/-! ### The Neumann problem in divergence form -/

section

variable [CompleteSpace V]

private theorem hdv_int {f : E 2 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin 2) :
    Integrable fun x => partialDeriv i f x :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ _)

private theorem hdv_zero {f : E 2 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin 2) :
    ∫ x, partialDeriv i f x = 0 := by
  have h1 : Integrable fun x => fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) :=
    hdv_int hf hc i
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E 2)))
    (f := fun _ => (1 : ℝ)) (g := f) (v := EuclideanSpace.single i (1 : ℝ)) (by simp)
    (by simpa using h1) (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa [partialDeriv] using this

private theorem hdv_pd_mul {f g : E 2 → ℝ} {x : E 2} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    partialDeriv i (fun y => f y * g y) x =
      f x * partialDeriv i g x + g x * partialDeriv i f x := by
  simp only [partialDeriv]
  rw [fderiv_fun_mul hf hg]
  simp

/-- The function `t ↦ t φ'(t)` of the smooth transition `φ` is bounded and vanishes outside
`(0, 1]`. -/
private theorem hdv_trans : (∃ C : ℝ, ∀ t, |t * deriv Real.smoothTransition t| ≤ C) ∧
    (∀ t ≤ 0, t * deriv Real.smoothTransition t = 0) ∧
    ∀ t, 1 < t → t * deriv Real.smoothTransition t = 0 := by
  have h0 : ∀ t ≤ 0, t * deriv Real.smoothTransition t = 0 := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [this.deriv_eq, deriv_const, mul_zero]
    · rw [ht, zero_mul]
  have h1 : ∀ t, 1 < t → t * deriv Real.smoothTransition t = 0 := by
    intro t ht
    have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
    rw [this.deriv_eq, deriv_const, mul_zero]
  refine ⟨?_, h0, h1⟩
  have hc : Continuous fun t => t * deriv Real.smoothTransition t :=
    continuous_id.mul ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨C, fun t => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  rcases le_total t 0 with ht | ht
  · rw [h0 t ht, abs_zero]; exact hC0
  · rcases le_or_gt t 1 with ht1 | ht1
    · exact hC t ⟨ht, ht1⟩
    · rw [h1 t ht1, abs_zero]; exact hC0

/-- The divergence of a field whose normal component is divisible by the defining function has
mean zero. -/
private theorem hdv_flux (D : C2Domain 2) {Z : Fin 2 → E 2 → ℝ} (hZ : ∀ i, ContDiff ℝ 1 (Z i))
    (hZc : ∀ i, HasCompactSupport (Z i)) {e : E 2 → ℝ} (he : Continuous e)
    (hec : HasCompactSupport e)
    (hN : ∀ x, ∑ i, Z i x * partialDeriv i D.ρ x = D.ρ x * e x) :
    ∫ x in D.carrier, ∑ i, partialDeriv i (Z i) x = 0 := by
  let T : E 2 → ℝ := fun x => ∑ i, partialDeriv i (Z i) x
  have hρ1 : ContDiff ℝ 1 D.ρ := D.contDiff_ρ.of_le (by norm_num)
  have hTi : Integrable T := integrable_finsetSum _ fun i _ => hdv_int (hZ i) (hZc i) i
  let χ : ℕ → E 2 → ℝ := fun n x => Real.smoothTransition (-(n : ℝ) * D.ρ x)
  have hχ : ∀ n, ContDiff ℝ 1 (χ n) := fun n =>
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hρ1)
  have hdχ : ∀ n i x, partialDeriv i (χ n) x =
      deriv Real.smoothTransition (-(n : ℝ) * D.ρ x) * (-(n : ℝ) * partialDeriv i D.ρ x) := by
    intro n i x
    have h2 : HasFDerivAt (fun x => -(n : ℝ) * D.ρ x) (-(n : ℝ) • fderiv ℝ D.ρ x) x :=
      (hρ1.differentiable one_ne_zero x).hasFDerivAt.const_mul _
    have h1 : HasFDerivAt (χ n) (deriv Real.smoothTransition (-(n : ℝ) * D.ρ x) •
        (-(n : ℝ) • fderiv ℝ D.ρ x)) x :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        _).hasDerivAt.comp_hasFDerivAt x h2
    simp only [partialDeriv]
    rw [h1.fderiv]
    simp
  let R : ℕ → E 2 → ℝ := fun n x =>
    (-(n : ℝ) * D.ρ x) * deriv Real.smoothTransition (-(n : ℝ) * D.ρ x) * e x
  obtain ⟨⟨C, hC⟩, hR0, hR1⟩ := hdv_trans
  have hdc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hRc : ∀ n, Continuous (R n) := fun n => by
    have h1 : Continuous fun x => -(n : ℝ) * D.ρ x := continuous_const.mul hρ1.continuous
    exact (h1.mul (hdc.comp h1)).mul he
  have hzero : ∀ n, ∫ x, (χ n x * T x + R n x) = 0 := by
    intro n
    have h1 : ∀ i, ContDiff ℝ 1 fun x => χ n x * Z i x := fun i => (hχ n).mul (hZ i)
    have h2 : ∀ i, HasCompactSupport fun x => χ n x * Z i x := fun i => (hZc i).mul_left
    have h3 : ∫ x, ∑ i, partialDeriv i (fun x => χ n x * Z i x) x = 0 := by
      rw [integral_finsetSum _ fun i _ => hdv_int (h1 i) (h2 i) i]
      exact Finset.sum_eq_zero fun i _ => hdv_zero (h1 i) (h2 i) i
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h4 : ∀ i, partialDeriv i (fun x => χ n x * Z i x) x =
        χ n x * partialDeriv i (Z i) x + Z i x * partialDeriv i (χ n) x := fun i =>
      hdv_pd_mul ((hχ n).differentiable one_ne_zero x) ((hZ i).differentiable one_ne_zero x) i
    have h5 := hN x
    simp only [Fin.sum_univ_two] at h5
    simp only [h4, hdχ, Fin.sum_univ_two, T, R]
    linear_combination (deriv Real.smoothTransition (-(n : ℝ) * D.ρ x) * (n : ℝ)) * h5
  have hlim : Tendsto (fun n => ∫ x, (χ n x * T x + R n x)) atTop
      (𝓝 (∫ x, D.carrier.indicator T x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖T x‖ + C * ‖e x‖)
      (fun n => (((hχ n).continuous.aestronglyMeasurable).mul hTi.aestronglyMeasurable).add
        (hRc n).aestronglyMeasurable)
      (hTi.norm.add ((he.integrable_of_hasCompactSupport hec).norm.const_mul C))
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      · simp only [R]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · by_cases hx : x ∈ D.carrier
      · rw [indicator_of_mem hx]
        have hneg : D.ρ x < 0 := by rw [D.carrier_eq] at hx; exact hx
        obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / -D.ρ x)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop n₀] with n hn
        have h1 : 1 < -(n : ℝ) * D.ρ x := by
          have h2 : 1 / -D.ρ x < n := hn₀.trans_le (by exact_mod_cast hn)
          rw [div_lt_iff₀ (by linarith)] at h2
          linarith
        simp only [R, χ]
        rw [Real.smoothTransition.one_of_one_le h1.le, hR1 _ h1, one_mul, zero_mul, add_zero]
      · rw [indicator_of_notMem hx]
        have hnn : 0 ≤ D.ρ x := by
          rw [D.carrier_eq] at hx
          exact not_lt.1 hx
        refine tendsto_const_nhds.congr fun n => ?_
        have h1 : -(n : ℝ) * D.ρ x ≤ 0 := by
          have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hnn
          linarith
        simp only [R, χ]
        rw [Real.smoothTransition.zero_of_nonpos h1, hR0 _ h1, zero_mul, zero_mul, add_zero]
  simp only [hzero] at hlim
  rw [integral_indicator D.isOpen.measurableSet] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

private theorem hdv_pd_c {m n : WithTop ℕ∞} {f : E 2 → ℝ} (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n)
    (i : Fin 2) : ContDiff ℝ m (partialDeriv i f) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

private theorem hdv_pd_supp {f : E 2 → ℝ} (hc : HasCompactSupport f) (i : Fin 2) :
    HasCompactSupport (partialDeriv i f) := hc.fderiv_apply ℝ _

/-- A lift of the normal component of a smooth field `B`. -/
private theorem hdv_lift (D : C2Domain 2) (hD : ContDiff ℝ 3 D.ρ) {B : Fin 2 → E 2 → ℝ}
    (hB : ∀ i, IsTestFunctionOn univ (B i)) :
    ∃ ψ e : E 2 → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ Continuous e ∧
      ∀ x, ∑ i, (B i x - partialDeriv i ψ x) * partialDeriv i D.ρ x = D.ρ x * e x := by
  have hN : ∀ i, ContDiff ℝ 2 (partialDeriv i D.ρ) := fun i =>
    hdv_pd_c hD (by norm_num) i
  have hρ2 : ContDiff ℝ 2 D.ρ := D.contDiff_ρ
  have hB2 : ∀ i, ContDiff ℝ 2 (B i) := fun i => by
    exact_mod_cast contDiff_infty.1 (hB i).1 2
  let s : E 2 → ℝ := fun x => partialDeriv 0 D.ρ x ^ 2 + partialDeriv 1 D.ρ x ^ 2 + D.ρ x ^ 2
  have hs : ContDiff ℝ 2 s := (((hN 0).pow 2).add ((hN 1).pow 2)).add (hρ2.pow 2)
  have hs0 : ∀ x, s x ≠ 0 := by
    intro x hx
    have h1 : partialDeriv 0 D.ρ x ^ 2 + partialDeriv 1 D.ρ x ^ 2 + D.ρ x ^ 2 = 0 := hx
    have h2 : D.ρ x = 0 := by
      nlinarith [sq_nonneg (partialDeriv 0 D.ρ x), sq_nonneg (partialDeriv 1 D.ρ x),
        sq_nonneg (D.ρ x)]
    have h3 : partialDeriv 0 D.ρ x = 0 := by
      nlinarith [sq_nonneg (partialDeriv 0 D.ρ x), sq_nonneg (partialDeriv 1 D.ρ x),
        sq_nonneg (D.ρ x)]
    have h4 : partialDeriv 1 D.ρ x = 0 := by
      nlinarith [sq_nonneg (partialDeriv 0 D.ρ x), sq_nonneg (partialDeriv 1 D.ρ x),
        sq_nonneg (D.ρ x)]
    refine D.fderiv_ne_zero x h2 ?_
    ext v
    have h5 : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext j; fin_cases j <;> simp
    have h6 : fderiv ℝ D.ρ x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := h3
    have h7 : fderiv ℝ D.ρ x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := h4
    rw [h5, map_add, map_smul, map_smul, h6, h7]
    simp
  let a : E 2 → ℝ := fun x =>
    (B 0 x * partialDeriv 0 D.ρ x + B 1 x * partialDeriv 1 D.ρ x) * (s x)⁻¹
  have ha : ContDiff ℝ 2 a :=
    (((hB2 0).mul (hN 0)).add ((hB2 1).mul (hN 1))).mul (hs.inv hs0)
  have hac : HasCompactSupport a :=
    ((hB 0).2.1.mul_right.add (hB 1).2.1.mul_right).mul_right
  refine ⟨fun x => D.ρ x * a x, fun x => D.ρ x * a x - (partialDeriv 0 a x *
    partialDeriv 0 D.ρ x + partialDeriv 1 a x * partialDeriv 1 D.ρ x), hρ2.mul ha, hac.mul_left,
    ?_, fun x => ?_⟩
  · have h1 : ∀ i, Continuous (partialDeriv i a) := fun i =>
      (hdv_pd_c (m := 1) ha (by norm_num) i).continuous
    exact (hρ2.continuous.mul ha.continuous).sub (((h1 0).mul (hN 0).continuous).add
      ((h1 1).mul (hN 1).continuous))
  · have h1 : ∀ i, partialDeriv i (fun x => D.ρ x * a x) x =
        D.ρ x * partialDeriv i a x + a x * partialDeriv i D.ρ x := fun i =>
      hdv_pd_mul (hρ2.differentiable two_ne_zero x) (ha.differentiable two_ne_zero x) i
    have h2 : a x * s x = B 0 x * partialDeriv 0 D.ρ x + B 1 x * partialDeriv 1 D.ρ x := by
      simp only [a]
      rw [mul_assoc, inv_mul_cancel₀ (hs0 x), mul_one]
    simp only [s] at h2
    simp only [Fin.sum_univ_two, h1]
    linear_combination -h2

omit [CompleteSpace V] in
/-- A `C¹` function with compact support is an element of `H¹(Ω)`. -/
private theorem hdv_c1 (h : H1 Ω V) {f : E 2 → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) : ∃ v, h.J v =ᵐ[volume.restrict Ω] f ∧
      ∀ i, h.G i v =ᵐ[volume.restrict Ω] partialDeriv i f := by
  have h1 : ∀ i, Continuous (partialDeriv i f) := fun i =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine h.full f (fun i => partialDeriv i f)
    ((hf.continuous.memLp_of_hasCompactSupport hc).restrict _)
    (fun i => ((h1 i).memLp_of_hasCompactSupport (hdv_pd_supp hc i)).restrict _) ?_
  intro i φ hφ
  have h₁ : (∫ x in Ω, f x * partialDeriv i φ x) = ∫ x, f x * partialDeriv i φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
        fun h => hx (hφ.2.2 (tsupport_fderiv_subset ℝ h))
      simp [partialDeriv, this]
  have h₂ : (∫ x in Ω, partialDeriv i f x * φ x) = ∫ x, partialDeriv i f x * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]
  rw [h₁, h₂]
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast le_top)
  have h2 : Continuous (partialDeriv i φ) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((h1 i).mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    ((hf.continuous.mul h2).integrable_of_hasCompactSupport hc.mul_right)
    ((hf.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => (hf.differentiable one_ne_zero) x)
    (fun x _ => (hφ1.differentiable one_ne_zero) x)

/-- Second derivatives in the smooth case, without a bound. -/
private theorem hdv_smooth (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {w : V} {B : Fin 2 → V}
    {η : Fin 2 → E 2 → ℝ} (hη : ∀ i, IsTestFunctionOn univ (η i))
    (hB : ∀ i, h.J (B i) =ᵐ[volume.restrict Ω] η i) {F : L2 Ω}
    (hw : ∀ ζ, ∑ i, ⟪h.G i w - h.J (B i), h.G i ζ⟫ = ⟪F, h.J ζ⟫) :
    ∃ g : Fin 2 → V, Reg2 h w g := by
  obtain ⟨D, hD, hρ⟩ := exists_C2Domain hΩ
  obtain ⟨ψ, e, hψ, hψc, he, hψe⟩ := hdv_lift D hρ hη
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hdψ : ∀ i, ContDiff ℝ 1 (partialDeriv i ψ) := fun i =>
    hdv_pd_c hψ (by norm_num) i
  obtain ⟨P, hP, hPG⟩ := hdv_c1 h hψ1 hψc
  choose q hq hqG using fun i => hdv_c1 h (hdψ i) (hdv_pd_supp hψc i)
  have hη1 : ∀ i, ContDiff ℝ 1 (η i) := fun i => (hη i).1.of_le (by exact_mod_cast le_top)
  let Y : Fin 2 → E 2 → ℝ := fun i x => η i x - partialDeriv i ψ x
  have hY : ∀ i, ContDiff ℝ 1 (Y i) := fun i => (hη1 i).sub (hdψ i)
  have hYc : ∀ i, HasCompactSupport (Y i) := fun i =>
    (hη i).2.1.sub (hdv_pd_supp hψc i)
  choose y hy hyG using fun i => hdv_c1 h (hY i) (hYc i)
  have hqP : ∀ i, h.J (q i) = h.G i P := fun i => Lp.ext ((hq i).trans (hPG i).symm)
  have hyq : ∀ i, h.J (y i) = h.J (B i) - h.J (q i) := fun i => by
    refine Lp.ext ((hy i).trans ?_)
    filter_upwards [Lp.coeFn_sub (h.J (B i)) (h.J (q i)), hB i, hq i] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hdiv : ∀ ζ, ∑ i, ⟪h.J (y i), h.G i ζ⟫ = -⟪∑ i, h.G i (y i), h.J ζ⟫ := by
    intro ζ
    refine h.dense.induction (P := fun ζ => ∑ i, ⟪h.J (y i), h.G i ζ⟫ =
      -⟪∑ i, h.G i (y i), h.J ζ⟫) ?_ (isClosed_eq (by fun_prop) (by fun_prop)) ζ
    rintro z ⟨ξ, hξ, hz, hzG, -⟩
    have hξ1 : ContDiff ℝ 1 ξ := hξ.1.of_le (by exact_mod_cast le_top)
    have h1 := hdv_flux D (Z := fun i x => Y i x * ξ x) (e := fun x => e x * ξ x)
      (fun i => (hY i).mul hξ1) (fun i => hξ.2.1.mul_left) (he.mul hξ1.continuous)
      hξ.2.1.mul_left (fun x => by
        have := hψe x
        simp only [Fin.sum_univ_two, Y] at this ⊢
        linear_combination ξ x * this)
    rw [hD] at h1
    have h2 : ∀ i x, partialDeriv i (fun x => Y i x * ξ x) x =
        Y i x * partialDeriv i ξ x + partialDeriv i (Y i) x * ξ x := fun i x => by
      rw [hdv_pd_mul ((hY i).differentiable one_ne_zero x) (hξ1.differentiable one_ne_zero x)]
      ring
    have hcp : ∀ (i : Fin 2) {f : E 2 → ℝ}, ContDiff ℝ 1 f → Continuous (partialDeriv i f) :=
      fun i f hf => (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have i1 : ∀ i, Integrable (fun x => Y i x * partialDeriv i ξ x) (volume.restrict Ω) :=
      fun i => (((hY i).continuous.mul (hcp i hξ1)).integrable_of_hasCompactSupport
        (hYc i).mul_right).restrict
    have i2 : ∀ i, Integrable (fun x => partialDeriv i (Y i) x * ξ x) (volume.restrict Ω) :=
      fun i => (((hcp i (hY i)).mul hξ1.continuous).integrable_of_hasCompactSupport
        hξ.2.1.mul_left).restrict
    simp only [h2] at h1
    have h3 : ∑ i, ((∫ x in Ω, Y i x * partialDeriv i ξ x) +
        ∫ x in Ω, partialDeriv i (Y i) x * ξ x) = 0 := by
      rw [← h1]
      exact (Finset.sum_congr rfl fun i _ => (integral_add (i1 i) (i2 i)).symm).trans
        (integral_finsetSum Finset.univ (f := fun i x => Y i x * partialDeriv i ξ x +
          partialDeriv i (Y i) x * ξ x) fun i _ => (i1 i).add (i2 i)).symm
    rw [Finset.sum_add_distrib] at h3
    rw [sum_inner, eq_neg_iff_add_eq_zero, ← h3]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => inner_toFun (hy i) (hzG i)
    · exact Finset.sum_congr rfl fun i _ => inner_toFun (hyG i i) hz
  obtain ⟨C, -, hC⟩ := h2_reg hΩ h
  obtain ⟨g, hg, -⟩ := hC (w - P) (F - ∑ i, h.G i (y i)) (by
    intro ζ
    have h5 : ⟪F - ∑ i, h.G i (y i), h.J ζ⟫ =
        ∑ i, ⟪h.G i w - h.J (B i), h.G i ζ⟫ + ∑ i, ⟪h.J (y i), h.G i ζ⟫ := by
      rw [inner_sub_left, hw ζ, hdiv ζ, sub_eq_add_neg]
    rw [h5, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_add_left, hyq, hqP, map_sub]
    congr 1
    abel)
  refine ⟨fun i => g i + q i, fun i => ?_⟩
  rw [map_add, hg i, hqP, map_sub, sub_add_cancel]

end

section

variable [CompleteSpace V]

private theorem hdv_comm {φ : E 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : Fin 2) (x : E 2) :
    partialDeriv i (partialDeriv j φ) x = partialDeriv j (partialDeriv i φ) x := by
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.1 hφ 2
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h2 : ∀ a b : E 2, fderiv ℝ (fun x => fderiv ℝ φ x a) x b =
      fderiv ℝ (fderiv ℝ φ) x b a := by
    intro a b
    rw [fderiv_clm_apply h1 (differentiableAt_const a)]
    simp
  have h3 := (hφ2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  change fderiv ℝ (fun x => fderiv ℝ φ x _) x _ = fderiv ℝ (fun x => fderiv ℝ φ x _) x _
  rw [h2, h2, h3]

private theorem hdv_pd_test {U : Set (E 2)} {φ : E 2 → ℝ} (hφ : IsTestFunctionOn U φ) (i : Fin 2) :
    IsTestFunctionOn U (partialDeriv i φ) := by
  exact ⟨(hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hφ.2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans hφ.2.2⟩

omit [CompleteSpace V] in
/-- Second derivatives commute. -/
private theorem hdv_sym (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {w : V} {g : Fin 2 → V}
    (hg : Reg2 h w g) : h.G 0 (g 1) = h.G 1 (g 0) := by
  obtain ⟨hf1, -, hO, -⟩ := finite_measures hΩ
  have key : ∀ φ, IsTestFunctionOn Ω φ → ∀ i j,
      ∫ x in Ω, h.G i (g j) x * φ x = ∫ x in Ω, h.J w x * partialDeriv j (partialDeriv i φ) x := by
    intro φ hφ i j
    have h1 := h.weak (g j) i φ hφ
    have h2 := h.weak w j _ (hdv_pd_test hφ i)
    rw [hg j] at h1
    linarith
  refine Lp.ext ?_
  have h1 : ∀ᵐ x, x ∈ Ω → (h.G 0 (g 1) - h.G 1 (g 0) : L2 Ω) x = 0 := by
    refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) ?_ ?_
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp _).locallyIntegrable (by norm_num))
    · intro φ hφ hφc hφs
      have h2 : IsTestFunctionOn Ω φ := ⟨hφ, hφc, hφs⟩
      have h3 := key φ h2 0 1
      have h4 := key φ h2 1 0
      have h5 : MemLp φ 2 (volume.restrict Ω) :=
        (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
      have h6 : ∫ x in Ω, φ x • (h.G 0 (g 1) - h.G 1 (g 0) : L2 Ω) x = 0 := by
        have h7 : (fun x => φ x • (h.G 0 (g 1) - h.G 1 (g 0) : L2 Ω) x) =ᵐ[volume.restrict Ω]
            fun x => h.G 0 (g 1) x * φ x - h.G 1 (g 0) x * φ x := by
          filter_upwards [Lp.coeFn_sub (h.G 0 (g 1)) (h.G 1 (g 0))] with x hx
          rw [hx, Pi.sub_apply, smul_eq_mul]; ring
        have h8 : ∀ f : L2 Ω, Integrable (fun x => f x * φ x) (volume.restrict Ω) :=
          fun f => (Lp.memLp f).integrable_mul h5
        rw [integral_congr_ae h7, integral_sub (h8 _) (h8 _), h3, h4]
        simp only [hdv_comm hφ 1 0, sub_self]
      rw [← h6, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφs h), zero_smul]
  filter_upwards [(ae_restrict_iff' hO.measurableSet).2 h1,
    Lp.coeFn_sub (h.G 0 (g 1)) (h.G 1 (g 0))] with x h2 h3
  rw [h3, Pi.sub_apply] at h2
  linarith

/-- The second derivatives and their bound for smooth `B`. -/
private theorem hdv_bound (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : V) (B : Fin 2 → V) (η : Fin 2 → E 2 → ℝ) (F : L2 Ω),
      (∀ i, IsTestFunctionOn univ (η i)) → (∀ i, h.J (B i) =ᵐ[volume.restrict Ω] η i) →
      (∀ ζ, ∑ i, ⟪h.G i w - h.J (B i), h.G i ζ⟫ = ⟪F, h.J ζ⟫) →
      ∃ g : Fin 2 → V, Reg2 h w g ∧ ∀ i, ‖g i‖ ≤ C * (‖F‖ + ∑ j, ‖B j‖ + ‖w‖) := by
  obtain ⟨C, hC0, hC⟩ := gaffney hΩ h
  refine ⟨√(1 + 4 * C) + 1, by positivity, fun w B η F hη hB hw => ?_⟩
  obtain ⟨g, hg⟩ := hdv_smooth hΩ h hη hB hw
  refine ⟨g, hg, fun i => ?_⟩
  set R := ‖F‖ + ∑ j, ‖B j‖ + ‖w‖ with hR
  have hBs : ∀ j, ‖B j‖ ≤ ∑ j, ‖B j‖ := fun j =>
    Finset.single_le_sum (f := fun j => ‖B j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hS0 : 0 ≤ ∑ j, ‖B j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR0 : 0 ≤ R := by positivity
  have h1 := hC (fun i => g i - B i) (-F) fun ζ => by
    rw [inner_neg_left, neg_neg, ← hw ζ]
    simp only [map_sub, hg _]
  have h2 : ‖-F‖ ≤ R := by
    rw [norm_neg]; linarith [norm_nonneg w]
  have h3 : ‖h.G 0 (g 1 - B 1) - h.G 1 (g 0 - B 0)‖ ≤ R := by
    have h4 : h.G 0 (g 1 - B 1) - h.G 1 (g 0 - B 0) = h.G 1 (B 0) - h.G 0 (B 1) := by
      rw [map_sub, map_sub, hdv_sym hΩ h hg]; abel
    rw [h4]
    refine (norm_sub_le _ _).trans ?_
    have h5 := (end_le h (B 0)).2 1
    have h6 := (end_le h (B 1)).2 0
    rw [Fin.sum_univ_two] at hR
    linarith [norm_nonneg w, norm_nonneg F]
  have h4 : ∀ j, ‖h.J (g j - B j)‖ ≤ R := fun j => by
    rw [map_sub, hg j]
    refine (norm_sub_le _ _).trans ?_
    linarith [(end_le h w).2 j, (end_le h (B j)).1, hBs j, norm_nonneg F]
  have h5 : ∑ i, ∑ j, ‖h.G j (g i - B i)‖ ^ 2 ≤ C * (4 * R ^ 2) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [Fin.sum_univ_two]
    have e1 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have e2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have e3 := pow_le_pow_left₀ (norm_nonneg _) (h4 0) 2
    have e4 := pow_le_pow_left₀ (norm_nonneg _) (h4 1) 2
    linarith
  have h6 : ‖g i - B i‖ ^ 2 ≤ (√(1 + 4 * C) * R) ^ 2 := by
    rw [enl_norm h, mul_pow, Real.sq_sqrt (by positivity)]
    have e1 := pow_le_pow_left₀ (norm_nonneg _) (h4 i) 2
    have e2 : ∑ j, ‖h.G j (g i - B i)‖ ^ 2 ≤ ∑ i, ∑ j, ‖h.G j (g i - B i)‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ∑ j, ‖h.G j (g i - B i)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  have h7 : ‖g i - B i‖ ≤ √(1 + 4 * C) * R :=
    (abs_le_of_sq_le_sq' h6 (by positivity)).2
  have h8 : ‖g i‖ ≤ ‖g i - B i‖ + ‖B i‖ := by
    simpa using norm_add_le (g i - B i) (B i)
  have h9 := hBs i
  linarith [norm_nonneg F, norm_nonneg w]

/-- `H²` regularity for the Neumann problem `-div (∇w - B) = F`, `(∇w - B) · ν = 0`. -/
private theorem h2_div (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : V) (B : Fin 2 → V) (F : L2 Ω),
      (∀ ζ, ∑ i, ⟪h.G i w - h.J (B i), h.G i ζ⟫ = ⟪F, h.J ζ⟫) →
      ∃ g : Fin 2 → V, Reg2 h w g ∧ ∀ i, ‖g i‖ ≤ C * (‖F‖ + ∑ j, ‖B j‖ + ‖w‖) := by
  obtain ⟨C, hC0, hC⟩ := hdv_bound hΩ h
  refine ⟨C, hC0, fun w B F hw => ?_⟩
  have hseq : ∀ i, ∃ b : ℕ → V, (∀ k, ∃ η : E 2 → ℝ, IsTestFunctionOn univ η ∧
      h.J (b k) =ᵐ[volume.restrict Ω] η) ∧ Tendsto b atTop (𝓝 (B i)) := by
    intro i
    obtain ⟨b, hb, hb'⟩ := mem_closure_iff_seq_limit.1 (h.dense (B i))
    exact ⟨b, fun k => ⟨(hb k).choose, (hb k).choose_spec.1, (hb k).choose_spec.2.1⟩, hb'⟩
  choose b hbt hb using hseq
  choose η hη hbη using hbt
  let S : (Fin 2 → V) → V := fun b =>
    ∑ i, (h.G i).adjoint (h.J (b i)) + h.J.adjoint (F + h.J w)
  have hS : ∀ b ζ, ⟪S b, ζ⟫ = ∑ i, ⟪h.J (b i), h.G i ζ⟫ + ⟪F + h.J w, h.J ζ⟫ := by
    intro b ζ
    simp only [S, inner_add_left, sum_inner, ContinuousLinearMap.adjoint_inner_left]
  have hSw : S B = w := by
    refine ext_inner_right ℝ fun ζ => ?_
    rw [hS, inner_add_left, ← hw ζ, h.inner_eq w ζ, add_comm ⟪h.J w, h.J ζ⟫, ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_add_left, add_sub_cancel]
  let W : ℕ → V := fun k => S fun i => b i k
  have hW : Tendsto W atTop (𝓝 w) := by
    have h1 : Continuous S := by fun_prop
    have h2 : Tendsto (fun k i => b i k) atTop (𝓝 B) := tendsto_pi_nhds.2 hb
    have h3 := (h1.tendsto B).comp h2
    rw [hSw] at h3
    exact h3
  let Fk : ℕ → L2 Ω := fun k => F + h.J w - h.J (W k)
  have hFk : Tendsto Fk atTop (𝓝 F) := by
    have h1 := (tendsto_const_nhds (x := F + h.J w)).sub ((h.J.continuous.tendsto w).comp hW)
    simpa using h1
  choose g hg hgb using fun k => hC (W k) (fun i => b i k) (fun i => η i k) (Fk k)
    (fun i => hη i k) (fun i => hbη i k) (fun ζ => by
      have h1 := hS (fun i => b i k) ζ
      have h2 := h.inner_eq (W k) ζ
      simp only [inner_sub_left, Finset.sum_sub_distrib, Fk]
      change ⟪W k, ζ⟫ = _ at h1
      linarith)
  let R : ℕ → ℝ := fun k => C * (‖Fk k‖ + ∑ j, ‖b j k‖ + ‖W k‖)
  have hR : Tendsto R atTop (𝓝 (C * (‖F‖ + ∑ j, ‖B j‖ + ‖w‖))) :=
    ((hFk.norm.add (tendsto_finsetSum _ fun j _ => (hb j).norm)).add hW.norm).const_mul C
  obtain ⟨A, hA⟩ := hR.bddAbove_range
  have hA' : ∀ k, R k ≤ A := fun k => hA (mem_range_self k)
  have hex : ∀ i, ∃ z : V, h.J z = h.G i w ∧ ‖z‖ ≤ C * (‖F‖ + ∑ j, ‖B j‖ + ‖w‖) := by
    intro i
    obtain ⟨φ, hφ, z, hz⟩ := wk_sub_H (x := fun k => g k i) (C := A ^ 2) fun k =>
      pow_le_pow_left₀ (norm_nonneg _) ((hgb k i).trans (hA' k)) 2
    refine ⟨z, ext_inner_right ℝ fun y => ?_, ?_⟩
    · have h1 := hz (h.J.adjoint y)
      simp only [ContinuousLinearMap.adjoint_inner_right] at h1
      have h2 : Tendsto (fun k => ⟪h.G i (W (φ k)), y⟫) atTop (𝓝 ⟪h.G i w, y⟫) :=
        (((h.G i).continuous.tendsto w).comp (hW.comp hφ.tendsto_atTop)).inner
          tendsto_const_nhds
      refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
      rw [hg (φ k) i]
    · rcases (norm_nonneg z).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · have h1 := le_of_tendsto_of_tendsto' (hz z)
          ((hR.comp hφ.tendsto_atTop).mul_const ‖z‖) fun k =>
            (real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hgb (φ k) i) (norm_nonneg z))
        rw [real_inner_self_eq_norm_sq, sq] at h1
        exact le_of_mul_le_mul_right h1 h0
  choose z hz hzb using hex
  exact ⟨z, hz, hzb⟩

end

/-! ### The limit of the Galerkin solutions (continued) -/

section

variable [CompleteSpace V]

private theorem lmt_psi {M : Model 2} {χ₁ : ℝ} (hc : CoefficientAssumptions M χ₁) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a b, |deriv M.Ψ a - deriv M.Ψ b| ≤ R * |a - b| * (1 + a ^ 4 + b ^ 4) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hΨ, -, R₀, R₁, R₂, -, -, -, -, -, -, hcase⟩ := hc
  have h2 : ∃ R : ℝ, 0 ≤ R ∧ ∀ t, |deriv (deriv M.Ψ) t| ≤ R * (1 + t ^ 4) := by
    rcases hcase with ⟨R₃, R₄, -, h4, h⟩ | ⟨R₅, R₆, q, -, h6, hq0, hq4, -, h⟩
    · refine ⟨R₄, h4.le, fun t => (h t).2.2.trans ?_⟩
      nlinarith [mul_nonneg h4.le (by positivity : 0 ≤ t ^ 4)]
    · refine ⟨2 * R₆, by positivity, fun t => (h t).trans ?_⟩
      have h3 : |t| ^ q ≤ 1 + t ^ 4 := by
        rcases le_total |t| 1 with h1 | h1
        · have := Real.rpow_le_one (abs_nonneg t) h1 hq0
          have : 0 ≤ t ^ 4 := by positivity
          linarith
        · have h5 := Real.rpow_le_rpow_of_exponent_le h1 hq4.le
          have h6 : |t| ^ (4 : ℝ) = t ^ 4 := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs ⟨2, rfl⟩]
          linarith
      have h7 : 0 ≤ t ^ 4 := by positivity
      nlinarith
  obtain ⟨R, hR0, hR⟩ := h2
  have hd : Differentiable ℝ (deriv M.Ψ) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hΨ).2.2.differentiable (by simp)
  refine ⟨R, hR0, fun a b => ?_⟩
  have h1 : ∀ t ∈ uIcc b a, ‖deriv (deriv M.Ψ) t‖ ≤ R * (1 + a ^ 4 + b ^ 4) := by
    intro t ht
    refine (hR t).trans (mul_le_mul_of_nonneg_left ?_ hR0)
    have e : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => Even.pow_abs ⟨2, rfl⟩ x
    have hb4 : 0 ≤ b ^ 4 := by positivity
    have ha4 : 0 ≤ a ^ 4 := by positivity
    have h4 : |t| ≤ |a| ∨ |t| ≤ |b| := by
      rw [← le_max_iff]
      rcases mem_uIcc.1 ht with h5 | h5
      · rw [max_comm]
        exact abs_le_max_abs_abs h5.1 h5.2
      · exact abs_le_max_abs_abs h5.1 h5.2
    rcases h4 with h5 | h5 <;>
    · have h6 := pow_le_pow_left₀ (abs_nonneg t) h5 4
      rw [e, e] at h6
      linarith
  have h2 := (convex_uIcc b a).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hd t) h1 left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h2
  linarith

omit [CompleteSpace V] in
private theorem lmt_Q_bd [IsFiniteMeasure (volume.restrict Ω)] {h : H1 Ω V} {M : Model 2} {R C : ℝ}
    (hR : ∀ a b, |deriv M.Ψ a - deriv M.Ψ b| ≤ R * |a - b| * (1 + a ^ 4 + b ^ 4))
    (hΨc : Continuous (deriv M.Ψ)) {B : V →L[ℝ] V →L[ℝ] L2 Ω}
    (hB : lmt_M h B)
    (hC : ∀ u : V, MemLp (h.J u) (2 * 8 : ℕ) (volume.restrict Ω) ∧
      ∫ x in Ω, h.J u x ^ (2 * 8) ≤ C * ‖u‖ ^ (2 * 8)) (u u' : V) :
    MemLp (fun x => deriv M.Ψ (h.J u x) - deriv M.Ψ (h.J u' x)) 2 (volume.restrict Ω) ∧
    ∫ x in Ω, (deriv M.Ψ (h.J u x) - deriv M.Ψ (h.J u' x)) ^ 2 ≤
      R ^ 2 * (‖B (u - u') (u - u')‖ *
        √(27 * ((volume.restrict Ω).real univ + C * ‖u‖ ^ 16 + C * ‖u'‖ ^ 16))) := by
  have i16 : ∀ u : V, Integrable (fun x => h.J u x ^ 16) (volume.restrict Ω) := fun u => by
    refine ((hC u).1.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun x => ?_)
    exact Even.pow_abs ⟨8, rfl⟩ _
  let P : E 2 → ℝ := fun x => (1 + h.J u x ^ 4 + h.J u' x ^ 4) ^ 2
  have hPm : AEStronglyMeasurable P (volume.restrict Ω) :=
    ((aestronglyMeasurable_const.add ((Lp.aestronglyMeasurable (h.J u)).pow 4)).add
      ((Lp.aestronglyMeasurable (h.J u')).pow 4)).pow 2
  have j1 : Integrable (fun x => 1 + h.J u x ^ 16) (volume.restrict Ω) :=
    (integrable_const (1 : ℝ)).add (i16 u)
  have iP' : Integrable (fun x => 27 * (1 + h.J u x ^ 16 + h.J u' x ^ 16)) (volume.restrict Ω) :=
    (j1.add (i16 u')).const_mul 27
  have hPle : ∀ x, P x ^ 2 ≤ 27 * (1 + h.J u x ^ 16 + h.J u' x ^ 16) := by
    intro x
    have h1 : ∀ a b : ℝ, (1 + a + b) ^ 2 ≤ 3 * (1 + a ^ 2 + b ^ 2) := fun a b => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - 1), sq_nonneg (b - 1)]
    have h4 := pow_le_pow_left₀ (sq_nonneg _) (h1 (h.J u x ^ 4) (h.J u' x ^ 4)) 2
    simp only [P]
    linarith [h1 ((h.J u x ^ 4) ^ 2) ((h.J u' x ^ 4) ^ 2)]
  have iP : Integrable (fun x => P x ^ 2) (volume.restrict Ω) :=
    iP'.mono (hPm.pow 2) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (hPle x).trans (le_abs_self _))
  have mP : MemLp P 2 (volume.restrict Ω) := (memLp_two_iff_integrable_sq hPm).2 iP
  have hdm : AEStronglyMeasurable
      (fun x => deriv M.Ψ (h.J u x) - deriv M.Ψ (h.J u' x)) (volume.restrict Ω) :=
    (hΨc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).sub
      (hΨc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
  have hle : ∀ᵐ x ∂(volume.restrict Ω), (deriv M.Ψ (h.J u x) - deriv M.Ψ (h.J u' x)) ^ 2 ≤
      R ^ 2 * (B (u - u') (u - u') x * P x) := by
    filter_upwards [hB (u - u') (u - u'), Lp.coeFn_sub (h.J u) (h.J u')] with x h1 h2
    have h4 := pow_le_pow_left₀ (abs_nonneg _) (hR (h.J u x) (h.J u' x)) 2
    rw [sq_abs] at h4
    refine h4.trans (le_of_eq ?_)
    rw [h1, map_sub, h2, Pi.sub_apply, mul_pow, mul_pow, sq_abs]
    simp only [P]
    ring
  have hi : Integrable (fun x => B (u - u') (u - u') x * P x) (volume.restrict Ω) :=
    (Lp.memLp _).integrable_mul mP
  have hmd : MemLp (fun x => deriv M.Ψ (h.J u x) - deriv M.Ψ (h.J u' x)) 2
      (volume.restrict Ω) := by
    refine (memLp_two_iff_integrable_sq hdm).2 ((hi.const_mul (R ^ 2)).mono (hdm.pow 2) ?_)
    filter_upwards [hle] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx.trans (le_abs_self _)
  refine ⟨hmd, (integral_mono_ae hmd.integrable_sq (hi.const_mul (R ^ 2)) hle).trans ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← inner_toFun (ae_eq_refl _) mP.coeFn_toLp]
  refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine Real.le_sqrt_of_sq_le ?_
  rw [lp_norm_sq mP.coeFn_toLp]
  refine (integral_mono iP iP' hPle).trans ?_
  rw [integral_const_mul, integral_add j1 (i16 u'),
    integral_add (integrable_const _) (i16 u), integral_const, smul_eq_mul, mul_one]
  have h1 := (hC u).2
  have h2 := (hC u').2
  norm_num at h1 h2
  linarith

omit [CompleteSpace V] in
private theorem lmt_Q (hΩ : IsBoundedC3Domain Ω) [IsFiniteMeasure (volume.restrict Ω)] (h : H1 Ω V)
    {M : Model 2} {χ₁ : ℝ} (hc : CoefficientAssumptions M χ₁) :
    ∃ Q : V → L2 Ω, Continuous Q ∧
      (∀ u, Q u =ᵐ[volume.restrict Ω] fun x => deriv M.Ψ (h.J u x)) ∧
      ∀ S : ℝ, ∃ C : ℝ, ∀ u, ‖u‖ ≤ S → ‖Q u‖ ≤ C := by
  obtain ⟨R, hR0, hR⟩ := lmt_psi hc
  obtain ⟨B, hB⟩ := lmt_mulB hΩ h
  obtain ⟨C, hC0, hC⟩ := gn_pow hΩ h 8 (by norm_num)
  have hΨc : Continuous (deriv M.Ψ) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hΨ, -⟩ := hc
    exact hΨ.continuous_deriv (by simp)
  have hq := fun u u' => lmt_Q_bd hR hΨc hB hC u u'
  have hm : ∀ u : V, ∃ q : L2 Ω, q =ᵐ[volume.restrict Ω] fun x => deriv M.Ψ (h.J u x) :=
    fun u => by
    have h1 : MemLp (fun x => deriv M.Ψ (h.J (0 : V) x)) 2 (volume.restrict Ω) := by
      refine (memLp_const (deriv M.Ψ 0)).ae_eq ?_
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
      rw [hx]
      rfl
    have h2 : MemLp (fun x => deriv M.Ψ (h.J u x)) 2 (volume.restrict Ω) := by
      refine ((hq u 0).1.add h1).ae_eq (ae_of_all _ fun x => ?_)
      simp
    exact ⟨h2.toLp _, h2.coeFn_toLp⟩
  choose Q hQ using hm
  have hbd : ∀ u u' : V, ‖Q u - Q u'‖ ^ 2 ≤
      R ^ 2 * (‖B (u - u') (u - u')‖ *
        √(27 * ((volume.restrict Ω).real univ + C * ‖u‖ ^ 16 + C * ‖u'‖ ^ 16))) := by
    intro u u'
    have e1 : (Q u - Q u' : L2 Ω) =ᵐ[volume.restrict Ω]
        fun x => deriv M.Ψ (h.J u x) - deriv M.Ψ (h.J u' x) := by
      filter_upwards [Lp.coeFn_sub (Q u) (Q u'), hQ u, hQ u'] with x a b c
      rw [a, Pi.sub_apply, b, c]
    rw [lp_norm_sq e1]
    exact (hq u u').2
  refine ⟨Q, ?_, hQ, fun S => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro u'
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Continuous fun u : V => B (u - u') (u - u') :=
      (B.continuous.comp (continuous_id.sub continuous_const)).clm_apply
        (continuous_id.sub continuous_const)
    have h1 : Continuous fun u : V => √(R ^ 2 * (‖B (u - u') (u - u')‖ *
        √(27 * ((volume.restrict Ω).real univ + C * ‖u‖ ^ 16 + C * ‖u'‖ ^ 16)))) :=
      (continuous_const.mul (h0.norm.mul (continuous_const.mul ((continuous_const.add
        (continuous_const.mul (continuous_norm.pow 16))).add continuous_const)).sqrt)).sqrt
    have h2 := h1.tendsto u'
    simp only [sub_self, map_zero, norm_zero, zero_mul, mul_zero, Real.sqrt_zero] at h2
    exact squeeze_zero (fun _ => norm_nonneg _) (fun u => Real.le_sqrt_of_sq_le (hbd u u')) h2
  · refine ⟨‖Q 0‖ + √(R ^ 2 * (‖B‖ * S * S *
      √(27 * ((volume.restrict Ω).real univ + C * S ^ 16 + C * 0 ^ 16)))), fun u hu => ?_⟩
    have h1 := hbd u 0
    have h2 : ‖Q u‖ ≤ ‖Q 0‖ + ‖Q u - Q 0‖ := by
      simpa using norm_add_le (Q 0) (Q u - Q 0)
    refine h2.trans (add_le_add_right (Real.le_sqrt_of_sq_le (h1.trans ?_)) _)
    rw [sub_zero, norm_zero]
    have hS0 : 0 ≤ S := (norm_nonneg _).trans hu
    have h3 : ‖B u u‖ ≤ ‖B‖ * S * S := by
      refine (B.le_opNorm₂ u u).trans ?_
      gcongr
    gcongr

omit [CompleteSpace V] in
private theorem lmt_Fmu_eq [IsFiniteMeasure (volume.restrict Ω)] {h : H1 Ω V} {M : Model 2}
    {Q : V → L2 Ω}
    (hQ : ∀ u, Q u =ᵐ[volume.restrict Ω] fun x => deriv M.Ψ (h.J u x)) (χ : ℝ) (φ σ ζ : V) :
    Fmu h M χ φ σ ζ = M.A * ⟪Q φ, h.J ζ⟫ + M.B * ∑ i, ⟪h.G i φ, h.G i ζ⟫ -
      χ * ⟪h.J σ, h.J ζ⟫ := by
  have i1 := lmt_int (Q φ) (h.J ζ)
  have i2 := fun i => lmt_int (h.G i φ) (h.G i ζ)
  have i3 := lmt_int (h.J σ) (h.J ζ)
  simp only [enl_pair]
  have j1 : Integrable (fun x => M.A * (Q φ x * h.J ζ x)) (volume.restrict Ω) := i1.const_mul _
  have j2 : Integrable (fun x => M.B * ∑ i, h.G i φ x * h.G i ζ x) (volume.restrict Ω) :=
    (integrable_finsetSum _ fun i _ => i2 i).const_mul _
  have j3 : Integrable (fun x => M.A * (Q φ x * h.J ζ x) +
      M.B * ∑ i, h.G i φ x * h.G i ζ x) (volume.restrict Ω) := j1.add j2
  rw [← integral_finsetSum _ fun i _ => i2 i, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_add j1 j2, ← integral_sub j3 (i3.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [hQ φ] with x hx
  rw [hx]
  ring

omit [CompleteSpace V] in
private theorem lmt_ext {h : H1 Ω V} (G : Eig h.J) {x y : L2 Ω}
    (hx : ∀ i, ⟪x, G.e i⟫ = ⟪y, G.e i⟫) :
    x = y := by
  refine G.e.repr.injective ?_
  ext i
  rw [G.e.repr_apply_apply, G.e.repr_apply_apply, real_inner_comm, hx i, real_inner_comm]

private theorem lmt_dense {h : H1 Ω V} (G : Eig h.J) (l : V →L[ℝ] ℝ) (hl : ∀ i, l (G.w i) = 0) :
    l = 0 := by
  obtain ⟨r, rfl⟩ := (InnerProductSpace.toDual ℝ V).surjective l
  have h1 : h.J r = 0 := by
    refine lmt_ext G fun i => ?_
    have h2 := hl i
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, G.inner_w] at h2
    rw [inner_zero_left, real_inner_comm]
    exact (mul_eq_zero.1 h2).resolve_left (G.lam_pos i).ne'
  have h2 : r = 0 := h.inj (by rw [h1, map_zero])
  rw [h2, map_zero]

omit [CompleteSpace V] in
private theorem lmt_span {h : H1 Ω V} (G : Eig h.J) (s : Finset G.ι) {u : V}
    (hu : u ∈ Submodule.span ℝ (G.w '' s)) : u = ∑ i ∈ s, ⟪G.e i, h.J u⟫ • G.w i := by
  classical
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [G.J_w]
    have h1 : ∀ i, ⟪G.e i, G.e j⟫ = if i = j then (1 : ℝ) else 0 := fun i =>
      orthonormal_iff_ite.1 G.e.orthonormal i j
    simp only [h1, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq' s j, ite_eq_left (by simpa using hj)]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, inner_add_right, add_smul, Finset.sum_add_distrib]
    rw [← hx, ← hy]
  | smul c x _ hx =>
    simp only [map_smul, inner_smul_right, mul_smul]
    rw [← Finset.smul_sum, ← hx]

private theorem lmt_test (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (y : Fin 2 → V) :
    ∃ (q : V) (z : Fin 2 → V), (∀ j, h.J (y j) = h.G j q + h.J (z j)) ∧
      ∀ ζ, ∑ j, ⟪h.J (z j), h.G j ζ⟫ = 0 := by
  obtain ⟨N, hN⟩ := neumann_solver hΩ h
  obtain ⟨C, -, hC⟩ := h2_div hΩ h
  have h0 : ∫ x in Ω, (0 : L2 Ω) x = 0 := by
    rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 (volume.restrict Ω))]
    simp
  have h1 := (hN 0 fun j => h.J (y j)).2 h0
  have h2 : ∀ ζ, ∑ i, ⟪h.G i (N (0, fun j => h.J (y j))) - h.J (y i), h.G i ζ⟫ =
      ⟪(0 : L2 Ω), h.J ζ⟫ := fun ζ => by
    simp only [inner_sub_left, Finset.sum_sub_distrib, h1 ζ]
    ring
  obtain ⟨g, hg, -⟩ := hC _ y 0 h2
  refine ⟨N (0, fun j => h.J (y j)), fun j => y j - g j, fun j => ?_, fun ζ => ?_⟩
  · rw [map_sub, hg j]
    abel
  · have h3 := h2 ζ
    simp only [map_sub, hg _]
    rw [inner_zero_left] at h3
    rw [← neg_eq_zero, ← h3, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_neg_left, neg_sub]

omit [CompleteSpace V] in
private theorem lmt_darcy_iff {h : H1 Ω V} {B : V →L[ℝ] V →L[ℝ] L2 Ω}
    (hB : lmt_M h B) {K χ : ℝ}
    {γ : E 2 → ℝ} {γ' : L2 Ω} (hγ : γ' =ᵐ[volume.restrict Ω] γ) {φ μ σ p : V}
    {g : Fin 2 → V} (hg : Reg2 h φ g) (v : Fin 2 → L2 Ω) :
    Darcy h K χ γ φ μ σ p v ↔ (∫ x in Ω, h.J p x = 0) ∧
      (∀ ζ, ∑ i, ⟪h.G i p, h.G i ζ⟫ = 1 / K * ⟪γ', h.J ζ⟫ +
        ∑ i, ⟪B (μ + χ • σ) (g i), h.G i ζ⟫) ∧
      ∀ i, v i = -(K • (h.G i p - B (μ + χ • σ) (g i))) := by
  have hF : ∀ i, B (μ + χ • σ) (g i) =ᵐ[volume.restrict Ω]
      fun x => (h.J μ x + χ * h.J σ x) * h.G i φ x := fun i => by
    filter_upwards [hB (μ + χ • σ) (g i), Lp.coeFn_add (h.J μ) (χ • h.J σ),
      Lp.coeFn_smul χ (h.J σ)] with x a b c
    rw [a, map_add, map_smul, b, Pi.add_apply, c, Pi.smul_apply, smul_eq_mul, hg i]
  have e1 : ∀ ζ, 1 / K * ⟪γ', h.J ζ⟫ + ∑ i, ⟪B (μ + χ • σ) (g i), h.G i ζ⟫ =
      ∫ x in Ω, (1 / K * γ x * h.J ζ x +
        (h.J μ x + χ * h.J σ x) * ∑ i, h.G i φ x * h.G i ζ x) := fun ζ => by
    simp only [enl_pair]
    have i2 := fun i => lmt_int (B (μ + χ • σ) (g i)) (h.G i ζ)
    rw [← integral_const_mul, ← integral_finsetSum _ fun i _ => i2 i,
      ← integral_add ((lmt_int γ' (h.J ζ)).const_mul _) (integrable_finsetSum _ fun i _ => i2 i)]
    refine integral_congr_ae ?_
    filter_upwards [hγ, hF 0, hF 1] with x a b c
    simp only [Fin.sum_univ_two, a, b, c]
    ring
  have e2 : ∀ i, (-(K • (h.G i p - B (μ + χ • σ) (g i))) : L2 Ω) =ᵐ[volume.restrict Ω]
      fun x => -(K * (h.G i p x - (h.J μ x + χ * h.J σ x) * h.G i φ x)) := fun i => by
    filter_upwards [hF i, Lp.coeFn_neg (K • (h.G i p - B (μ + χ • σ) (g i))),
      Lp.coeFn_smul K (h.G i p - B (μ + χ • σ) (g i)),
      Lp.coeFn_sub (h.G i p) (B (μ + χ • σ) (g i))] with x a b c d
    rw [b, Pi.neg_apply, c, Pi.smul_apply, d, Pi.sub_apply, a, smul_eq_mul]
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨h1, fun ζ => (h2 ζ).trans (e1 ζ).symm, fun i => Lp.ext ((h3 i).trans (e2 i).symm)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => (Lp.memLp (B (μ + χ • σ) (g i))).ae_eq (hF i), h1,
      fun ζ => (h2 ζ).trans (e1 ζ), fun i => ?_⟩
    rw [h3 i]
    exact e2 i

omit [CompleteSpace V] in
private theorem lmt_darcy_id {h : H1 Ω V} {B : V →L[ℝ] V →L[ℝ] L2 Ω}
    (hB : lmt_M h B) {K : ℝ} (hK : K ≠ 0)
    {γ' : L2 Ω} {p m : V} {g : Fin 2 → V} {v : Fin 2 → L2 Ω}
    (h2 : ∀ ζ, ∑ i, ⟪h.G i p, h.G i ζ⟫ = 1 / K * ⟪γ', h.J ζ⟫ + ∑ i, ⟪B m (g i), h.G i ζ⟫)
    (h3 : ∀ i, v i = -(K • (h.G i p - B m (g i)))) {y z : Fin 2 → V} {q : V}
    (hy : ∀ j, h.J (y j) = h.G j q + h.J (z j)) (hz : ∀ ζ, ∑ j, ⟪h.J (z j), h.G j ζ⟫ = 0) :
    ∑ j, ⟪v j, h.J (y j)⟫ - K * ∑ j, ⟪h.J m, B (g j) (z j)⟫ = -⟪γ', h.J q⟫ := by
  have e1 : ∀ j, ⟪h.J m, B (g j) (z j)⟫ = ⟪B m (g j), h.J (z j)⟫ := fun j => by
    rw [inner_toFun (ae_eq_refl _) (hB (g j) (z j)), inner_toFun (hB m (g j)) (ae_eq_refl _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    ring
  have h4 := h2 q
  have h5 := hz p
  simp only [Fin.sum_univ_two, h3, hy, e1, inner_neg_left, real_inner_smul_left, inner_sub_left,
    inner_add_right] at h4 h5 ⊢
  rw [real_inner_comm, real_inner_comm (h.G 1 p)] at h5
  have h6 : K * (1 / K * ⟪γ', h.J q⟫) = ⟪γ', h.J q⟫ := by field_simp
  linear_combination -K * h4 - K * h5 - h6

omit [CompleteSpace V] in
private theorem lmt_SL4 {τ : Measure ℝ} {h : H1 Ω V} {B : V →L[ℝ] V →L[ℝ] L2 Ω}
    (hB : lmt_M h B)
    {u : ℕ → ℝ → V} {u' : ℝ → V} (hu : ∀ n, MemLp (u n) 2 τ) (hu' : MemLp u' 2 τ)
    (hl : Tendsto (fun n => ∫ t, ‖B (u n t - u' t) (u n t - u' t)‖ ∂τ) atTop (𝓝 0)) (z : V) :
    lmt_SL τ (fun n t => B (u n t) z) fun t => B (u' t) z := by
  refine ⟨fun n => (B.flip z).comp_memLp' (hu n), (B.flip z).comp_memLp' hu', ?_⟩
  have h1 := hl.mul_const ‖B z z‖
  rw [zero_mul] at h1
  refine squeeze_zero (fun n => integral_nonneg fun t => sq_nonneg _) (fun n => ?_) h1
  have hd : MemLp (fun t => u n t - u' t) 2 τ := (hu n).sub hu'
  have hm : AEStronglyMeasurable (fun t => B (u n t - u' t) (u n t - u' t)) τ :=
    (B.continuous.clm_apply continuous_id).comp_aestronglyMeasurable hd.aestronglyMeasurable
  have hi : Integrable (fun t => ‖B (u n t - u' t) (u n t - u' t)‖) τ := by
    refine (hd.norm.integrable_sq.const_mul ‖B‖).mono hm.norm (ae_of_all _ fun t => ?_)
    rw [norm_norm, Real.norm_of_nonneg (by positivity)]
    refine (B.le_opNorm₂ _ _).trans (le_of_eq ?_)
    ring
  rw [← integral_mul_const]
  refine integral_mono
    (((B.flip z).comp_memLp' (hu n)).sub ((B.flip z).comp_memLp' hu')).norm.integrable_sq
    (hi.mul_const _) fun t => ?_
  have h2 := lmt_B_le hB (u n t - u' t) z
  simp only [map_sub, sub_apply] at h2 ⊢
  exact h2

end

/-! ### Sobolev witnesses and measurable representatives -/

section

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (mixedDeriv)
open MathlibExt.Analysis.PDE

variable [CompleteSpace V]

/-- The derivatives of order at most three of a function, from its first derivatives, those of
the first derivatives `g i` and those of the second derivatives `k i j`. -/
private noncomputable def wit (h : H1 Ω V) (u : V) (g : Fin 2 → V) (k : Fin 2 → Fin 2 → V)
    (α : Fin 2 → ℕ) : L2 Ω :=
  match α 0, α 1 with
  | 0, 0 => h.J u
  | 1, 0 => h.G 0 u
  | 0, 1 => h.G 1 u
  | 2, 0 => h.G 0 (g 0)
  | 1, 1 => h.G 1 (g 0)
  | 0, 2 => h.G 1 (g 1)
  | 3, 0 => h.G 0 (k 0 0)
  | 2, 1 => h.G 1 (k 0 0)
  | 1, 2 => h.G 1 (k 0 1)
  | 0, 3 => h.G 1 (k 1 1)
  | _, _ => 0

omit [CompleteSpace V] in
private theorem wit_mixed (α : Fin 2 → ℕ) (ψ : E 2 → ℝ) :
    mixedDeriv α ψ = (partialDeriv 0)^[α 0] ((partialDeriv 1)^[α 1] ψ) := by
  simp [mixedDeriv, List.finRange_succ]

omit [CompleteSpace V] in
private theorem wit_step (h : H1 Ω V) (v : V) (i : Fin 2) {ψ : E 2 → ℝ}
    (hψ : IsTestFunctionOn Ω ψ) :
    ∫ x in Ω, h.J v x * partialDeriv i ψ x = -∫ x in Ω, h.G i v x * ψ x := h.weak v i ψ hψ

omit [CompleteSpace V] in
private theorem wit_weak (h : H1 Ω V) (u : V) (g : Fin 2 → V) (k : Fin 2 → Fin 2 → V) {m : ℕ}
    (hm : m ≤ 3) (h2 : 2 ≤ m → Reg2 h u g) (h3 : 3 ≤ m → ∀ i, Reg2 h (g i) (k i))
    (α : Fin 2 → ℕ) (hα : ∑ i, α i ≤ m) {ψ : E 2 → ℝ} (hψ : IsTestFunctionOn Ω ψ) :
    ∫ x in Ω, h.J u x * mixedDeriv α ψ x =
      (-1) ^ (∑ i, α i) * ∫ x in Ω, wit h u g k α x * ψ x := by
  rw [wit_mixed]
  rw [Fin.sum_univ_two] at hα ⊢
  have t0 := fun {ψ : E 2 → ℝ} (hψ : IsTestFunctionOn Ω ψ) => hdv_pd_test hψ 0
  have t1 := fun {ψ : E 2 → ℝ} (hψ : IsTestFunctionOn Ω ψ) => hdv_pd_test hψ 1
  unfold wit
  generalize α 0 = a at *
  generalize α 1 = b at *
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> try (exfalso; omega)
  all_goals simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  · simp
  · rw [wit_step h u 1 hψ]; simp
  · rw [wit_step h u 1 (t1 hψ), ← h2 (by omega) 1, wit_step h (g 1) 1 hψ]; simp
  · rw [wit_step h u 1 (t1 (t1 hψ)), ← h2 (by omega) 1, wit_step h (g 1) 1 (t1 hψ),
      ← h3 (by omega) 1 1, wit_step h (k 1 1) 1 hψ]; norm_num
  · rw [wit_step h u 0 hψ]; simp
  · rw [wit_step h u 0 (t1 hψ), ← h2 (by omega) 0, wit_step h (g 0) 1 hψ]; simp
  · rw [wit_step h u 0 (t1 (t1 hψ)), ← h2 (by omega) 0, wit_step h (g 0) 1 (t1 hψ),
      ← h3 (by omega) 0 1, wit_step h (k 0 1) 1 hψ]; norm_num
  · rw [wit_step h u 0 (t0 hψ), ← h2 (by omega) 0, wit_step h (g 0) 0 hψ]; simp
  · rw [wit_step h u 0 (t0 (t1 hψ)), ← h2 (by omega) 0, wit_step h (g 0) 0 (t1 hψ),
      ← h3 (by omega) 0 0, wit_step h (k 0 0) 1 hψ]; norm_num
  · rw [wit_step h u 0 (t0 (t0 hψ)), ← h2 (by omega) 0, wit_step h (g 0) 0 (t0 hψ),
      ← h3 (by omega) 0 0, wit_step h (k 0 0) 0 hψ]; norm_num

omit [CompleteSpace V] in
private theorem wit_gen (h : H1 Ω V) (u : V) (g : Fin 2 → V) (k : Fin 2 → Fin 2 → V)
    {D : (Fin 2 → ℕ) → E 2 → ℝ} {f : E 2 → ℝ} (hf : f =ᵐ[volume.restrict Ω] h.J u)
    (hD : ∀ α, D α =ᵐ[volume.restrict Ω] wit h u g k α) {m : ℕ}
    (hm : m ≤ 3) (h2 : 2 ≤ m → Reg2 h u g) (h3 : 3 ≤ m → ∀ i, Reg2 h (g i) (k i)) :
    IsSobolevWitness m 2 Ω f D := by
  have hf2 : MemLp f 2 (volume.restrict Ω) := (memLp_congr_ae hf).2 (Lp.memLp _)
  refine ⟨hf2, fun α hα => ?_⟩
  have hD2 : MemLp (D α) 2 (volume.restrict Ω) := (memLp_congr_ae (hD α)).2 (Lp.memLp _)
  refine ⟨hD2, ?_, ?_, fun ψ hψ => ?_⟩
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict (hf2.locallyIntegrable (by norm_num))
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict (hD2.locallyIntegrable (by norm_num))
  · rw [integral_congr_ae (hf.mono fun x hx => by simp only [hx] :
      (fun x => f x * mixedDeriv α ψ x) =ᵐ[volume.restrict Ω] fun x => h.J u x * mixedDeriv α ψ x),
      integral_congr_ae ((hD α).mono fun x hx => by simp only [hx] :
      (fun x => D α x * ψ x) =ᵐ[volume.restrict Ω] fun x => wit h u g k α x * ψ x)]
    exact wit_weak h u g k hm h2 h3 α hα hψ

omit [CompleteSpace V] in
private theorem wit_one (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (u : V) (g k)
    (D : (Fin 2 → ℕ) → E 2 → ℝ) (f : E 2 → ℝ) (hf : f =ᵐ[volume.restrict Ω] h.J u)
    (hD : ∀ α, D α =ᵐ[volume.restrict Ω] wit h u g k α) :
    IsSobolevWitness 1 2 Ω f D ∧ IsSobolevWitness 0 2 Ω f D := by
  have _ := hΩ
  refine ⟨wit_gen h u g k hf hD (by norm_num) (by norm_num) (by norm_num),
    wit_gen h u g k hf hD (by norm_num) (by norm_num) (by norm_num)⟩

omit [CompleteSpace V] in
private theorem wit_two (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (u : V) (g k) (hg : Reg2 h u g)
    (D : (Fin 2 → ℕ) → E 2 → ℝ) (f : E 2 → ℝ) (hf : f =ᵐ[volume.restrict Ω] h.J u)
    (hD : ∀ α, D α =ᵐ[volume.restrict Ω] wit h u g k α) : IsSobolevWitness 2 2 Ω f D := by
  have _ := hΩ
  exact wit_gen h u g k hf hD (by norm_num) (fun _ => hg) (by norm_num)

omit [CompleteSpace V] in
private theorem wit_three (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (u : V) (g k) (hg : Reg2 h u g)
    (hk : ∀ i, Reg2 h (g i) (k i))
    (D : (Fin 2 → ℕ) → E 2 → ℝ) (f : E 2 → ℝ) (hf : f =ᵐ[volume.restrict Ω] h.J u)
    (hD : ∀ α, D α =ᵐ[volume.restrict Ω] wit h u g k α) : IsSobolevWitness 3 2 Ω f D := by
  have _ := hΩ
  exact wit_gen h u g k hf hD le_rfl (fun _ => hg) (fun _ => hk)

omit [CompleteSpace V] in
/-- Bounds of the norms of the witnesses. -/
private theorem wit_norm (h : H1 Ω V) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : V) (g k)
    (D : (Fin 2 → ℕ) → E 2 → ℝ),
    (∀ α, D α =ᵐ[volume.restrict Ω] wit h u g k α) →
    witnessSobolevNorm 0 2 Ω D ≤ C * ENNReal.ofReal ‖h.J u‖ ∧
    witnessSobolevNorm 1 2 Ω D ≤ C * ENNReal.ofReal ‖u‖ ∧
    witnessSobolevNorm 2 2 Ω D ≤ C * ENNReal.ofReal (‖u‖ + ∑ i, ‖g i‖) ∧
    witnessSobolevNorm 3 2 Ω D ≤ C * ENNReal.ofReal (‖u‖ + ∑ i, ‖g i‖ + ∑ i, ∑ j, ‖k i j‖) := by
  classical
  refine ⟨∑ m ∈ Finset.range 4, ((CylinderSobolev.multiIndices 2 m).card : ℝ≥0∞), ?_, ?_⟩
  · exact (ENNReal.sum_lt_top.2 fun m _ => ENNReal.natCast_lt_top _).ne
  intro u g k D hD
  have key : ∀ (m : ℕ) (B : ℝ), m < 4 →
      (∀ α : Fin 2 → ℕ, ∑ i, α i ≤ m → ‖wit h u g k α‖ ≤ B) →
      witnessSobolevNorm m 2 Ω D ≤ (∑ m ∈ Finset.range 4,
        ((CylinderSobolev.multiIndices 2 m).card : ℝ≥0∞)) * ENNReal.ofReal B := by
    intro m B hm hB
    calc witnessSobolevNorm m 2 Ω D
        ≤ ∑ _α ∈ CylinderSobolev.multiIndices 2 m, ENNReal.ofReal B := by
          refine Finset.sum_le_sum fun α hα => ?_
          rw [eLpNorm_congr_ae (hD α), ← Lp.eNorm_def, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal (hB α ?_)
          exact (Finset.mem_filter.1 hα).2
      _ = ((CylinderSobolev.multiIndices 2 m).card : ℝ≥0∞) * ENNReal.ofReal B := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          gcongr
          exact Finset.single_le_sum
            (f := fun m => ((CylinderSobolev.multiIndices 2 m).card : ℝ≥0∞))
            (fun _ _ => zero_le) (Finset.mem_range.2 hm)
  have hJ := fun v => (end_le h v).1
  have hG := fun v => (end_le h v).2
  have p1 := fun i => norm_nonneg (g i)
  have p2 := fun i j => norm_nonneg (k i j)
  have p0 := norm_nonneg u
  refine ⟨key 0 _ (by norm_num) ?_, key 1 _ (by norm_num) ?_, key 2 _ (by norm_num) ?_,
    key 3 _ (by norm_num) ?_⟩ <;>
  · intro α hα
    simp only [Fin.sum_univ_two] at hα ⊢
    unfold wit
    generalize α 0 = a at *
    generalize α 1 = b at *
    have ha : a ≤ 3 := by omega
    have hb : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> try (exfalso; omega)
    all_goals
      simp only []
      linarith [hJ u, hG u 0, hG u 1, hG (g 0) 0, hG (g 0) 1, hG (g 1) 1, hG (k 0 0) 0,
        hG (k 0 0) 1, hG (k 0 1) 1, hG (k 1 1) 1, p1 0, p1 1, p2 0 0, p2 0 1, p2 1 0, p2 1 1]

private theorem wit_lp {S : Measure (E 2)} {y : ℕ → Lp ℝ 2 S} {z : Lp ℝ 2 S}
    (hy : Tendsto (fun j => eLpNorm (⇑(y j) - ⇑z) 2 S) atTop (𝓝 0)) : Tendsto y atTop (𝓝 z) :=
  Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _ |>.2 hy

omit [CompleteSpace V] in
private theorem wit_tendsto (h : H1 Ω V) {A : Type*} {l : Filter A} {y : A → V} {z : V}
    (h1 : Tendsto (fun j => h.J (y j)) l (𝓝 (h.J z)))
    (h2 : ∀ i, Tendsto (fun j => h.G i (y j)) l (𝓝 (h.G i z))) :
    Tendsto y l (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h1 ⊢
  have h3 : Tendsto (fun j => ‖h.J (y j) - h.J z‖ ^ 2 + ∑ i, ‖h.G i (y j) - h.G i z‖ ^ 2) l
      (𝓝 (0 ^ 2 + ∑ _i : Fin 2, 0 ^ 2)) := by
    refine (h1.pow 2).add (tendsto_finsetSum _ fun i _ => ?_)
    exact (tendsto_iff_norm_sub_tendsto_zero.1 (h2 i)).pow 2
  have h4 := h3.sqrt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    add_zero, Real.sqrt_zero] at h4
  refine h4.congr fun j => ?_
  rw [← Real.sqrt_sq (norm_nonneg (y j - z)), enl_norm h]
  simp only [map_sub]

omit [CompleteSpace V] in
/-- A Sobolev witness family of order one is an element of the space. -/
private theorem of_wit (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {ζ : E 2 → ℝ}
    {D : (Fin 2 → ℕ) → E 2 → ℝ} (hζ : IsSobolevWitness 1 2 Ω ζ D) :
    ∃ z : V, h.J z =ᵐ[volume.restrict Ω] ζ ∧
      (∀ i, h.G i z =ᵐ[volume.restrict Ω] D (Pi.single i 1)) ∧
      ENNReal.ofReal ‖z‖ ≤ witnessSobolevNorm 1 2 Ω D ∧
      ∀ g, IsTraceOn 2 Ω ζ D g → h.Tr z =ᵐ[surfaceMeasure Ω] g := by
  have hU : IsOpen Ω := hΩ.2.2.1
  obtain ⟨z, hz, hzG⟩ := h.full ζ (fun i => D (Pi.single i 1)) hζ.1
    (fun i => (hζ.2 (Pi.single i 1) (by simp)).1) (fun i φ hφ => by
      have h1 := (hζ.2 (Pi.single i 1) (by simp)).2.2.2 φ hφ
      rw [dn_mixed] at h1
      rw [h1]; simp)
  refine ⟨z, hz, hzG, ?_, fun g hg => ?_⟩
  · -- the witness of order zero
    have h0 : D 0 =ᵐ[volume.restrict Ω] ζ := by
      have h1 := hζ.2 0 (by simp)
      have hU : IsOpen Ω := hU
      have h2 : ∀ᵐ x, x ∈ Ω → (ζ - D 0) x = 0 := by
        refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
          (h1.2.1.sub h1.2.2.1) fun φ hφ hφc hφs => ?_
        have h3 := h1.2.2.2 φ ⟨hφ, hφc, hφs⟩
        have h5 : MemLp φ 2 (volume.restrict Ω) :=
          (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
        have h4 : ∫ x in Ω, φ x • (ζ - D 0) x = 0 := by
          have h6 : ∀ x, φ x • (ζ - D 0) x = ζ x * φ x - D 0 x * φ x := fun x => by
            simp only [Pi.sub_apply, smul_eq_mul]; ring
          simp only [h6]
          have h7 : Integrable (fun x => ζ x * φ x) (volume.restrict Ω) := hζ.1.integrable_mul h5
          have h8 : Integrable (fun x => D 0 x * φ x) (volume.restrict Ω) := h1.1.integrable_mul h5
          rw [integral_sub h7 h8]
          rw [wit_mixed] at h3
          simp only [Pi.zero_apply, Function.iterate_zero, id_eq, Finset.sum_const_zero, pow_zero,
            one_mul] at h3
          rw [h3, sub_self]
        rw [← h4, setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφs h), zero_smul]
      rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
      filter_upwards [h2] with x hx hxU
      exact (sub_eq_zero.1 (hx hxU)).symm
    have hle : ‖z‖ ≤ ‖h.J z‖ + ∑ i, ‖h.G i z‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [enl_norm h z]
      simp only [Fin.sum_univ_two]
      nlinarith [norm_nonneg (h.J z), norm_nonneg (h.G 0 z), norm_nonneg (h.G 1 z),
        mul_nonneg (norm_nonneg (h.J z)) (norm_nonneg (h.G 0 z)),
        mul_nonneg (norm_nonneg (h.J z)) (norm_nonneg (h.G 1 z)),
        mul_nonneg (norm_nonneg (h.G 0 z)) (norm_nonneg (h.G 1 z))]
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    have hs : ({0, Pi.single 0 1, Pi.single 1 1} : Finset (Fin 2 → ℕ)) ⊆
        CylinderSobolev.multiIndices 2 1 := by decide
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hs)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      eLpNorm_congr_ae (h0.trans hz.symm), eLpNorm_congr_ae (hzG 0).symm,
      eLpNorm_congr_ae (hzG 1).symm, ← Lp.eNorm_def, ← Lp.eNorm_def, ← Lp.eNorm_def,
      ENNReal.ofReal_add (norm_nonneg _) (by positivity), Fin.sum_univ_two,
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm]
  · obtain ⟨hgm, ψ, hψ, hψ1, hψ2, hψ3⟩ := hg
    choose y hy1 hy2 hy3 using fun j => h.test (ψ j) ⟨(hψ j).1, (hψ j).2, subset_univ _⟩
    have hlim : Tendsto y atTop (𝓝 z) := by
      refine wit_tendsto h ?_ fun i => ?_
      · refine wit_lp (hψ1.congr fun j => ?_)
        exact eLpNorm_congr_ae ((hy1 j).symm.sub hz.symm)
      · refine wit_lp ((hψ2 i).congr fun j => ?_)
        exact eLpNorm_congr_ae ((hy2 j i).symm.sub (hzG i).symm)
    have h1 := (h.Tr.continuous.tendsto z).comp hlim
    have h2 : Tendsto (fun j => h.Tr (y j)) atTop (𝓝 (hgm.toLp g)) := by
      refine wit_lp (hψ3.congr fun j => ?_)
      exact eLpNorm_congr_ae ((hy3 j).symm.sub hgm.coeFn_toLp.symm)
    rw [tendsto_nhds_unique h1 h2]
    exact hgm.coeFn_toLp

private theorem wit_lp' {S : Measure (E 2)} {y : ℕ → Lp ℝ 2 S} {z : Lp ℝ 2 S}
    (hy : Tendsto y atTop (𝓝 z)) : Tendsto (fun j => eLpNorm (⇑(y j) - ⇑z) 2 S) atTop (𝓝 0) :=
  Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _ |>.1 hy

omit [CompleteSpace V] in
private theorem trace_of (h : H1 Ω V) (z : V) {ζ g : E 2 → ℝ} {D : (Fin 2 → ℕ) → E 2 → ℝ}
    (hζ : ζ =ᵐ[volume.restrict Ω] h.J z)
    (hD : ∀ i, D (Pi.single i 1) =ᵐ[volume.restrict Ω] h.G i z)
    (hg : g =ᵐ[surfaceMeasure Ω] h.Tr z) : IsTraceOn 2 Ω ζ D g := by
  have hc := h.dense z
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hc
  choose ψ hψ h1 h2 h3 using hy
  refine ⟨(memLp_congr_ae hg).2 (Lp.memLp _), ψ, fun j => ⟨(hψ j).1, (hψ j).2.1⟩, ?_,
    fun i => ?_, ?_⟩
  · refine ((wit_lp' ((h.J.continuous.tendsto z).comp hlim))).congr fun j => ?_
    exact eLpNorm_congr_ae ((h1 j).sub hζ.symm)
  · refine ((wit_lp' (((h.G i).continuous.tendsto z).comp hlim))).congr fun j => ?_
    exact eLpNorm_congr_ae ((h2 j i).sub (hD i).symm)
  · refine ((wit_lp' ((h.Tr.continuous.tendsto z).comp hlim))).congr fun j => ?_
    exact eLpNorm_congr_ae ((h3 j).sub hg.symm)

/-- Jointly measurable representatives. -/
private theorem exists_rep' {S : Measure (E 2)} [IsFiniteMeasure S] {T : ℝ} {F : ℝ → Lp ℝ 2 S}
    (hF : AEStronglyMeasurable F (tm T)) : ∃ f : ℝ → E 2 → ℝ, Measurable (Function.uncurry f) ∧
      ∀ᵐ t ∂(tm T), f t =ᵐ[S] F t := by
  obtain ⟨F₀, hF₀, hFF⟩ := hF
  have hn : StronglyMeasurable fun t => 1 + ‖F₀ t‖ := stronglyMeasurable_const.add hF₀.norm
  have hp : ∀ t, 0 < 1 + ‖F₀ t‖ := fun t => by positivity
  have hB : MemLp (fun t => (1 + ‖F₀ t‖)⁻¹ • F₀ t) 2 (tm T) := by
    refine MemLp.of_bound (hn.inv₀.smul hF₀).aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hp t).le, inv_mul_le_iff₀ (hp t)]
    linarith
  have : IsFiniteMeasure (tm T) := ⟨by simp⟩
  obtain ⟨f, hf, -, hfF⟩ :=
    NeumannToolkit.exists_rep hB
  refine ⟨fun t x => (1 + ‖F₀ t‖) * f t x, (hn.measurable.comp measurable_fst).mul hf, ?_⟩
  filter_upwards [hFF, hfF] with t h1 h2
  rw [h1]
  filter_upwards [h2, Lp.coeFn_smul (1 + ‖F₀ t‖)⁻¹ (F₀ t)] with x h3 h4
  rw [h3, h4, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hp t).ne']

/-- A function into `H¹(Ω)` is measurable when its values in `L²(Ω)` are. -/
private theorem meas_of_J (h : H1 Ω V) {T : ℝ} {g : ℝ → V}
    (hg : AEStronglyMeasurable (fun t => h.J (g t)) (tm T)) : AEStronglyMeasurable g (tm T) := by
  have hsep : TopologicalSpace.SeparableSpace (L2 Ω) := by
    have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
    have : IsSeparable (volume.restrict Ω) := inferInstance
    infer_instance
  have : SecondCountableTopology (L2 Ω) := UniformSpace.secondCountable_of_separable _
  -- the space is separable, since it embeds isometrically into a product
  let I : V → L2 Ω × (Fin 2 → L2 Ω) := fun v => (h.J v, fun i => h.G i v)
  have hI : Topology.IsInducing I := by
    have h1 : Continuous I := h.J.continuous.prodMk (continuous_pi fun i => (h.G i).continuous)
    refine Topology.isInducing_iff_nhds.2 fun x => le_antisymm h1.continuousAt.le_comap ?_
    have h2 : Tendsto I (comap I (𝓝 (I x))) (𝓝 (I x)) := tendsto_comap
    exact wit_tendsto (l := comap I (𝓝 (I x))) (y := id) h
      ((continuous_fst.tendsto _).comp h2)
      fun i => (((continuous_apply i).comp continuous_snd).tendsto _).comp h2
  have : SecondCountableTopology V := hI.secondCountableTopology
  borelize V
  let _ : MeasurableSpace ↥(L2 Ω) := borel _
  have : BorelSpace ↥(L2 Ω) := ⟨rfl⟩
  have hme : MeasurableEmbedding h.J := h.J.continuous.measurableEmbedding h.inj
  exact (hme.aemeasurable_comp_iff.1 hg.aemeasurable).aestronglyMeasurable

end

/-! ### The limit of the Galerkin solutions (continued) -/

section

variable [CompleteSpace V]

omit [CompleteSpace V] in
private theorem lmt_time {T c₀ : ℝ} (hT : 0 < T) {x : ℕ → ℝ → L2 Ω} {x' : ℝ → L2 Ω} {e : L2 Ω}
    (hx : lmt_SL (tm T) x x') {F : ℕ → ℝ → ℝ} {F' : ℝ → ℝ}
    (he : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ⟪e, x n t⟫ = c₀ + ∫ r in Ioc 0 t, F n r)
    (hl : lmt_T (tm T) F F') {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    (hsT : tsupport θ ⊆ Iio T) :
    -(∫ t in Ioo 0 T, deriv θ t * ⟪x' t, e⟫) - θ 0 * c₀ = ∫ t in Ioo 0 T, θ t * F' t := by
  obtain ⟨P, hP⟩ := hs.exists_bound_of_continuous hθ.continuous
  have hdc : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  obtain ⟨P', hP'⟩ := (hs.deriv).exists_bound_of_continuous hdc
  have h2 := (lmt_pair (lmt_SL.const (τ := tm T) e) hx.wl).2.2 _ P' hdc.aestronglyMeasurable hP'
  refine tendsto_nhds_unique ((h2.neg.sub_const (θ 0 * c₀)).congr' ?_)
    (hl.2.2 θ P hθ.continuous.aestronglyMeasurable hP)
  filter_upwards [he] with n a2
  rw [← lmt_ibp hT ((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 (hl.1 n)) a2 hθ hs hsT]
  simp only [real_inner_comm]

private theorem lmt_mu [IsFiniteMeasure (volume.restrict Ω)] {h : H1 Ω V} {G : Eig h.J}
    {M : Model 2}
    {T χ : ℝ} {Q : V → L2 Ω} (hQc : Continuous Q)
    (hQ : ∀ u, Q u =ᵐ[volume.restrict Ω] fun x => deriv M.Ψ (h.J u x))
    (hQb : ∀ S : ℝ, ∃ C : ℝ, ∀ u, ‖u‖ ≤ S → ‖Q u‖ ≤ C) {φ μ σ : ℕ → ℝ → V} {φ' μ' σ' : ℝ → V}
    {S : ℝ} (mφ : ∀ n, AEStronglyMeasurable (φ n) (tm T))
    (bφ : ∀ n, ∀ᵐ t ∂(tm T), ‖φ n t‖ ≤ S)
    (lφ : ∀ᵐ t ∂(tm T), Tendsto (fun n => φ n t) atTop (𝓝 (φ' t)))
    (sσ : lmt_SL (tm T) (fun n t => h.J (σ n t)) fun t => h.J (σ' t))
    (wμ : lmt_WL (tm T) μ μ')
    (he : ∀ i, ∀ᶠ n in atTop, ∀ᵐ t ∂(tm T),
      ⟪h.J (μ n t), G.e i⟫ = Fmu h M χ (φ n t) (σ n t) (G.w i)) :
    ∀ᵐ t ∂(tm T), ∀ ζ, ⟪h.J (μ' t), h.J ζ⟫ = Fmu h M χ (φ' t) (σ' t) ζ := by
  have key : ∀ i, ∀ᵐ t ∂(tm T), ⟪h.J (μ' t), G.e i⟫ - Fmu h M χ (φ' t) (σ' t) (G.w i) = 0 := by
    intro i
    obtain ⟨C, hC⟩ := hQb S
    have s2 := fun j => lmt_pair (lmt_SL.const (τ := tm T) (h.G j (G.w i)))
      (lmt_dct mφ bφ lφ |>.wl.map (h.G j))
    have c1 : lmt_SL (tm T) (fun (_ : ℕ) (_ : ℝ) => G.e i) fun _ => G.e i := lmt_SL.const _
    have hs : ∀ φ μ σ : V, 1 * (1 * ⟪h.J μ, G.e i⟫ + -M.A * ⟪Q φ, G.e i⟫) +
        1 * (1 * (-M.B * ⟪h.G 0 φ, h.G 0 (G.w i)⟫ + -M.B * ⟪h.G 1 φ, h.G 1 (G.w i)⟫) +
          χ * ⟪h.J σ, G.e i⟫) = ⟪h.J μ, G.e i⟫ - Fmu h M χ φ σ (G.w i) := fun φ μ σ => by
      rw [lmt_Fmu_eq hQ, G.J_w, Fin.sum_univ_two]
      ring
    refine lmt_T.zero (((((lmt_pair c1 (wμ.map h.J)).lin
      (lmt_pair c1 (lmt_img Q hQc hC mφ bφ lφ).wl) 1 (-M.A)).lin
        (((s2 0).lin (s2 1) (-M.B) (-M.B)).lin (lmt_pair c1 sσ.wl) 1 χ) 1 1)).congr
        (fun n => ae_of_all _ fun t => hs _ _ _) (ae_of_all _ fun t => hs _ _ _)) ?_
    filter_upwards [he i] with n hn
    exact hn.mono fun t ht => sub_eq_zero.2 ht
  have := G.countable
  filter_upwards [ae_all_iff.2 key] with t ht ζ
  let l : V →L[ℝ] ℝ := (innerSL ℝ (h.J (μ' t) - M.A • Q (φ' t) + χ • h.J (σ' t))).comp h.J -
    M.B • ∑ i, (innerSL ℝ (h.G i (φ' t))).comp (h.G i)
  have hl : ∀ ζ, l ζ = ⟪h.J (μ' t), h.J ζ⟫ - Fmu h M χ (φ' t) (σ' t) ζ := fun ζ => by
    rw [lmt_Fmu_eq hQ]
    simp only [l, sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_apply, inner_add_left, inner_sub_left, real_inner_smul_left, Fin.sum_univ_two,
      add_apply, smul_eq_mul]
    ring
  have h1 := hl ζ
  rw [lmt_dense G l fun i => by rw [hl, G.J_w]; exact ht i, zero_apply] at h1
  linarith

private theorem lmt_slice [IsFiniteMeasure (volume.restrict Ω)] {M : Model 2} {T : ℝ}
    (hM : DataAssumptions M Ω T) : ∃ γ : ℝ → L2 Ω, AEStronglyMeasurable γ (tm T) ∧
      ∀ᵐ t ∂(tm T), γ t =ᵐ[volume.restrict Ω] M.Γv t ∧ ∫ x in Ω, γ t x = 0 := by
  obtain ⟨h1, h2, -⟩ := hM
  have h3 : ∀ᵐ t ∂(tm T), slc (volume.restrict Ω) M.Γv t =ᵐ[volume.restrict Ω] M.Γv t := by
    filter_upwards [h2] with t ht
    rw [slc, dite_eq_left ht.1]
    exact ht.1.coeFn_toLp
  refine ⟨slc (volume.restrict Ω) M.Γv, aesm_of_inner fun k => ?_, ?_⟩
  · have h4 : volume.restrict (Ioo 0 T ×ˢ Ω) = (tm T).prod (volume.restrict Ω) := by
      rw [Measure.prod_restrict, Measure.volume_eq_prod]
    rw [h4] at h1
    have h5 : AEStronglyMeasurable (fun z : ℝ × E 2 => k z.2 * M.Γv z.1 z.2)
        ((tm T).prod (volume.restrict Ω)) :=
      ((Lp.aestronglyMeasurable k).comp_snd).mul h1
    refine h5.integral_prod_right'.congr ?_
    filter_upwards [h3] with t ht
    exact (inner_toFun (ae_eq_refl _) ht).symm
  · filter_upwards [h2, h3] with t a b
    exact ⟨b, (integral_congr_ae b).trans a.2⟩

private theorem lmt_vel (hΩ : IsBoundedC3Domain Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {h : H1 Ω V}
    (G : Eig h.J) {M : Model 2} {T K χ : ℝ} (hK : K ≠ 0) (hM : DataAssumptions M Ω T)
    {B : V →L[ℝ] V →L[ℝ] L2 Ω} (hB : lmt_M h B)
    {φ μ σ p : ℕ → ℝ → V} {v : ℕ → ℝ → Fin 2 → L2 Ω} {g : ℕ → ℝ → Fin 2 → V}
    {φ' μ' σ' : ℝ → V} {v' : ℝ → Fin 2 → L2 Ω} {g' : ℝ → Fin 2 → V}
    (hg : ∀ n, ∀ᵐ t ∂(tm T), Reg2 h (φ n t) (g n t))
    (hg' : ∀ᵐ t ∂(tm T), Reg2 h (φ' t) (g' t))
    (mg' : ∀ i, AEStronglyMeasurable (fun t => g' t i) (tm T))
    (sg : ∀ i z, lmt_SL (tm T) (fun n t => B (g n t i) z) fun t => B (g' t i) z)
    (wμ : lmt_WL (tm T) μ μ') (wσ : lmt_WL (tm T) σ σ')
    (wv : ∀ i, lmt_WL (tm T) (fun n t => v n t i) fun t => v' t i)
    (hD : ∀ n, ∀ᵐ t ∂(tm T), Darcy h K χ (M.Γv t) (φ n t) (μ n t) (σ n t) (p n t) (v n t)) :
    ∃ p' : ℝ → V, AEStronglyMeasurable p' (tm T) ∧
      ∀ᵐ t ∂(tm T), Darcy h K χ (M.Γv t) (φ' t) (μ' t) (σ' t) (p' t) (v' t) := by
  classical
  obtain ⟨N, hN⟩ := neumann_solver hΩ h
  obtain ⟨γ, mγ, hγ⟩ := lmt_slice hM
  have wm : lmt_WL (tm T) (fun n t => μ n t + χ • σ n t) fun t => μ' t + χ • σ' t := by
    simpa using wμ.add (wσ.map (χ • ContinuousLinearMap.id ℝ V))
  have wJ := wm.map h.J
  let F : ℝ → Fin 2 → L2 Ω := fun t i => B (μ' t + χ • σ' t) (g' t i)
  let p' : ℝ → V := fun t => N ((1 / K) • γ t, F t)
  have mF : ∀ i, AEStronglyMeasurable (fun t => F t i) (tm T) := fun i => by
    have h1 : Continuous fun z : V × V => B z.1 z.2 :=
      (B.continuous.comp continuous_fst).clm_apply continuous_snd
    exact h1.comp_aestronglyMeasurable (wm.2.1.aestronglyMeasurable.prodMk (mg' i))
  have mp : AEStronglyMeasurable p' (tm T) := by
    have h1 : ∀ t, p' t = N.comp (ContinuousLinearMap.inl ℝ (L2 Ω) (Fin 2 → L2 Ω))
        ((1 / K) • γ t) + ∑ i, N.comp ((ContinuousLinearMap.inr ℝ (L2 Ω) (Fin 2 → L2 Ω)).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => L2 Ω) i)) (F t i) := fun t => by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.single_apply, ← map_sum, ← map_add]
      refine congrArg N (Prod.ext ?_ ?_)
      · simp
      · simp only [Prod.snd_add, Prod.snd_sum, zero_add]
        exact (Finset.univ_sum_single (F t)).symm
    simp only [funext h1]
    refine ((ContinuousLinearMap.continuous _).comp_aestronglyMeasurable
      (mγ.const_smul (1 / K))).add ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    exact (ContinuousLinearMap.continuous _).comp_aestronglyMeasurable (mF i)
  have hp : ∀ᵐ t ∂(tm T), (∫ x in Ω, h.J (p' t) x = 0) ∧
      ∀ ζ, ∑ i, ⟪h.G i (p' t), h.G i ζ⟫ = 1 / K * ⟪γ t, h.J ζ⟫ + ∑ i, ⟪F t i, h.G i ζ⟫ := by
    filter_upwards [hγ] with t ht
    have h1 := hN ((1 / K) • γ t) (F t)
    refine ⟨h1.1, fun ζ => ?_⟩
    rw [h1.2 ?_ ζ, real_inner_smul_left]
    rw [integral_congr_ae (Lp.coeFn_smul (1 / K) (γ t))]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, ht.2, mul_zero]
  have key : ∀ (i : G.ι) (l : Fin 2), ∀ᵐ t ∂(tm T),
      ⟪v' t l, G.e i⟫ = ⟪-(K • (h.G l (p' t) - F t l)), G.e i⟫ := by
    intro i l
    obtain ⟨y, hy0⟩ : ∃ y : Fin 2 → V, y = Pi.single l (G.w i) := ⟨_, rfl⟩
    obtain ⟨q, z, hy, hz⟩ := lmt_test hΩ h y
    have hyv : ∀ w : Fin 2 → L2 Ω, ∑ j, ⟪w j, h.J (y j)⟫ = ⟪w l, G.e i⟫ := by
      intro w
      rw [Finset.sum_eq_single l]
      · rw [hy0, Pi.single_eq_same, G.J_w]
      · intro j _ hj
        rw [hy0, Pi.single_eq_of_ne hj, map_zero, inner_zero_right]
      · intro hl
        exact absurd (Finset.mem_univ l) hl
    have P := fun j => lmt_pair (sg j (z j)) wJ
    have T1 := (lmt_pair (lmt_SL.const (τ := tm T) (G.e i)) (wv l)).lin
      ((P 0).lin (P 1) 1 1) 1 (-K)
    have en : ∀ n, (fun t => 1 * ⟪v n t l, G.e i⟫ + -K *
        (1 * ⟪h.J (μ n t + χ • σ n t), B (g n t 0) (z 0)⟫ +
          1 * ⟪h.J (μ n t + χ • σ n t), B (g n t 1) (z 1)⟫)) =ᵐ[tm T]
        fun t => -⟪γ t, h.J q⟫ := fun n => by
      filter_upwards [hD n, hg n, hγ] with t a1 a2 a3
      obtain ⟨-, b2, b3⟩ := (lmt_darcy_iff hB a3.1 a2 (v n t)).1 a1
      have := lmt_darcy_id hB hK b2 b3 hy hz
      rw [hyv, Fin.sum_univ_two] at this
      linarith
    have e' := (T1.lin (lmt_T.const ((T1.1 0).congr (en 0))) 1 (-1)).zero
      (Eventually.of_forall fun n => (en n).mono fun t ht => by
        simp only at ht ⊢
        rw [ht]
        simp)
    filter_upwards [e', hp, hg'] with t a1 a2 a3
    have h1 := lmt_darcy_id (v := fun i => -(K • (h.G i (p' t) - F t i))) hB hK a2.2
      (fun _ => rfl) hy hz
    rw [hyv, Fin.sum_univ_two] at h1
    simp only [Pi.zero_apply] at a1
    linarith
  refine ⟨p', mp, ?_⟩
  have := G.countable
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i), hp, hg', hγ] with t a1 a2 a3 a4
  exact (lmt_darcy_iff hB a4.1 a3 (v' t)).2 ⟨a2.1, a2.2, fun l => lmt_ext G fun i => a1 i l⟩

end

section

variable [CompleteSpace V]

private theorem lmt_cont {X : Type*} [NormedAddCommGroup X] {T : ℝ} {f : ℝ → X}
    (hf : ContinuousOn f (Icc 0 T)) : MemLp f 2 (tm T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t (Ioo_subset_Icc_self ht)

omit [CompleteSpace V] in
private theorem lmt_bounds {h : H1 Ω V} {G : Eig h.J} {M : Model 2} {K χ b T C₀ : ℝ} (hK : 0 < K)
    (hb : 0 < b) {s : Finset G.ι} {φ μ σ p : ℝ → V} {v : ℝ → Fin 2 → L2 Ω}
    (hS : GSol h G M K χ b T C₀ s φ μ σ p v) :
    ∫ t in Ioo 0 T, ‖μ t‖ ^ 2 ≤ C₀ ∧ ∫ t in Ioo 0 T, ‖σ t‖ ^ 2 ≤ C₀ ∧
      ∀ i, ∫ t in Ioo 0 T, ‖v t i‖ ^ 2 ≤ K * C₀ := by
  have m1 := (lmt_cont hS.μ_cont).norm.integrable_sq
  have m2 := (lmt_cont hS.σ_cont).norm.integrable_sq
  have m3 := fun i => (hS.v_memLp i).norm.integrable_sq
  have m4 : Integrable (fun t => ‖h.Tr (σ t)‖ ^ 2) (tm T) :=
    (h.Tr.comp_memLp' (lmt_cont hS.σ_cont)).norm.integrable_sq
  have hi : Integrable (fun t => ‖μ t‖ ^ 2 + ‖σ t‖ ^ 2 + 1 / K * ∑ i, ‖v t i‖ ^ 2 +
      b * ‖h.Tr (σ t)‖ ^ 2) (tm T) :=
    ((m1.add m2).add ((integrable_finsetSum _ fun i _ => m3 i).const_mul _)).add
      (m4.const_mul _)
  have key : ∀ {f : ℝ → ℝ}, Integrable f (tm T) → (∀ t, f t ≤ ‖μ t‖ ^ 2 + ‖σ t‖ ^ 2 +
      1 / K * ∑ i, ‖v t i‖ ^ 2 + b * ‖h.Tr (σ t)‖ ^ 2) → ∫ t in Ioo 0 T, f t ≤ C₀ :=
    fun hf hle => (integral_mono hf hi hle).trans hS.int_bd
  refine ⟨key m1 fun t => ?_, key m2 fun t => ?_, fun i => ?_⟩
  · linarith [sq_nonneg ‖σ t‖, (by positivity : 0 ≤ 1 / K * ∑ i, ‖v t i‖ ^ 2),
      (by positivity : 0 ≤ b * ‖h.Tr (σ t)‖ ^ 2)]
  · linarith [sq_nonneg ‖μ t‖, (by positivity : 0 ≤ 1 / K * ∑ i, ‖v t i‖ ^ 2),
      (by positivity : 0 ≤ b * ‖h.Tr (σ t)‖ ^ 2)]
  · have h1 := key ((m3 i).const_mul (1 / K)) fun t => by
      have h2 := Finset.single_le_sum (f := fun i => ‖v t i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ i)
      linarith [sq_nonneg ‖μ t‖, sq_nonneg ‖σ t‖, (by positivity : 0 ≤ b * ‖h.Tr (σ t)‖ ^ 2),
        mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / K)]
    rwa [integral_const_mul, one_div, inv_mul_le_iff₀ hK] at h1

omit [CompleteSpace V] in
private theorem lmt_Fsig_eq [IsFiniteMeasure (volume.restrict Ω)] {h : H1 Ω V}
    (M : Model 2) (χ b : ℝ) (φ μ σ : V) (v : Fin 2 → L2 Ω) {β : E 2 → ℝ}
    {β' : Lp ℝ 2 (surfaceMeasure Ω)} (hβ : β' =ᵐ[surfaceMeasure Ω] β) (w : V) :
    Fsig h M χ b φ μ σ v β w =
      lmt_F h M.n (fun a c => -M.ΛS a c) (fun a c => -M.ΘS a c) φ σ μ (M.D • σ - χ • φ) σ v w +
        (b * ⟪β', h.Tr w⟫ - b * ⟪h.Tr σ, h.Tr w⟫) := by
  rw [Fsig, lmt_F]
  congr 1
  · refine integral_congr_ae ?_
    have h1 : ∀ i, h.G i (M.D • σ - χ • φ) =ᵐ[volume.restrict Ω]
        fun x => M.D * h.G i σ x - χ * h.G i φ x := fun i => by
      rw [map_sub, map_smul, map_smul]
      filter_upwards [Lp.coeFn_sub (M.D • h.G i σ) (χ • h.G i φ), Lp.coeFn_smul M.D (h.G i σ),
        Lp.coeFn_smul χ (h.G i φ)] with x a b c
      rw [a, Pi.sub_apply, b, c]
      rfl
    filter_upwards [h1 0, h1 1] with x a c
    simp only [Fin.sum_univ_two, a, c, Model.S]
    ring
  · rw [enl_pair, enl_pair, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((lmt_int _ _).const_mul _) ((lmt_int _ _).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [hβ] with x hx
    rw [hx]
    ring

private theorem lmt_reg (hΩ : IsBoundedC3Domain Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {h : H1 Ω V}
    {M : Model 2} {T χ S : ℝ} (hB0 : M.B ≠ 0) {Q : V → L2 Ω} (hQc : Continuous Q)
    (hQ : ∀ u, Q u =ᵐ[volume.restrict Ω] fun x => deriv M.Ψ (h.J u x))
    (hQb : ∀ S : ℝ, ∃ C : ℝ, ∀ u, ‖u‖ ≤ S → ‖Q u‖ ≤ C) {φ μ σ : ℝ → V}
    (mφ : AEStronglyMeasurable φ (tm T)) (bφ : ∀ᵐ t ∂(tm T), ‖φ t‖ ≤ S)
    (mμ : MemLp μ 2 (tm T)) (mσ : MemLp σ 2 (tm T))
    (he : ∀ᵐ t ∂(tm T), ∀ ζ, ⟪h.J (μ t), h.J ζ⟫ = Fmu h M χ (φ t) (σ t) ζ) :
    ∃ g : ℝ → Fin 2 → V, (∀ᵐ t ∂(tm T), Reg2 h (φ t) (g t)) ∧
      ∀ i, MemLp (fun t => g t i) 2 (tm T) := by
  classical
  obtain ⟨C, hC0, hC⟩ := h2_reg hΩ h
  obtain ⟨P, hP⟩ := hQb S
  let F : ℝ → L2 Ω := fun t => (1 / M.B) • (h.J (μ t) - M.A • Q (φ t) + χ • h.J (σ t))
  have mQ : MemLp (fun t => Q (φ t)) 2 (tm T) :=
    MemLp.of_bound (hQc.comp_aestronglyMeasurable mφ) P (bφ.mono fun t ht => hP _ ht)
  have mF : MemLp F 2 (tm T) :=
    (((h.J.comp_memLp' mμ).sub (mQ.const_smul M.A)).add
      ((h.J.comp_memLp' mσ).const_smul χ)).const_smul (1 / M.B)
  have h1 : ∀ᵐ t ∂(tm T), ∃ g : Fin 2 → V, Reg2 h (φ t) g ∧
      ∀ i, ‖g i‖ ≤ C * (‖F t‖ + ‖h.J (φ t)‖) := by
    filter_upwards [he] with t ht
    refine hC _ _ fun ζ => ?_
    have h2 := ht ζ
    rw [lmt_Fmu_eq hQ] at h2
    simp only [F, real_inner_smul_left, inner_add_left, inner_sub_left]
    field_simp
    linarith
  obtain ⟨g, h2⟩ : ∃ g : ℝ → Fin 2 → V, ∀ᵐ t ∂(tm T), Reg2 h (φ t) (g t) ∧
      ∀ i, ‖g t i‖ ≤ C * (‖F t‖ + ‖h.J (φ t)‖) :=
    ⟨fun t => Classical.epsilon _, h1.mono fun t ht => Classical.epsilon_spec ht⟩
  refine ⟨g, h2.mono fun t ht => ht.1, fun i => ?_⟩
  have m1 : AEStronglyMeasurable (fun t => g t i) (tm T) := by
    refine meas_of_J h (((h.G i).continuous.comp_aestronglyMeasurable mφ).congr ?_)
    filter_upwards [h2] with t ht
    exact (ht.1 i).symm
  have m2 : MemLp (fun t => C * (‖F t‖ + ‖h.J (φ t)‖)) 2 (tm T) :=
    (mF.norm.add (h.J.comp_memLp' (MemLp.of_bound mφ S bφ)).norm).const_mul C
  refine m2.mono m1 ?_
  filter_upwards [h2] with t ht
  exact (ht.2 i).trans (le_abs_self _)

private theorem limit_exists (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) (M : Model 2)
    {T : ℝ}
    (hT : 0 < T) (hM : DataAssumptions M Ω T) (φ₀ : V)
    (hφ₀ : h.J φ₀ =ᵐ[volume.restrict Ω] M.φ₀) (χ₁ L C₀ K χ b : ℝ)
    (hc : CoefficientAssumptions M χ₁) (hP : Par M χ₁ L K χ b)
    (hS : ∀ s : Finset G.ι, (∀ i, G.lam i = 1 → i ∈ s) →
        ∃ (φ μ σ p : ℝ → V) (v : ℝ → Fin 2 → L2 Ω), GSol h G M K χ b T C₀ s φ μ σ p v) :
    ∃ (φ μ σ p : ℝ → V) (v : ℝ → Fin 2 → L2 Ω), WSol h G M K χ b T C₀ φ μ σ p v := by
  classical
  have _ := hφ₀
  obtain ⟨fm1, fm2, -, -⟩ := finite_measures hΩ
  let s : ℕ → Finset G.ι := fun n => (G.finite (n + 1)).toFinset
  have hs1 : ∀ n i, G.lam i = 1 → i ∈ s n := fun n i hi => by
    simp only [s, Set.Finite.mem_toFinset, mem_ofPred_eq, hi]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hs : ∀ i, ∀ᶠ n in atTop, i ∈ s n := fun i => by
    obtain ⟨N, hN⟩ := exists_nat_ge (G.lam i)
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [s, Set.Finite.mem_toFinset, mem_ofPred_eq]
    have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    linarith
  choose φ₁ μ₁ σ₁ p₁ v₁ hS₁ using fun n => hS (s n) (hs1 n)
  obtain ⟨ψ, φ', μ', σ', v', hψ, mφ', mμ', mσ', mv', lφ, lσ, lG, lσ4, wμ, wσ, wv, bφ', bσ', -,
    iμ, iσ, iv, itr⟩ := gal_compact hΩ h G M hT hM χ₁ L C₀ K χ b hc hP s hs φ₁ μ₁ σ₁ p₁ v₁ hS₁
  have hG := fun n => hS₁ (ψ n)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ → V, ∀ n, φ₁ (ψ n) = φ n := ⟨_, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → ℝ → V, ∀ n, μ₁ (ψ n) = μ n := ⟨_, fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ → V, ∀ n, σ₁ (ψ n) = σ n := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ → V, ∀ n, p₁ (ψ n) = p n := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ → Fin 2 → L2 Ω, ∀ n, v₁ (ψ n) = v n := ⟨_, fun _ => rfl⟩
  simp only [hφ, hμ, hσ, hp, hv] at hG lφ lσ lG lσ4 wμ wσ wv
  have hs' : ∀ i, ∀ᶠ n in atTop, i ∈ s (ψ n) := fun i => hψ.tendsto_atTop.eventually (hs i)
  have hbd := fun n => lmt_bounds hP.K_pos hP.b_pos (hG n)
  have Wμ : lmt_WL (tm T) μ μ' :=
    ⟨fun n => lmt_cont (hG n).μ_cont, mμ', ⟨C₀, fun n => (hbd n).1⟩, wμ⟩
  have Wσ : lmt_WL (tm T) σ σ' :=
    ⟨fun n => lmt_cont (hG n).σ_cont, mσ', ⟨C₀, fun n => (hbd n).2.1⟩, wσ⟩
  have Wv : ∀ i, lmt_WL (tm T) (fun n t => v n t i) fun t => v' t i := fun i =>
    ⟨fun n => (hG n).v_memLp i, mv' i, ⟨K * C₀, fun n => (hbd n).2.2 i⟩, wv i⟩
  clear wμ wσ wv hS₁
  have hIoo : ∀ {P : ℝ → Prop}, (∀ t ∈ Icc 0 T, P t) → ∀ᵐ t ∂(tm T), P t := fun hP' =>
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hP' t (Ioo_subset_Icc_self ht)
  have bφ : ∀ n, ∀ᵐ t ∂(tm T), ‖φ n t‖ ≤ √C₀ := fun n => hIoo fun t ht =>
    Real.le_sqrt_of_sq_le (by linarith [(hG n).bd t ht, sq_nonneg ‖h.J (σ n t)‖])
  have bσ : ∀ n, ∀ᵐ t ∂(tm T), ‖h.J (σ n t)‖ ≤ √C₀ := fun n => hIoo fun t ht =>
    Real.le_sqrt_of_sq_le (by linarith [(hG n).bd t ht, sq_nonneg ‖φ n t‖])
  have mφ : ∀ n, AEStronglyMeasurable (φ n) (tm T) := fun n =>
    (lmt_cont (hG n).φ_cont).aestronglyMeasurable
  have mσ : ∀ n, AEStronglyMeasurable (σ n) (tm T) := fun n => (Wσ.1 n).aestronglyMeasurable
  have Sφ : lmt_SL (tm T) φ φ' := lmt_dct mφ bφ lφ
  have SJφ := lmt_img h.J h.J.continuous (fun u hu => (sob_J_le h u).trans hu) mφ bφ lφ
  have SJσ : lmt_SL (tm T) (fun n t => h.J (σ n t)) fun t => h.J (σ' t) :=
    lmt_dct (fun n => h.J.continuous.comp_aestronglyMeasurable (mσ n)) bσ lσ
  obtain ⟨B, hB⟩ := lmt_mulB hΩ h
  obtain ⟨Q, hQc, hQ, hQb⟩ := lmt_Q hΩ h hc
  have hAB : 0 < M.B := hc.2.1
  have Eμ := lmt_mu (G := G) (χ := χ) hQc hQ hQb mφ bφ lφ SJσ Wμ fun i => by
    filter_upwards [hs' i] with n hn
    exact hIoo fun t ht => (hG n).eq_μ i hn t ht
  have bφ1 : ∀ᵐ t ∂(tm T), ‖φ' t‖ ≤ √C₀ := bφ'.mono fun t ht => Real.le_sqrt_of_sq_le ht
  obtain ⟨g', hg', mg'⟩ := lmt_reg hΩ hAB.ne' hQc hQ hQb mφ' bφ1 mμ' mσ' Eμ
  choose γ hγ using fun i => (eig_reg hΩ h G i).1
  let g : ℕ → ℝ → Fin 2 → V := fun n t j =>
    ∑ i ∈ s (ψ n), ⟪G.e i, h.J (φ n t)⟫ • γ i j
  have hg : ∀ n, ∀ t ∈ Icc 0 T, Reg2 h (φ n t) (g n t) := fun n t ht j => by
    have h1 := lmt_span G _ ((hG n).φ_span t ht)
    conv_rhs => rw [h1]
    simp only [g, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hγ i j]
  have mg : ∀ n j, MemLp (fun t => g n t j) 2 (tm T) := fun n j => by
    refine lmt_cont (continuousOn_finsetSum _ fun i _ => ContinuousOn.smul ?_ continuousOn_const)
    exact continuousOn_const.inner (𝕜 := ℝ) (h.J.continuous.comp_continuousOn (hG n).φ_cont)
  have sg : ∀ i z, lmt_SL (tm T) (fun n t => B (g n t i) z) fun t => B (g' t i) z := by
    intro i z
    refine lmt_SL4 hB (u := fun n t => g n t i) (u' := fun t => g' t i) (fun n => mg n i) (mg' i)
      ((lG i).congr fun n => ?_) z
    refine integral_congr_ae ?_
    filter_upwards [hIoo (hg n), hg'] with t a1 a2
    rw [← lmt_B_sq hB]
    congr 1
    refine integral_congr_ae ?_
    rw [map_sub, a1 i, a2 i]
    filter_upwards [Lp.coeFn_sub (h.G i (φ n t)) (h.G i (φ' t))] with x hx
    rw [hx, Pi.sub_apply]
  have sσ : ∀ z, lmt_SL (tm T) (fun n t => B (σ n t) z) fun t => B (σ' t) z := by
    intro z
    refine lmt_SL4 hB Wσ.1 mσ' (lσ4.congr fun n => ?_) z
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [← lmt_B_sq hB]
    congr 1
    refine integral_congr_ae ?_
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (h.J (σ n t)) (h.J (σ' t))] with x hx
    rw [hx, Pi.sub_apply]
  have sφ := fun z => lmt_img (B.flip z) (B.flip z).continuous (fun u hu =>
    ((B.flip z).le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) mφ bφ lφ
  obtain ⟨p', mp', hD⟩ := lmt_vel hΩ G (p := p) hP.K_pos.ne' hM hB
    (fun n => hIoo (hg n)) hg' (fun i => (mg' i).aestronglyMeasurable) sg Wμ Wσ Wv
    fun n => (hG n).darcy
  obtain ⟨-, -, -, -, cm, cn, ⟨m₀, m₁, n₀, n₁, m0, -, n0, -, hmn⟩, cΛφ, cΘφ, cΛS, cΘS, -, -,
    R₀, R₁, R₂, hR₀, -, -, hΘ, -⟩ := hc
  have bJφ : ∀ n, ∀ᵐ t ∂(tm T), ‖h.J (φ n t)‖ ≤ √C₀ := fun n =>
    (bφ n).mono fun t ht => (sob_J_le h _).trans ht
  have lJφ : ∀ᵐ t ∂(tm T), Tendsto (fun n => h.J (φ n t)) atTop (𝓝 (h.J (φ' t))) := by
    filter_upwards [lφ] with t ht using (h.J.continuous.tendsto _).comp ht
  have F1 := fun i => lmt_F_lim (τ := tm T) hB cm (k := m₁) (R := R₀)
    (fun t => by rw [abs_of_nonneg (m0.le.trans (hmn t).1)]; exact (hmn t).2.1) cΛφ cΘφ
    (fun a c => (hΘ a c).2.2.2.1) (fun a c => (hΘ a c).2.1) (G.w i) (hγ i) mφ mσ bJφ bσ lJφ lσ
    Wμ Wμ Wv fun j => sφ (γ i j)
  have WX : lmt_WL (tm T) (fun n t => M.D • σ n t - χ • φ n t)
      fun t => M.D • σ' t - χ • φ' t := by
    simpa [← sub_eq_add_neg] using (Wσ.map (M.D • ContinuousLinearMap.id ℝ V)).add
      (Sφ.wl.map ((-χ) • ContinuousLinearMap.id ℝ V))
  have F2 := fun i => lmt_F_lim (τ := tm T) hB cn (k := n₁) (R := R₀)
    (Λ := fun a c => -M.ΛS a c) (Θ := fun a c => -M.ΘS a c)
    (fun t => by rw [abs_of_nonneg (n0.le.trans (hmn t).2.2.1)]; exact (hmn t).2.2.2) cΛS.neg
    cΘS.neg (fun a c => by rw [abs_neg]; exact (hΘ a c).2.2.2.2)
    (fun a c => by rw [abs_neg]; exact (hΘ a c).2.2.1) (G.w i) (hγ i) mφ mσ bJφ bσ lJφ lσ
    Wμ WX Wv fun j => sσ (γ i j)
  have hβ : ∀ᵐ t ∂(tm T), MemLp (M.σInfty t) 2 (surfaceMeasure Ω) := by
    obtain ⟨-, -, -, hm, hfin, -⟩ := hM
    have h1 : AEMeasurable (fun t => eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω)) (tm T) := by
      by_contra hne
      rw [eLpNorm_of_not_aestronglyMeasurable fun H => hne H.aemeasurable] at hfin
      exact lt_irrefl _ hfin
    have h4 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) (by simp) (by simp) hfin
    filter_upwards [ae_lt_top' (h1.pow_const 2) (by simpa using h4.ne)] with t ht
    by_contra hne
    have h5 : eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω) = ⊤ :=
      top_le_iff.1 (not_lt.1 (mt (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hne))
    simp [h5] at ht
  let β' : ℝ → Lp ℝ 2 (surfaceMeasure Ω) := fun t =>
    if H : MemLp (M.σInfty t) 2 (surfaceMeasure Ω) then H.toLp _ else 0
  have hβ' : ∀ᵐ t ∂(tm T), β' t =ᵐ[surfaceMeasure Ω] M.σInfty t := by
    filter_upwards [hβ] with t ht
    simp only [β', dite_eq_left ht]
    exact ht.coeFn_toLp
  have F3 : ∀ i, lmt_T (tm T) (fun n t => Fsig h M χ b (φ n t) (μ n t) (σ n t) (v n t)
      (M.σInfty t) (G.w i)) fun t => Fsig h M χ b (φ' t) (μ' t) (σ' t) (v' t) (M.σInfty t)
        (G.w i) := fun i => by
    have Pt := lmt_pair (lmt_SL.const (τ := tm T) (h.Tr (G.w i))) (Wσ.map h.Tr)
    have iβ : Integrable (fun t => b * ⟪β' t, h.Tr (G.w i)⟫) (tm T) := by
      obtain ⟨n, hn⟩ := (hs' i).exists
      refine ((((hG n).Fσ_int i hn).mono_set Ioo_subset_Ioc_self |>.sub ((F2 i).1 n)).add
        ((Pt.1 n).const_mul b)).congr ?_
      filter_upwards [hβ'] with t ht
      simp only [Pi.add_apply, Pi.sub_apply, lmt_Fsig_eq M χ b _ _ _ _ ht]
      ring
    refine ((F2 i).lin ((lmt_T.const iβ).lin Pt 1 (-b)) 1 1).congr (fun n => ?_) ?_ <;>
    · filter_upwards [hβ'] with t ht
      rw [lmt_Fsig_eq M χ b _ _ _ _ ht]
      ring
  refine ⟨φ', μ', σ', p', v', mφ', mp', mμ', mσ', mv', bφ', bσ', iμ, iσ, iv, itr, Eμ, hD,
    fun i => (F1 i).2.1, fun i => (F3 i).2.1, fun i θ h1 h2 h3 => ?_, fun i θ h1 h2 h3 => ?_⟩
  · exact lmt_time hT SJφ ((hs' i).mono fun n hn => (hG n).eq_φ i hn) (F1 i) h1 h2 h3
  · exact lmt_time hT SJσ ((hs' i).mono fun n hn => (hG n).eq_σ i hn) (F3 i) h1 h2 h3

end

/-! ### `H³` regularity of the Neumann problem -/

section

variable [CompleteSpace V]

/-- Multiplication by a continuous function on `L²(Ω)`. -/
private theorem h3r_mulL (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω) {a : E 2 → ℝ}
    (ha : Continuous a) :
    ∃ A : L2 Ω →L[ℝ] L2 Ω, ∀ x, A x =ᵐ[volume.restrict Ω] fun y => a y * x y := by
  obtain ⟨R, hR⟩ := (hb.isCompact_closure.exists_bound_of_continuousOn ha.continuousOn)
  have hR' : ∀ᵐ y ∂(volume.restrict Ω), ‖a y‖ ≤ R := by
    filter_upwards [ae_restrict_mem hm] with y hy using hR y (subset_closure hy)
  have hmem : ∀ x : L2 Ω, MemLp (fun y => a y * x y) 2 (volume.restrict Ω) := fun x => by
    refine MemLp.of_le_mul (c := |R|) (Lp.memLp x)
      (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)) ?_
    filter_upwards [hR'] with y h2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h2.trans (le_abs_self R)) (norm_nonneg _)
  let A₀ : L2 Ω →ₗ[ℝ] L2 Ω :=
    { toFun := fun x => (hmem x).toLp _
      map_add' := fun x y => by
        refine Lp.ext ?_
        filter_upwards [(hmem (x + y)).coeFn_toLp, (hmem x).coeFn_toLp, (hmem y).coeFn_toLp,
          Lp.coeFn_add ((hmem x).toLp _) ((hmem y).toLp _), Lp.coeFn_add x y] with z h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]; ring
      map_smul' := fun c x => by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • x)).coeFn_toLp, (hmem x).coeFn_toLp,
          Lp.coeFn_smul c ((hmem x).toLp _), Lp.coeFn_smul c x] with z h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
  refine ⟨A₀.mkContinuous |R| fun x => ?_, fun x => (hmem x).coeFn_toLp⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(hmem x).coeFn_toLp, hR'] with y h1 h2
  change ‖((hmem x).toLp _ : L2 Ω) y‖ ≤ _
  rw [h1, norm_mul]
  exact mul_le_mul_of_nonneg_right (h2.trans (le_abs_self R)) (norm_nonneg _)

open scoped Classical in
/-- The operator of multiplication by `a` on `L²(Ω)`. -/
private noncomputable def h3r_A (Ω : Set (E 2)) (a : E 2 → ℝ) : L2 Ω →L[ℝ] L2 Ω :=
  if h : ∃ A : L2 Ω →L[ℝ] L2 Ω, ∀ x, A x =ᵐ[volume.restrict Ω] fun y => a y * x y
  then h.choose else 0

private theorem h3r_A_ae (hΩ : IsBoundedC3Domain Ω) {a : E 2 → ℝ} (ha : Continuous a) (x : L2 Ω) :
    h3r_A Ω a x =ᵐ[volume.restrict Ω] fun y => a y * x y := by
  have hh := h3r_mulL hΩ.2.1 (finite_measures hΩ).2.2.2 ha
  rw [h3r_A, dite_eq_left hh]
  exact hh.choose_spec x

private theorem h3r_A_symm (hΩ : IsBoundedC3Domain Ω) {a : E 2 → ℝ} (ha : Continuous a)
    (x y : L2 Ω) :
    ⟪h3r_A Ω a x, y⟫ = ⟪x, h3r_A Ω a y⟫ := by
  rw [inner_toFun (h3r_A_ae hΩ ha x) (ae_eq_refl _),
    inner_toFun (ae_eq_refl _) (h3r_A_ae hΩ ha y)]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)

private theorem h3r_pd_smooth {n : ℕ∞} {a : E 2 → ℝ} (ha : ContDiff ℝ (n + 1 : ℕ∞) a) (i : Fin 2) :
    ContDiff ℝ n (partialDeriv i a) := by
  have : ContDiff ℝ n (fderiv ℝ a) := ha.fderiv_right (by exact_mod_cast le_rfl)
  exact this.clm_apply contDiff_const

/-- An element of `L²(Ω)` that is orthogonal to all test functions on `Ω` is zero. -/
private theorem h3r_zero (hΩ : IsBoundedC3Domain Ω) {x : L2 Ω}
    (hx : ∀ η, IsTestFunctionOn Ω η → ∫ y in Ω, x y * η y = 0) : x = 0 := by
  obtain ⟨hf, -, ho, hm⟩ := finite_measures hΩ
  refine Lp.ext ?_
  have hl : LocallyIntegrableOn (x : E 2 → ℝ) Ω (volume.restrict Ω) :=
    ((Lp.memLp x).integrable (by norm_num)).locallyIntegrable.locallyIntegrableOn _
  have h1 := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl fun g g1 g2 g3 => by
    rw [← hx g ⟨g1, g2, g3⟩]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [smul_eq_mul]; ring)
  filter_upwards [h1, ae_restrict_mem hm, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with y h2 h3 h4
  rw [h2 h3, h4]; rfl

omit [CompleteSpace V] in
/-- Multiplication by a `C¹` function on `H¹(Ω)`. -/
private theorem h3r_mulV (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {a : E 2 → ℝ}
    (ha : ContDiff ℝ 1 a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : V, ∃ w : V, h.J w = h3r_A Ω a (h.J u) ∧
      (∀ i, h.G i w = h3r_A Ω a (h.G i u) + h3r_A Ω (partialDeriv i a) (h.J u)) ∧
      ‖w‖ ≤ C * ‖u‖ := by
  obtain ⟨hf, -, ho, hm⟩ := finite_measures hΩ
  have hac := ha.continuous
  have hdc : ∀ i, Continuous (partialDeriv i a) := fun i =>
    (h3r_pd_smooth (n := 0) (by simpa using ha) i).continuous
  have hbd : ∀ {c : E 2 → ℝ}, Continuous c → MemLp c 2 (volume.restrict Ω) := by
    intro c hc
    obtain ⟨R, hR⟩ := (hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn)
    exact MemLp.of_bound hc.aestronglyMeasurable R
      (by filter_upwards [ae_restrict_mem hm] with y hy using hR y (subset_closure hy))
  have hweak : ∀ i, IsWeakPartialDerivOn Ω i a (partialDeriv i a) := by
    intro i η hη
    have hη1 := hη.1.continuous
    have hη2 := (hdv_pd_test hη i).1.continuous
    have e1 : ∫ x in Ω, a x * partialDeriv i η x = ∫ x, a x * partialDeriv i η x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => hx ((hdv_pd_test hη i).2.2 h'), mul_zero]
    have e2 : ∫ x in Ω, partialDeriv i a x * η x = ∫ x, partialDeriv i a x * η x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hη.2.2 h'), mul_zero]
    rw [e1, e2]
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ => (ha.differentiable (by simp)) x)
      (fun x _ => (hη.1.differentiable (by simp)) x)
    · exact ((hdc i).mul hη1).integrable_of_hasCompactSupport hη.2.1.mul_left
    · exact (hac.mul hη2).integrable_of_hasCompactSupport (hdv_pd_test hη i).2.1.mul_left
    · exact (hac.mul hη1).integrable_of_hasCompactSupport hη.2.1.mul_left
  obtain ⟨av, hav, havG⟩ := h.full a (fun i => partialDeriv i a) (hbd hac)
    (fun i => hbd (hdc i)) hweak
  refine ⟨‖h3r_A Ω a‖ + ∑ i, (‖h3r_A Ω a‖ + ‖h3r_A Ω (partialDeriv i a)‖), by positivity,
    fun u => ?_⟩
  have e0 : h3r_A Ω a (h.J u) =ᵐ[volume.restrict Ω] fun x => h.J av x * h.J u x := by
    filter_upwards [h3r_A_ae hΩ hac (h.J u), hav] with x h1 h2
    rw [h1, h2]
  have e3 : ∀ i, (h3r_A Ω a (h.G i u) + h3r_A Ω (partialDeriv i a) (h.J u) : L2 Ω)
      =ᵐ[volume.restrict Ω] fun x => h.J av x * h.G i u x + h.J u x * h.G i av x := by
    intro i
    filter_upwards [h3r_A_ae hΩ hac (h.G i u), h3r_A_ae hΩ (hdc i) (h.J u), hav, havG i,
      Lp.coeFn_add (h3r_A Ω a (h.G i u)) (h3r_A Ω (partialDeriv i a) (h.J u))] with x h1 h2 h3 h4 h5
    rw [h5, Pi.add_apply, h1, h2, h3, h4]; ring
  obtain ⟨w, hw, hwG⟩ := h1_mul hΩ h av u ((memLp_congr_ae e0).1 (Lp.memLp _))
    (fun i => (memLp_congr_ae (e3 i)).1 (Lp.memLp _))
  have w0 : h.J w = h3r_A Ω a (h.J u) := Lp.ext (hw.trans e0.symm)
  have w1 : ∀ i, h.G i w = h3r_A Ω a (h.G i u) + h3r_A Ω (partialDeriv i a) (h.J u) :=
    fun i => Lp.ext ((hwG i).trans (e3 i).symm)
  refine ⟨w, w0, w1, ?_⟩
  have hn : ∀ v : V, ‖v‖ ^ 2 = ‖h.J v‖ ^ 2 + ∑ i, ‖h.G i v‖ ^ 2 := fun v => by
    simp only [← real_inner_self_eq_norm_sq]; exact h.inner_eq v v
  have hJ : ‖h.J u‖ ≤ ‖u‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hn u]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hG : ∀ i, ‖h.G i u‖ ≤ ‖u‖ := fun i => by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hn u]
    exact (Finset.single_le_sum (f := fun i => ‖h.G i u‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hle : ‖w‖ ≤ ‖h.J w‖ + ∑ i, ‖h.G i w‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hn w, Fin.sum_univ_two, Fin.sum_univ_two]
    have := norm_nonneg (h.J w); have := norm_nonneg (h.G 0 w); have := norm_nonneg (h.G 1 w)
    nlinarith [mul_nonneg (norm_nonneg (h.J w)) (norm_nonneg (h.G 0 w)),
      mul_nonneg (norm_nonneg (h.J w)) (norm_nonneg (h.G 1 w)),
      mul_nonneg (norm_nonneg (h.G 0 w)) (norm_nonneg (h.G 1 w))]
  refine hle.trans ?_
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · rw [w0]
    exact ((h3r_A Ω a).le_opNorm _).trans (mul_le_mul_of_nonneg_left hJ (norm_nonneg _))
  · rw [w1, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (((h3r_A Ω a).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hG i) (norm_nonneg _)))
      (((h3r_A Ω _).le_opNorm _).trans (mul_le_mul_of_nonneg_left hJ (norm_nonneg _))))

omit [CompleteSpace V] in
/-- An equation that is linear and continuous in the test function holds on `H¹(Ω)` when it
holds for smooth functions. -/
private theorem h3r_dense (h : H1 Ω V) (l : V →L[ℝ] ℝ) (hl : ∀ (η : E 2 → ℝ) (z : V),
    IsTestFunctionOn univ η → h.J z =ᵐ[volume.restrict Ω] η →
    (∀ i, h.G i z =ᵐ[volume.restrict Ω] partialDeriv i η) → l z = 0) (z : V) : l z = 0 := by
  have hc : IsClosed {z : V | l z = 0} := isClosed_eq l.continuous continuous_const
  have : closure {v | ∃ η : E 2 → ℝ, IsTestFunctionOn univ η ∧
    h.J v =ᵐ[volume.restrict Ω] η ∧ (∀ i, h.G i v =ᵐ[volume.restrict Ω] partialDeriv i η) ∧
      h.Tr v =ᵐ[surfaceMeasure Ω] η} ⊆ {z : V | l z = 0} :=
    closure_minimal (fun v ⟨η, h1, h2, h3, _⟩ => hl η v h1 h2 h3) hc
  exact this (h.dense z)

end

section

variable [CompleteSpace V]

/-- The element `z` of `H¹(Ω)` is the test function `η`. -/
private def h3r_Tst (h : H1 Ω V) (U : Set (E 2)) (η : E 2 → ℝ) (z : V) : Prop :=
  IsTestFunctionOn U η ∧ h.J z =ᵐ[volume.restrict Ω] η ∧
    ∀ i, h.G i z =ᵐ[volume.restrict Ω] partialDeriv i η

omit [CompleteSpace V] in
private theorem h3r_tst (h : H1 Ω V) {U : Set (E 2)} {η : E 2 → ℝ} (hη : IsTestFunctionOn U η) :
    ∃ z, h3r_Tst h U η z := by
  obtain ⟨z, h1, h2, -⟩ := h.test η (test_univ hη)
  exact ⟨z, hη, h1, h2⟩

omit [CompleteSpace V] in
private theorem h3r_tst_pd (h : H1 Ω V) {U : Set (E 2)} {η : E 2 → ℝ} {z : V}
    (hz : h3r_Tst h U η z) :
    ∃ y : Fin 2 → V, (∀ i, h3r_Tst h U (partialDeriv i η) (y i)) ∧ (∀ i, h.J (y i) = h.G i z) ∧
      ∀ i j, h.G i (y j) = h.G j (y i) := by
  choose y hy using fun i => h3r_tst h (hdv_pd_test hz.1 i)
  refine ⟨y, hy, fun i => Lp.ext ((hy i).2.1.trans (hz.2.2 i).symm), fun i j => Lp.ext ?_⟩
  filter_upwards [(hy j).2.2 i, (hy i).2.2 j] with x h1 h2
  rw [h1, h2, hdv_comm hz.1.1]

omit [CompleteSpace V] in
private theorem h3r_wk (h : H1 Ω V) {η : E 2 → ℝ} {z : V} (hz : h3r_Tst h Ω η z) (v : V)
    (i : Fin 2) :
    ⟪h.J v, h.G i z⟫ = -⟪h.G i v, h.J z⟫ := by
  rw [inner_toFun (ae_eq_refl _) (hz.2.2 i), inner_toFun (ae_eq_refl _) hz.2.1]
  exact h.weak v i η hz.1

omit [CompleteSpace V] in
private theorem h3r_zero' (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {x : L2 Ω}
    (hx : ∀ η z, h3r_Tst h Ω η z → ⟪x, h.J z⟫ = 0) : x = 0 := by
  refine h3r_zero hΩ fun η hη => ?_
  obtain ⟨z, hz⟩ := h3r_tst h hη
  rw [← hx η z hz, inner_toFun (ae_eq_refl _) hz.2.1]

omit [CompleteSpace V] in
/-- Second derivatives are symmetric. -/
private theorem h3r_sym (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {u : V} {g : Fin 2 → V}
    (hg : Reg2 h u g) (i j : Fin 2) : h.G j (g i) = h.G i (g j) := by
  rw [← sub_eq_zero]
  refine h3r_zero' hΩ h fun η z hz => ?_
  obtain ⟨y, hy, hyJ, hyG⟩ := h3r_tst_pd h hz
  have key : ∀ i j, ⟪h.G j (g i), h.J z⟫ = ⟪h.J u, h.G i (y j)⟫ := fun i j => by
    have h1 := h3r_wk h hz (g i) j
    have h2 := h3r_wk h (hy j) u i
    rw [hg i] at h1; rw [hyJ j] at h2; linarith
  rw [inner_sub_left, key, key, hyG i j, sub_self]

omit [CompleteSpace V] in
private theorem h3r_lap (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {u f : V} {g : Fin 2 → V}
    (hu : ∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫)
    (hg : Reg2 h u g) : h.G 0 (g 0) + h.G 1 (g 1) + h.J f = 0 := by
  refine h3r_zero' hΩ h fun η z hz => ?_
  have h0 := h3r_wk h hz (g 0) 0
  have h1 := h3r_wk h hz (g 1) 1
  have h2 := hu z
  rw [hg 0] at h0; rw [hg 1] at h1
  rw [Fin.sum_univ_two] at h2
  rw [inner_add_left, inner_add_left]; linarith

/-- The tangential field `(-∂₂ρ, ∂₁ρ)`. -/
private noncomputable def h3r_τ (ρ : E 2 → ℝ) (k : Fin 2) : E 2 → ℝ :=
  if k = 0 then fun x => -partialDeriv 1 ρ x else partialDeriv 0 ρ

omit [CompleteSpace V] in
private theorem h3r_τ_smooth {ρ : E 2 → ℝ} (hρ : ContDiff ℝ 3 ρ) (k : Fin 2) :
    ContDiff ℝ 2 (h3r_τ ρ k) := by
  have : ∀ i, ContDiff ℝ 2 (partialDeriv i ρ) := fun i =>
    h3r_pd_smooth (n := 2) (by exact_mod_cast hρ) i
  unfold h3r_τ
  split_ifs
  · exact (this 1).neg
  · exact this 0

omit [CompleteSpace V] in
private theorem h3r_int (x y : L2 Ω) : Integrable (fun z => x z * y z) (volume.restrict Ω) :=
  (Lp.memLp x).integrable_mul (Lp.memLp y)

omit [CompleteSpace V] in
/-- Tangential derivatives have mean zero, in operator form. -/
private theorem h3r_tang (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (D : C2Domain 2)
    (hD : D.carrier = Ω)
    (hρ : ContDiff ℝ 3 D.ρ) (u v : V) :
    ∑ k, (⟪h3r_A Ω (h3r_τ D.ρ k) (h.J u), h.G k v⟫ +
      ⟪h3r_A Ω (h3r_τ D.ρ k) (h.G k u), h.J v⟫) = 0 := by
  have hc : ∀ k, Continuous (h3r_τ D.ρ k) := fun k => (h3r_τ_smooth hρ k).continuous
  have ht := tang h D hD u v 0 1
  have e : ∀ x y : L2 Ω, ∀ k, ⟪h3r_A Ω (h3r_τ D.ρ k) x, y⟫ =
      ∫ z in Ω, h3r_A Ω (h3r_τ D.ρ k) x z * y z := fun x y k =>
    inner_toFun (ae_eq_refl _) (ae_eq_refl _)
  rw [Fin.sum_univ_two, e, e, e, e, ← integral_add (h3r_int _ _) (h3r_int _ _),
    ← integral_add (h3r_int _ _) (h3r_int _ _)]
  refine (integral_add ((h3r_int _ _).add (h3r_int _ _))
    ((h3r_int _ _).add (h3r_int _ _))).symm.trans (Eq.trans (integral_congr_ae ?_) ht)
  filter_upwards [h3r_A_ae hΩ (hc 0) (h.J u), h3r_A_ae hΩ (hc 0) (h.G 0 u),
    h3r_A_ae hΩ (hc 1) (h.J u), h3r_A_ae hΩ (hc 1) (h.G 1 u)] with z h1 h2 h3 h4
  change (h3r_A Ω (h3r_τ D.ρ 0) (h.J u) z * h.G 0 v z + h3r_A Ω (h3r_τ D.ρ 0) (h.G 0 u) z *
    h.J v z) + (h3r_A Ω (h3r_τ D.ρ 1) (h.J u) z * h.G 1 v z +
      h3r_A Ω (h3r_τ D.ρ 1) (h.G 1 u) z * h.J v z) = _
  rw [h1, h2, h3, h4]
  simp only [h3r_τ, ite_true, one_ne_zero, ite_false]
  ring

omit [CompleteSpace V] in
/-- The equation of the tangential derivative of `u`. -/
private theorem h3r_weq (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (D : C2Domain 2)
    (hD : D.carrier = Ω)
    (hρ : ContDiff ℝ 3 D.ρ) {u f : V} {g : Fin 2 → V}
    (hu : ∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫) (hg : Reg2 h u g) (ζ : V) :
    ∑ j, ⟪∑ k, (h3r_A Ω (h3r_τ D.ρ k) (h.G j (g k)) -
      h3r_A Ω (partialDeriv k (h3r_τ D.ρ j)) (h.J (g k))), h.G j ζ⟫ =
      ⟪∑ k, h3r_A Ω (h3r_τ D.ρ k) (h.G k f), h.J ζ⟫ := by
  have hc1 : ∀ k, ContDiff ℝ 1 (h3r_τ D.ρ k) := fun k => (h3r_τ_smooth hρ k).of_le (by norm_num)
  have hc : ∀ k, Continuous (h3r_τ D.ρ k) := fun k => (hc1 k).continuous
  have hdc : ∀ k j, Continuous (partialDeriv k (h3r_τ D.ρ j)) := fun k j =>
    (h3r_pd_smooth (n := 0) (by simpa using hc1 j) k).continuous
  let X : Fin 2 → L2 Ω := fun j => ∑ k, (h3r_A Ω (h3r_τ D.ρ k) (h.G j (g k)) -
      h3r_A Ω (partialDeriv k (h3r_τ D.ρ j)) (h.J (g k)))
  let Y : L2 Ω := ∑ k, h3r_A Ω (h3r_τ D.ρ k) (h.G k f)
  let l : V →L[ℝ] ℝ := (∑ j, (innerSL ℝ (X j)).comp (h.G j)) - (innerSL ℝ Y).comp h.J
  have hl : ∀ z, l z = ∑ j, ⟪X j, h.G j z⟫ - ⟪Y, h.J z⟫ := fun z => by
    simp [l]
  rw [← sub_eq_zero]
  change ∑ j, ⟪X j, h.G j ζ⟫ - ⟪Y, h.J ζ⟫ = 0
  rw [← hl]
  refine h3r_dense h l (fun η z h1 h2 h3 => ?_) ζ
  obtain ⟨y, -, hyJ, hyG⟩ := h3r_tst_pd h (U := univ) (η := η) (z := z) ⟨h1, h2, h3⟩
  choose m hm0 hm1 using fun k =>
    have ⟨_, _, hM⟩ := h3r_mulV hΩ h (hc1 k)
    have ⟨w, w1, w2, _⟩ := hM (y k)
    (⟨w, w1, w2⟩ : ∃ w : V, h.J w = h3r_A Ω (h3r_τ D.ρ k) (h.J (y k)) ∧
      ∀ i, h.G i w = h3r_A Ω (h3r_τ D.ρ k) (h.G i (y k)) +
        h3r_A Ω (partialDeriv i (h3r_τ D.ρ k)) (h.J (y k)))
  have hs : ∀ k (x y : L2 Ω), ⟪h3r_A Ω (h3r_τ D.ρ k) x, y⟫ = ⟪x, h3r_A Ω (h3r_τ D.ρ k) y⟫ :=
    fun k => h3r_A_symm hΩ (hc k)
  have hs' : ∀ k j (x y : L2 Ω), ⟪h3r_A Ω (partialDeriv k (h3r_τ D.ρ j)) x, y⟫ =
      ⟪x, h3r_A Ω (partialDeriv k (h3r_τ D.ρ j)) y⟫ := fun k j => h3r_A_symm hΩ (hdc k j)
  have E0 := hu (m 0)
  have E1 := hu (m 1)
  have T0 := h3r_tang hΩ h D hD hρ (g 0) (y 0)
  have T1 := h3r_tang hΩ h D hD hρ (g 1) (y 1)
  have T2 := h3r_tang hΩ h D hD hρ f z
  have s01 := h3r_sym hΩ h hg 0 1
  have y01 := hyG 0 1
  rw [hl]
  simp only [X, Y, Fin.sum_univ_two, hm0, hm1, ← hg 0, ← hg 1, hyJ, inner_add_left, inner_sub_left,
    inner_add_right, hs, hs'] at E0 E1 T0 T1 T2 ⊢
  simp only [s01] at T0 T1 ⊢
  simp only [y01] at E0 E1 T0 T1
  linarith

end

section

open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace Manifold

variable [CompleteSpace V]

/-- A cutoff near the critical points of the defining function. -/
private theorem h3r_cut (D : C2Domain 2) (hD : D.carrier = Ω) (hρ : ContDiff ℝ 3 D.ρ) :
    ∃ χ κ : E 2 → ℝ, IsTestFunctionOn Ω χ ∧ ContDiff ℝ 1 κ ∧ ∀ x ∈ Ω,
      κ x * (partialDeriv 0 D.ρ x ^ 2 + partialDeriv 1 D.ρ x ^ 2 + χ x) = 1 := by
  have hN : ∀ i, ContDiff ℝ 1 (partialDeriv i D.ρ) := fun i =>
    (h3r_pd_smooth (n := 2) (by exact_mod_cast hρ) i).of_le (by norm_num)
  have hρc : Continuous D.ρ := hρ.continuous
  let Z : Set (E 2) := closure Ω ∩ {x | fderiv ℝ D.ρ x = 0}
  have hΩe : Ω = {x | D.ρ x < 0} := by rw [← hD]; exact D.carrier_eq
  have hΩo : IsOpen Ω := by rw [hΩe]; exact isOpen_lt hρc continuous_const
  have hbd : Bornology.IsBounded Ω := by rw [← hD]; exact D.isBounded
  have hZc : IsClosed Z := isClosed_closure.inter
    (isClosed_eq (hρ.continuous_fderiv (by norm_num)) continuous_const)
  have hZk : IsCompact Z := hbd.isCompact_closure.inter_right
    (isClosed_eq (hρ.continuous_fderiv (by norm_num)) continuous_const)
  have hZ : Z ⊆ Ω := by
    intro x ⟨hx1, hx2⟩
    have h1 : D.ρ x ≤ 0 := by
      have : closure Ω ⊆ {x | D.ρ x ≤ 0} := closure_minimal
        (fun y hy => by rw [hΩe] at hy; exact (show D.ρ y < 0 from hy).le)
        (isClosed_le hρc continuous_const)
      exact this hx1
    rw [hΩe]
    exact lt_of_le_of_ne h1 fun h0 => D.fderiv_ne_zero x h0 hx2
  obtain ⟨K, hK, hZK, hKΩ⟩ := exists_compact_between hZk hΩo hZ
  obtain ⟨χ, hχ1, hχ0, hχr⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, E 2)
    (s := (interior K)ᶜ) (t := Z) isOpen_interior.isClosed_compl hZc
    (disjoint_left.2 fun x hx hx' => hx (hZK hx'))
  have hχs : tsupport χ ⊆ K := closure_minimal (fun x hx => by
    by_contra hxK
    exact hx (hχ1 fun h' => hxK (interior_subset h'))) hK.isClosed
  have hχt : IsTestFunctionOn Ω χ :=
    ⟨χ.contMDiff.contDiff, hK.of_isClosed_subset isClosed_closure hχs, hχs.trans hKΩ⟩
  let q : E 2 → ℝ := fun x => partialDeriv 0 D.ρ x ^ 2 + partialDeriv 1 D.ρ x ^ 2 + χ x +
    expNegInvGlue (D.ρ x)
  have hq : ContDiff ℝ 1 q := ((((hN 0).pow 2).add ((hN 1).pow 2)).add
    (hχt.1.of_le (by simp))).add
    ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).of_le (by simp) |>.comp (hρ.of_le (by norm_num)))
  have hqp : ∀ x, 0 < q x := by
    intro x
    have h0 : 0 ≤ χ x := (hχr x).1
    have h1 : 0 ≤ expNegInvGlue (D.ρ x) := expNegInvGlue.nonneg _
    have hs := sq_nonneg (partialDeriv 0 D.ρ x)
    have hs' := sq_nonneg (partialDeriv 1 D.ρ x)
    by_cases hx : fderiv ℝ D.ρ x = 0
    · rcases lt_trichotomy (D.ρ x) 0 with hl | hl | hl
      · have hxZ : x ∈ Z := ⟨subset_closure (by rw [hΩe]; exact hl), hx⟩
        have : χ x = 1 := hχ0 hxZ
        simp only [q]; linarith
      · exact absurd hx (D.fderiv_ne_zero x hl)
      · have := expNegInvGlue.pos_of_pos hl
        simp only [q]; linarith
    · have : partialDeriv 0 D.ρ x ≠ 0 ∨ partialDeriv 1 D.ρ x ≠ 0 := by
        by_contra hcon
        push Not at hcon
        refine hx (ContinuousLinearMap.ext fun w => ?_)
        have hw : w = ∑ i, w i • (EuclideanSpace.single i (1 : ℝ) : E 2) := by
          ext j; fin_cases j <;> simp [Fin.sum_univ_two]
        rw [hw, map_sum, Fin.sum_univ_two, map_smul, map_smul]
        have a0 : fderiv ℝ D.ρ x (EuclideanSpace.single 0 1) = 0 := hcon.1
        have a1 : fderiv ℝ D.ρ x (EuclideanSpace.single 1 1) = 0 := hcon.2
        rw [a0, a1]; simp
      rcases this with h' | h'
      · have := pow_pos (abs_pos.2 h') 2; rw [sq_abs] at this
        simp only [q]; linarith
      · have := pow_pos (abs_pos.2 h') 2; rw [sq_abs] at this
        simp only [q]; linarith
  refine ⟨χ, fun x => (q x)⁻¹, hχt, hq.inv fun x => (hqp x).ne', fun x hx => ?_⟩
  have : expNegInvGlue (D.ρ x) = 0 :=
    expNegInvGlue.zero_of_nonpos (by rw [hΩe] at hx; exact (show D.ρ x < 0 from hx).le)
  have hqx : q x = partialDeriv 0 D.ρ x ^ 2 + partialDeriv 1 D.ρ x ^ 2 + χ x := by
    simp only [q, this, add_zero]
  rw [← hqx]
  exact inv_mul_cancel₀ (hqp x).ne'

/-- The expression `T` of a solution, its data and its first derivatives defines an element of
`H¹(Ω)` that is bounded by the data. -/
private def h3r_Good (h : H1 Ω V) (T : V → V → (Fin 2 → V) → L2 Ω) : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ u f g, (∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫) → Reg2 h u g →
    ∃ y : V, h.J y = T u f g ∧ ‖y‖ ≤ C * (‖f‖ + ‖h.J u‖)

omit [CompleteSpace V] in
private theorem h3r_good_add (h : H1 Ω V) {T S : V → V → (Fin 2 → V) → L2 Ω} (hT : h3r_Good h T)
    (hS : h3r_Good h S) : h3r_Good h (fun u f g => T u f g + S u f g) := by
  obtain ⟨C, hC, hT⟩ := hT
  obtain ⟨C', hC', hS⟩ := hS
  refine ⟨C + C', by positivity, fun u f g hu hg => ?_⟩
  obtain ⟨y, hy, hy'⟩ := hT u f g hu hg
  obtain ⟨z, hz, hz'⟩ := hS u f g hu hg
  refine ⟨y + z, by rw [map_add, hy, hz], (norm_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add hy' hz'

omit [CompleteSpace V] in
private theorem h3r_good_sub (h : H1 Ω V) {T S : V → V → (Fin 2 → V) → L2 Ω} (hT : h3r_Good h T)
    (hS : h3r_Good h S) : h3r_Good h (fun u f g => T u f g - S u f g) := by
  obtain ⟨C, hC, hT⟩ := hT
  obtain ⟨C', hC', hS⟩ := hS
  refine ⟨C + C', by positivity, fun u f g hu hg => ?_⟩
  obtain ⟨y, hy, hy'⟩ := hT u f g hu hg
  obtain ⟨z, hz, hz'⟩ := hS u f g hu hg
  refine ⟨y - z, by rw [map_sub, hy, hz], (norm_sub_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add hy' hz'

omit [CompleteSpace V] in
private theorem h3r_good_A (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {T : V → V → (Fin 2 → V) → L2 Ω}
    (hT : h3r_Good h T) {a : E 2 → ℝ} (ha : ContDiff ℝ 1 a) :
    h3r_Good h (fun u f g => h3r_A Ω a (T u f g)) := by
  obtain ⟨C, hC, hT⟩ := hT
  obtain ⟨C', hC', hM⟩ := h3r_mulV hΩ h ha
  refine ⟨C' * C, by positivity, fun u f g hu hg => ?_⟩
  obtain ⟨y, hy, hy'⟩ := hT u f g hu hg
  obtain ⟨z, hz, -, hz'⟩ := hM y
  refine ⟨z, by rw [hz, hy], hz'.trans ?_⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy' hC'

omit [CompleteSpace V] in
private theorem h3r_good_congr (h : H1 Ω V) {T S : V → V → (Fin 2 → V) → L2 Ω} (hT : h3r_Good h T)
    (hTS : ∀ u f g, (∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫) → Reg2 h u g →
      T u f g = S u f g) : h3r_Good h S := by
  obtain ⟨C, hC, hT⟩ := hT
  refine ⟨C, hC, fun u f g hu hg => ?_⟩
  rw [← hTS u f g hu hg]; exact hT u f g hu hg

omit [CompleteSpace V] in
private theorem h3r_good_f (h : H1 Ω V) : h3r_Good h (fun _ f _ => h.J f) :=
  ⟨1, zero_le_one, fun u f g _ _ => ⟨f, rfl, by
    rw [one_mul]; exact le_add_of_nonneg_right (norm_nonneg _)⟩⟩

private theorem h3r_good_g (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (i : Fin 2) :
    h3r_Good h (fun _ _ g => h.J (g i)) := by
  obtain ⟨C, hC, hr⟩ := h2_reg hΩ h
  refine ⟨C, hC, fun u f g hu hg => ⟨g i, rfl, ?_⟩⟩
  obtain ⟨g', hg', hb⟩ := hr u (h.J f) hu
  have : g i = g' i := h.inj ((hg i).trans (hg' i).symm)
  rw [this]
  exact (hb i).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (end_le h f).1 _) hC)

/-- `H²` regularity for an expression of the solution that solves a Neumann problem. -/
private theorem h3r_good_div (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V)
    {W : V → V → (Fin 2 → V) → L2 Ω}
    {B : Fin 2 → V → V → (Fin 2 → V) → L2 Ω} {F : V → V → (Fin 2 → V) → L2 Ω}
    {P : Fin 2 → V → V → (Fin 2 → V) → L2 Ω}
    (hW : h3r_Good h W) (hB : ∀ j, h3r_Good h (B j))
    (hF : ∃ C : ℝ, 0 ≤ C ∧ ∀ u f g, (∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫) →
      Reg2 h u g → ‖F u f g‖ ≤ C * (‖f‖ + ‖h.J u‖))
    (hP : ∀ u f g, (∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫) → Reg2 h u g →
      ∀ w, h.J w = W u f g → ∀ i, h.G i w = P i u f g)
    (he : ∀ u f g, (∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫) → Reg2 h u g → ∀ ζ,
      ∑ j, ⟪P j u f g - B j u f g, h.G j ζ⟫ = ⟪F u f g, h.J ζ⟫) (i : Fin 2) :
    h3r_Good h (P i) := by
  obtain ⟨C, hC, hr⟩ := h2_div hΩ h
  obtain ⟨C1, hC1, hW⟩ := hW
  choose C2 hC2 hB using hB
  obtain ⟨C3, hC3, hF⟩ := hF
  refine ⟨C * (C3 + ∑ j, C2 j + C1), by
    have := Finset.sum_nonneg (s := Finset.univ) fun j _ => hC2 j
    positivity,
    fun u f g hu hg => ?_⟩
  obtain ⟨w, hw, hwn⟩ := hW u f g hu hg
  choose b hb hbn using fun j => hB j u f g hu hg
  obtain ⟨y, hy, hyn⟩ := hr w b (F u f g) fun ζ => by
    simp only [hb, hP u f g hu hg w hw]; exact he u f g hu hg ζ
  refine ⟨y i, (hy i).trans (hP u f g hu hg w hw i), (hyn i).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [add_mul, add_mul, Finset.sum_mul]
  exact add_le_add (add_le_add (hF u f g hu hg) (Finset.sum_le_sum fun j _ => hbn j)) hwn

end

section

variable [CompleteSpace V]

omit [CompleteSpace V] in
/-- An expression of the derivatives of the data and of the first derivatives is bounded in
`L²(Ω)` by the data. -/
private theorem h3r_bdd (h : H1 Ω V) {T : V → V → (Fin 2 → V) → L2 Ω} (hT : h3r_Good h T)
    (A : L2 Ω →L[ℝ] L2 Ω) (i : Fin 2) (X : V → V → (Fin 2 → V) → L2 Ω)
    (hX : ∀ u f g y, h.J y = T u f g → X u f g = A (h.G i y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u f g, (∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫) →
      Reg2 h u g → ‖X u f g‖ ≤ C * (‖f‖ + ‖h.J u‖) := by
  obtain ⟨C, hC, hT⟩ := hT
  refine ⟨‖A‖ * C, by positivity, fun u f g hu hg => ?_⟩
  obtain ⟨y, hy, hy'⟩ := hT u f g hu hg
  rw [hX u f g y hy, mul_assoc]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (((end_le h y).2 i).trans hy')
    (norm_nonneg _))

omit [CompleteSpace V] in
private theorem h3r_bdd_add (h : H1 Ω V) {X Y : V → V → (Fin 2 → V) → L2 Ω}
    (hX : ∃ C : ℝ, 0 ≤ C ∧ ∀ u f g, (∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫) →
      Reg2 h u g → ‖X u f g‖ ≤ C * (‖f‖ + ‖h.J u‖))
    (hY : ∃ C : ℝ, 0 ≤ C ∧ ∀ u f g, (∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫) →
      Reg2 h u g → ‖Y u f g‖ ≤ C * (‖f‖ + ‖h.J u‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u f g, (∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫) →
      Reg2 h u g → ‖X u f g + Y u f g‖ ≤ C * (‖f‖ + ‖h.J u‖) := by
  obtain ⟨C, hC, hX⟩ := hX
  obtain ⟨C', hC', hY⟩ := hY
  refine ⟨C + C', by positivity, fun u f g hu hg => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (hX u f g hu hg) (hY u f g hu hg)

omit [CompleteSpace V] in
private theorem h3r_ab (a b c d e f : L2 Ω) : a + b + (c + d) - (b + e + (d + f)) = a - e +
    (c - f) := by
  abel

/-- The tangential part of the second derivatives. -/
private theorem h3r_tan (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (D : C2Domain 2)
    (hD : D.carrier = Ω)
    (hρ : ContDiff ℝ 3 D.ρ) (l : Fin 2) : h3r_Good h (fun _ _ g =>
      h3r_A Ω (h3r_τ D.ρ 0) (h.G l (g 0)) + h3r_A Ω (h3r_τ D.ρ 1) (h.G l (g 1))) := by
  have hc1 : ∀ k, ContDiff ℝ 1 (h3r_τ D.ρ k) := fun k => (h3r_τ_smooth hρ k).of_le (by norm_num)
  have hd1 : ∀ k j, ContDiff ℝ 1 (partialDeriv k (h3r_τ D.ρ j)) := fun k j =>
    h3r_pd_smooth (n := 1) (by exact_mod_cast h3r_τ_smooth hρ j) k
  have gg := h3r_good_g hΩ h
  have gA : ∀ (k : Fin 2) {a : E 2 → ℝ}, ContDiff ℝ 1 a →
      h3r_Good h (fun _ _ g => h3r_A Ω a (h.J (g k))) := fun k a ha => h3r_good_A hΩ h (gg k) ha
  have key := h3r_good_div hΩ h
    (W := fun _ _ g => h3r_A Ω (h3r_τ D.ρ 0) (h.J (g 0)) + h3r_A Ω (h3r_τ D.ρ 1) (h.J (g 1)))
    (B := fun j _ _ g => (h3r_A Ω (partialDeriv j (h3r_τ D.ρ 0)) (h.J (g 0)) +
        h3r_A Ω (partialDeriv 0 (h3r_τ D.ρ j)) (h.J (g 0))) +
      (h3r_A Ω (partialDeriv j (h3r_τ D.ρ 1)) (h.J (g 1)) +
        h3r_A Ω (partialDeriv 1 (h3r_τ D.ρ j)) (h.J (g 1))))
    (F := fun _ f _ => h3r_A Ω (h3r_τ D.ρ 0) (h.G 0 f) + h3r_A Ω (h3r_τ D.ρ 1) (h.G 1 f))
    (P := fun j _ _ g => (h3r_A Ω (h3r_τ D.ρ 0) (h.G j (g 0)) +
        h3r_A Ω (partialDeriv j (h3r_τ D.ρ 0)) (h.J (g 0))) +
      (h3r_A Ω (h3r_τ D.ρ 1) (h.G j (g 1)) +
        h3r_A Ω (partialDeriv j (h3r_τ D.ρ 1)) (h.J (g 1))))
    (h3r_good_add h (gA 0 (hc1 0)) (gA 1 (hc1 1)))
    (fun j => h3r_good_add h (h3r_good_add h (gA 0 (hd1 j 0)) (gA 0 (hd1 0 j)))
      (h3r_good_add h (gA 1 (hd1 j 1)) (gA 1 (hd1 1 j))))
    (h3r_bdd_add h (h3r_bdd h (h3r_good_f h) _ 0 _ fun u f g y hy => by
        rw [h.inj hy]) (h3r_bdd h (h3r_good_f h) _ 1 _ fun u f g y hy => by rw [h.inj hy]))
    ?_ ?_ l
  · refine h3r_good_congr h (h3r_good_sub h key (h3r_good_add h (gA 0 (hd1 l 0))
      (gA 1 (hd1 l 1)))) fun u f g _ _ => ?_
    abel
  · intro u f g hu hg w hw i
    obtain ⟨_, _, M0⟩ := h3r_mulV hΩ h (hc1 0)
    obtain ⟨_, _, M1⟩ := h3r_mulV hΩ h (hc1 1)
    obtain ⟨y0, a0, b0, _⟩ := M0 (g 0)
    obtain ⟨y1, a1, b1, _⟩ := M1 (g 1)
    have : w = y0 + y1 := h.inj (by rw [hw, map_add, a0, a1])
    rw [this, map_add, b0, b1]
  · intro u f g hu hg ζ
    have := h3r_weq hΩ h D hD hρ hu hg ζ
    simp only [Fin.sum_univ_two] at this ⊢
    simp only [h3r_ab]
    exact this

/-- The second derivatives away from the boundary. -/
private theorem h3r_inn (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {χ : E 2 → ℝ}
    (hχ : IsTestFunctionOn Ω χ) (i l : Fin 2) :
    h3r_Good h (fun _ _ g => h3r_A Ω χ (h.G l (g i))) := by
  have hc1 : ContDiff ℝ 1 χ := hχ.1.of_le (by simp)
  have hd1 : ∀ k, ContDiff ℝ 1 (partialDeriv k χ) := fun k =>
    (hdv_pd_test hχ k).1.of_le (by simp)
  have gg := h3r_good_g hΩ h
  have key := h3r_good_div hΩ h
    (W := fun _ _ g => h3r_A Ω χ (h.J (g i)))
    (B := fun j _ _ g => h3r_A Ω (partialDeriv j χ) (h.J (g i)))
    (F := fun _ f g => (h3r_A Ω χ (h.G i f) + (-h3r_A Ω (partialDeriv 0 χ)) (h.G 0 (g i))) +
      (-h3r_A Ω (partialDeriv 1 χ)) (h.G 1 (g i)))
    (P := fun j _ _ g => h3r_A Ω χ (h.G j (g i)) + h3r_A Ω (partialDeriv j χ) (h.J (g i)))
    (h3r_good_A hΩ h (gg i) hc1) (fun j => h3r_good_A hΩ h (gg i) (hd1 j))
    (h3r_bdd_add h (h3r_bdd_add h (h3r_bdd h (h3r_good_f h) _ i _ fun u f g y hy => by
        rw [h.inj hy]) (h3r_bdd h (gg i) _ 0 _ fun u f g y hy => by rw [h.inj hy]))
      (h3r_bdd h (gg i) _ 1 _ fun u f g y hy => by rw [h.inj hy])) ?_ ?_ l
  · refine h3r_good_congr h (h3r_good_sub h key (h3r_good_A hΩ h (gg i) (hd1 l)))
      fun u f g _ _ => ?_
    abel
  · intro u f g hu hg w hw j
    obtain ⟨_, _, M⟩ := h3r_mulV hΩ h hc1
    obtain ⟨y, a, b, _⟩ := M (g i)
    rw [h.inj (hw.trans a.symm), b]
  · intro u f g hu hg ζ
    let Y : L2 Ω := (h3r_A Ω χ (h.G i f) + (-h3r_A Ω (partialDeriv 0 χ)) (h.G 0 (g i))) +
      (-h3r_A Ω (partialDeriv 1 χ)) (h.G 1 (g i))
    let t : V →L[ℝ] ℝ := (∑ j, (innerSL ℝ (h3r_A Ω χ (h.G j (g i)))).comp (h.G j)) -
      (innerSL ℝ Y).comp h.J
    have ht : ∀ z, t z = ∑ j, ⟪h3r_A Ω χ (h.G j (g i)), h.G j z⟫ - ⟪Y, h.J z⟫ := fun z => by
      simp [t]
    simp only [add_sub_cancel_right]
    rw [← sub_eq_zero]
    change ∑ j, ⟪h3r_A Ω χ (h.G j (g i)), h.G j ζ⟫ - ⟪Y, h.J ζ⟫ = 0
    rw [← ht]
    refine h3r_dense h t (fun η z h1 h2 h3 => ?_) ζ
    obtain ⟨_, _, M⟩ := h3r_mulV hΩ h hc1
    obtain ⟨m, m0, m1, _⟩ := M z
    have hs : ∀ (x y : L2 Ω), ⟪h3r_A Ω χ x, y⟫ = ⟪x, h3r_A Ω χ y⟫ :=
      h3r_A_symm hΩ hc1.continuous
    have hs' : ∀ k (x y : L2 Ω), ⟪h3r_A Ω (partialDeriv k χ) x, y⟫ =
        ⟪x, h3r_A Ω (partialDeriv k χ) y⟫ := fun k => h3r_A_symm hΩ (hd1 k).continuous
    have hm : h3r_Tst h Ω (fun x => χ x * η x) m := by
      refine ⟨⟨hχ.1.mul h1.1, hχ.2.1.mul_right, (tsupport_mul_subset_left).trans hχ.2.2⟩, ?_,
        fun k => ?_⟩
      · rw [m0]
        filter_upwards [h3r_A_ae hΩ hc1.continuous (h.J z), h2] with x e1 e2
        rw [e1, e2]
      · rw [m1]
        filter_upwards [h3r_A_ae hΩ hc1.continuous (h.G k z), h2, h3 k,
          h3r_A_ae hΩ (hd1 k).continuous (h.J z), Lp.coeFn_add (h3r_A Ω χ (h.G k z))
            (h3r_A Ω (partialDeriv k χ) (h.J z))] with x e1 e2 e3 e4 e5
        rw [e5, Pi.add_apply, e1, e4, e2, e3]
        change _ = fderiv ℝ (fun x => χ x * η x) x _
        rw [fderiv_fun_mul ((hχ.1.differentiable (by simp)) x) ((h1.1.differentiable (by simp)) x)]
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
          partialDeriv]
        ring
    obtain ⟨y, hy, hyJ, hyG⟩ := h3r_tst_pd h hm
    have e1 := hu (y i)
    have e2 : ∀ k, ⟪h.G k (g i), h.G k m⟫ = -⟪h.G k u, h.G k (y i)⟫ := fun k => by
      have := h3r_wk h (hy k) (g k) i
      rw [hg k, hyJ k, ← h3r_sym hΩ h hg i k] at this
      rw [← hyG i k]; linarith
    have e3 := h3r_wk h hm f i
    rw [hyJ i, Fin.sum_univ_two] at e1
    have e4 := e2 0
    have e5 := e2 1
    rw [ht]
    simp only [Y, Fin.sum_univ_two, inner_add_left, inner_add_right, _root_.neg_apply,
      inner_neg_left, hs, hs', m0, m1] at e1 e3 e4 e5 ⊢
    linarith

omit [CompleteSpace V] in
private theorem h3r_q (hΩ : IsBoundedC3Domain Ω) {ρ a : E 2 → ℝ} (hρ : ContDiff ℝ 3 ρ)
    (ha : ContDiff ℝ 1 a) (x y : L2 Ω) :
    h3r_A Ω a (h3r_A Ω (h3r_τ ρ 0) x + h3r_A Ω (h3r_τ ρ 1) y) =ᵐ[volume.restrict Ω]
      fun z => a z * (-partialDeriv 1 ρ z * x z + partialDeriv 0 ρ z * y z) := by
  have hc : ∀ k, Continuous (h3r_τ ρ k) := fun k => (h3r_τ_smooth hρ k).continuous
  filter_upwards [h3r_A_ae hΩ ha.continuous (h3r_A Ω (h3r_τ ρ 0) x + h3r_A Ω (h3r_τ ρ 1) y),
    Lp.coeFn_add (h3r_A Ω (h3r_τ ρ 0) x) (h3r_A Ω (h3r_τ ρ 1) y), h3r_A_ae hΩ (hc 0) x,
    h3r_A_ae hΩ (hc 1) y] with z h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]
  simp only [h3r_τ, ite_true, one_ne_zero, ite_false]

/-- `H³` regularity of the Neumann problem. -/
private theorem h3_reg (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u f : V, (∀ ζ, ∑ i, ⟪h.G i u, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫) →
      ∃ (g : Fin 2 → V) (k : Fin 2 → Fin 2 → V), Reg2 h u g ∧ (∀ i, Reg2 h (g i) (k i)) ∧
        ∀ i j, ‖k i j‖ ≤ C * (‖f‖ + ‖h.J u‖) := by
  obtain ⟨D, hD, hρ⟩ := exists_C2Domain hΩ
  obtain ⟨χ, κ, hχ, hκ, hκ1⟩ := h3r_cut D hD hρ
  have hN : ∀ i, ContDiff ℝ 1 (partialDeriv i D.ρ) := fun i =>
    (h3r_pd_smooth (n := 2) (by exact_mod_cast hρ) i).of_le (by norm_num)
  have hm := (finite_measures hΩ).2.2.2
  have hχ1 : ContDiff ℝ 1 χ := hχ.1.of_le (by simp)
  have t0 := h3r_tan hΩ h D hD hρ 0
  have t1 := h3r_tan hΩ h D hD hρ 1
  have gf := h3r_good_f h
  let n2 : E 2 → ℝ := fun x => partialDeriv 0 D.ρ x ^ 2 + partialDeriv 1 D.ρ x ^ 2
  have hn2 : ContDiff ℝ 1 n2 := ((hN 0).pow 2).add ((hN 1).pow 2)
  have key : ∀ (i j : Fin 2) (a b c : E 2 → ℝ), ContDiff ℝ 1 a → ContDiff ℝ 1 b →
      ContDiff ℝ 1 c → (∀ (S : Fin 2 → Fin 2 → ℝ) (f : ℝ) (x : E 2), S 0 0 + S 1 1 + f = 0 →
        S 0 1 = S 1 0 → a x * (-partialDeriv 1 D.ρ x * S 0 0 + partialDeriv 0 D.ρ x * S 0 1) +
          b x * (-partialDeriv 1 D.ρ x * S 1 0 + partialDeriv 0 D.ρ x * S 1 1) + c x * f =
          n2 x * S j i) →
      h3r_Good h (fun _ _ g => h3r_A Ω n2 (h.G j (g i))) := by
    intro i j a b c ha hb hc he
    refine h3r_good_congr h (h3r_good_add h (h3r_good_add h (h3r_good_A hΩ h t0 ha)
      (h3r_good_A hΩ h t1 hb)) (h3r_good_A hΩ h gf hc)) ?_
    intro u f g hu hg
    have a1 := h3r_lap hΩ h hu hg
    have a2 := h3r_sym hΩ h hg 0 1
    refine Lp.ext ?_
    have b1 := Lp.coeFn_add (h.G 0 (g 0) + h.G 1 (g 1)) (h.J f)
    have b2 := Lp.coeFn_add (h.G 0 (g 0)) (h.G 1 (g 1))
    rw [a1] at b1
    filter_upwards [b1, b2, Lp.coeFn_zero ℝ 2 (volume.restrict Ω),
      h3r_q hΩ hρ ha (h.G 0 (g 0)) (h.G 0 (g 1)), h3r_q hΩ hρ hb (h.G 1 (g 0)) (h.G 1 (g 1)),
      h3r_A_ae hΩ hc.continuous (h.J f), h3r_A_ae hΩ hn2.continuous (h.G j (g i)),
      Lp.coeFn_add (h3r_A Ω a (h3r_A Ω (h3r_τ D.ρ 0) (h.G 0 (g 0)) +
        h3r_A Ω (h3r_τ D.ρ 1) (h.G 0 (g 1))) + h3r_A Ω b (h3r_A Ω (h3r_τ D.ρ 0) (h.G 1 (g 0)) +
        h3r_A Ω (h3r_τ D.ρ 1) (h.G 1 (g 1)))) (h3r_A Ω c (h.J f)),
      Lp.coeFn_add (h3r_A Ω a (h3r_A Ω (h3r_τ D.ρ 0) (h.G 0 (g 0)) +
        h3r_A Ω (h3r_τ D.ρ 1) (h.G 0 (g 1)))) (h3r_A Ω b (h3r_A Ω (h3r_τ D.ρ 0) (h.G 1 (g 0)) +
        h3r_A Ω (h3r_τ D.ρ 1) (h.G 1 (g 1))))] with x c1 c2 c3 c4 c5 c6 c7 c8 c9
    rw [c8, Pi.add_apply, c9, Pi.add_apply, c4, c5, c6, c7]
    refine he (fun l k => h.G l (g k) x) (h.J f x) x ?_ ?_
    · rw [Pi.add_apply, c2, Pi.add_apply, c3] at c1
      exact c1.symm
    · rw [a2]
  have hS : ∀ i j, h3r_Good h (fun _ _ g => h3r_A Ω n2 (h.G j (g i))) := by
    have hN0 := hN 0
    have hN1 := hN 1
    intro i j
    fin_cases i <;> fin_cases j
    · refine key 0 0 (fun x => -partialDeriv 1 D.ρ x) (fun x => -partialDeriv 0 D.ρ x)
        (fun x => -partialDeriv 0 D.ρ x ^ 2) hN1.neg hN0.neg (hN0.pow 2).neg fun S f x h1 h2 => ?_
      simp only [n2]; rw [h2]
      linear_combination (-partialDeriv 0 D.ρ x ^ 2) * h1
    · refine key 0 1 (fun x => partialDeriv 0 D.ρ x) (fun x => -partialDeriv 1 D.ρ x)
        (fun x => -(partialDeriv 0 D.ρ x * partialDeriv 1 D.ρ x)) hN0 hN1.neg (hN0.mul hN1).neg
        fun S f x h1 h2 => ?_
      simp only [n2]; rw [h2]
      linear_combination (-(partialDeriv 0 D.ρ x * partialDeriv 1 D.ρ x)) * h1
    · refine key 1 0 (fun x => partialDeriv 0 D.ρ x) (fun x => -partialDeriv 1 D.ρ x)
        (fun x => -(partialDeriv 0 D.ρ x * partialDeriv 1 D.ρ x)) hN0 hN1.neg (hN0.mul hN1).neg
        fun S f x h1 h2 => ?_
      simp only [n2]; rw [h2]
      linear_combination (-(partialDeriv 0 D.ρ x * partialDeriv 1 D.ρ x)) * h1
    · refine key 1 1 (fun x => partialDeriv 1 D.ρ x) (fun x => partialDeriv 0 D.ρ x)
        (fun x => -partialDeriv 1 D.ρ x ^ 2) hN1 hN0 (hN1.pow 2).neg fun S f x h1 h2 => ?_
      simp only [n2]; rw [h2]
      linear_combination (-partialDeriv 1 D.ρ x ^ 2) * h1
  have hG : ∀ i j, h3r_Good h (fun _ _ g => h.G j (g i)) := by
    intro i j
    refine h3r_good_congr h (h3r_good_A hΩ h (h3r_good_add h (hS i j) (h3r_inn hΩ h hχ i j)) hκ) ?_
    intro u f g _ _
    refine Lp.ext ?_
    filter_upwards [h3r_A_ae hΩ hκ.continuous (h3r_A Ω n2 (h.G j (g i)) +
      h3r_A Ω χ (h.G j (g i))), Lp.coeFn_add (h3r_A Ω n2 (h.G j (g i)))
        (h3r_A Ω χ (h.G j (g i))), h3r_A_ae hΩ hn2.continuous (h.G j (g i)),
      h3r_A_ae hΩ hχ1.continuous (h.G j (g i)), ae_restrict_mem hm] with x c1 c2 c3 c4 c5
    rw [c1, c2, Pi.add_apply, c3, c4, ← add_mul, ← mul_assoc, hκ1 x c5, one_mul]
  obtain ⟨C0, _, hr⟩ := h2_reg hΩ h
  choose C hC hk using hG
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j,
    fun u f hu => ?_⟩
  obtain ⟨g, hg, -⟩ := hr u (h.J f) hu
  choose k hk1 hk2 using fun i j => hk i j u f g hu hg
  refine ⟨g, k, hg, fun i j => hk1 i j, fun i j => (hk2 i j).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  exact (Finset.single_le_sum (f := fun j => C i j) (fun j _ => hC i j)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, C i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hC i j) (Finset.mem_univ i))

end

/-! ### Regularity at a fixed time -/

section

open scoped ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

local notation "mΩ" => volume.restrict Ω

private theorem sta_bdd {m : Measure (E 2)} {A : E 2 → ℝ} {c : ℝ} (g : Lp ℝ 2 m)
    (hA : AEStronglyMeasurable A m) (hc : ∀ᵐ x ∂m, |A x| ≤ c) :
    ∃ F : Lp ℝ 2 m, F =ᵐ[m] (fun x => A x * g x) ∧ ‖F‖ ≤ c * ‖g‖ := by
  have h1 : MemLp (fun x => A x * g x) 2 m := by
    refine MemLp.of_le_mul (c := c) (Lp.memLp g) (hA.mul (Lp.aestronglyMeasurable g)) ?_
    filter_upwards [hc] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  refine ⟨h1.toLp _, h1.coeFn_toLp, ?_⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hc, h1.coeFn_toLp] with x hx h2
  rw [h2, norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem sta_G_le (h : H1 Ω V) (u : V) (i : Fin 2) : ‖h.G i u‖ ≤ ‖u‖ := (end_le h u).2 i

private theorem sta_le (h : H1 Ω V) (u : V) : ‖u‖ ≤ ‖h.J u‖ + ∑ i, ‖h.G i u‖ := by
  have h1 := enl_norm h u
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h1, Fin.sum_univ_two, Fin.sum_univ_two]
  nlinarith [norm_nonneg (h.J u), norm_nonneg (h.G 0 u), norm_nonneg (h.G 1 u),
    mul_nonneg (norm_nonneg (h.J u)) (norm_nonneg (h.G 0 u)),
    mul_nonneg (norm_nonneg (h.J u)) (norm_nonneg (h.G 1 u)),
    mul_nonneg (norm_nonneg (h.G 0 u)) (norm_nonneg (h.G 1 u))]

private theorem sta_interp {ε Y A B x y α β γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hY : 1 ≤ Y)
    (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxA : x ≤ A * Y ^ α) (hyB : y ≤ B * Y ^ β)
    (hγ : (1 - ε) * α + ε * β ≤ γ) :
    x ^ (1 - ε) * y ^ ε ≤ (A + 1) * (B + 1) * Y ^ γ := by
  have hY0 : 0 < Y := by linarith
  have h1 : x ^ (1 - ε) ≤ (A + 1) * Y ^ ((1 - ε) * α) := by
    calc x ^ (1 - ε) ≤ ((A + 1) * Y ^ α) ^ (1 - ε) := by
          refine Real.rpow_le_rpow hx (hxA.trans ?_) (by linarith)
          gcongr; linarith
      _ = (A + 1) ^ (1 - ε) * Y ^ ((1 - ε) * α) := by
          rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hY0.le, mul_comm α]
      _ ≤ (A + 1) ^ (1 : ℝ) * Y ^ ((1 - ε) * α) := by
          gcongr
          · linarith
          · linarith
      _ = _ := by rw [Real.rpow_one]
  have h2 : y ^ ε ≤ (B + 1) * Y ^ (ε * β) := by
    calc y ^ ε ≤ ((B + 1) * Y ^ β) ^ ε := by
          refine Real.rpow_le_rpow hy (hyB.trans ?_) hε.le
          gcongr; linarith
      _ = (B + 1) ^ ε * Y ^ (ε * β) := by
          rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hY0.le, mul_comm β]
      _ ≤ (B + 1) ^ (1 : ℝ) * Y ^ (ε * β) := by
          gcongr
          linarith
      _ = _ := by rw [Real.rpow_one]
  calc x ^ (1 - ε) * y ^ ε ≤ ((A + 1) * Y ^ ((1 - ε) * α)) * ((B + 1) * Y ^ (ε * β)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (A + 1) * (B + 1) * Y ^ ((1 - ε) * α + ε * β) := by rw [Real.rpow_add hY0]; ring
    _ ≤ _ := by gcongr

private theorem sta_growth {M : Model 2} {χ₁ : ℝ} (hc : CoefficientAssumptions M χ₁) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ t, |deriv M.Ψ t| ≤ C * (1 + t ^ 6)) ∧
      ∀ t, |deriv (deriv M.Ψ) t| ≤ C * (1 + t ^ 4) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hΨ, -, R₀, R₁, R₂, -, -, -, -, -, -, hcase⟩ := hc
  obtain ⟨C, hC, h2⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv (deriv M.Ψ) t| ≤ C * (1 + t ^ 4) := by
    rcases hcase with ⟨R₃, R₄, h3, h4, h⟩ | ⟨R₅, R₆, q, h5, h6, hq0, hq, -, h⟩
    · refine ⟨R₄, h4.le, fun t => (h t).2.2.trans ?_⟩
      have : 0 ≤ t ^ 4 := by positivity
      nlinarith
    · refine ⟨2 * R₆, by linarith, fun t => (h t).trans ?_⟩
      have h7 : |t| ^ q ≤ 1 + t ^ 4 := by
        rcases le_total |t| 1 with h1 | h1
        · have := Real.rpow_le_one (abs_nonneg t) h1 hq0
          have : 0 ≤ t ^ 4 := by positivity
          linarith
        · have := Real.rpow_le_rpow_of_exponent_le h1 hq.le
          have h8 : |t| ^ (4 : ℝ) = t ^ 4 := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact (by decide : Even 4).pow_abs t
          linarith
      have : 0 ≤ t ^ 4 := by positivity
      nlinarith
  have hd : Differentiable ℝ (deriv M.Ψ) :=
    ((contDiff_succ_iff_deriv (n := 1)).1
      (by rw [one_add_one_eq_two]; exact hΨ)).2.2.differentiable (by simp)
  refine ⟨|deriv M.Ψ 0| + 2 * C, by positivity, fun t => ?_, fun t => (h2 t).trans ?_⟩
  · have hmv : ‖deriv M.Ψ t - deriv M.Ψ 0‖ ≤ (C * (1 + t ^ 4)) * ‖t - 0‖ := by
      refine (convex_uIcc 0 t).norm_image_sub_le_of_norm_deriv_le (fun x _ => hd x)
        (fun x hx => ?_) left_mem_uIcc right_mem_uIcc
      refine (h2 x).trans ?_
      have : |x| ≤ |t| := by
        have := abs_sub_left_of_mem_uIcc hx
        simpa using this
      have : x ^ 4 ≤ t ^ 4 := by
        rw [← (by decide : Even 4).pow_abs x, ← (by decide : Even 4).pow_abs t]
        gcongr
      gcongr
    rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at hmv
    have h3 : |deriv M.Ψ t| ≤ |deriv M.Ψ 0| + C * (1 + t ^ 4) * |t| := by
      have := abs_sub_abs_le_abs_sub (deriv M.Ψ t) (deriv M.Ψ 0)
      linarith
    have h4 : (1 + t ^ 4) * |t| ≤ 2 * (1 + t ^ 6) := by
      have h5 : t ^ 4 = |t| ^ 4 := ((by decide : Even 4).pow_abs t).symm
      have h6 : t ^ 6 = |t| ^ 6 := ((by decide : Even 6).pow_abs t).symm
      rw [h5, h6]
      have h0 := abs_nonneg t
      generalize |t| = s at h0
      rcases le_total s 1 with h1 | h1
      · have : s ^ 4 ≤ 1 := pow_le_one₀ h0 h1
        have : 0 ≤ s ^ 4 := by positivity
        have : 0 ≤ s ^ 6 := by positivity
        nlinarith
      · have h7 : s ≤ s ^ 6 := le_self_pow₀ h1 (by norm_num)
        have h8 : s ^ 5 ≤ s ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
        nlinarith
    have h5 : C * (1 + t ^ 4) * |t| ≤ 2 * C * (1 + t ^ 6) := by nlinarith
    have h6 : 0 ≤ t ^ 6 := by positivity
    nlinarith [mul_nonneg (abs_nonneg (deriv M.Ψ 0)) h6]
  · have : 0 ≤ t ^ 4 := by positivity
    nlinarith [abs_nonneg (deriv M.Ψ 0), mul_nonneg (abs_nonneg (deriv M.Ψ 0)) this]

end

section

open scoped ENNReal ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable [CompleteSpace V]

local notation "mΩ" => volume.restrict Ω

private theorem sta_dom {m : Measure (E 2)} {f : E 2 → ℝ} {c : ℝ} (g : Lp ℝ 2 m)
    (hf : AEStronglyMeasurable f m) (hc : ∀ᵐ x ∂m, |f x| ≤ c * |g x|) :
    ∃ F : Lp ℝ 2 m, F =ᵐ[m] f ∧ ‖F‖ ≤ c * ‖g‖ := by
  have h1 : MemLp f 2 m := MemLp.of_le_mul (c := c) (Lp.memLp g) hf hc
  refine ⟨h1.toLp _, h1.coeFn_toLp, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [hc, h1.coeFn_toLp] with x hx h2
  rw [h2]
  exact hx

omit [CompleteSpace V] in
private theorem sta_quart (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u g : V, ∃ Q : L2 Ω,
      Q =ᵐ[mΩ] (fun x => h.J u x ^ 4 * h.J g x) ∧ ‖Q‖ ≤ C * ‖u‖ ^ 4 * ‖g‖ := by
  obtain ⟨C, hC, h1⟩ := sup_pow hΩ h 8 (by norm_num)
  obtain ⟨C', hC', h2⟩ := sup_pow hΩ h 2 (by norm_num)
  refine ⟨√(C * C'), Real.sqrt_nonneg _, fun u g => ?_⟩
  obtain ⟨-, h4⟩ := sta_cs (h1 u).1 (h2 g).1 (by positivity) (by positivity) (h1 u).2 (h2 g).2
  refine sta_mk (sob_hug2 hΩ h 4 (by norm_num) u g) (by positivity)
    (le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_)))
  · congr 1; ext x; ring
  · rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

omit [CompleteSpace V] in
private theorem sta_pot (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) {χ₁ : ℝ}
    (hc : CoefficientAssumptions M χ₁) {R : ℝ} (_ : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : V, ‖φ‖ ≤ R → ∃ P : L2 Ω,
      P =ᵐ[mΩ] (fun x => deriv M.Ψ (h.J φ x)) ∧ ‖P‖ ≤ C := by
  obtain ⟨Cg, hCg, hg1, -⟩ := sta_growth hc
  obtain ⟨C6, hC6, h6⟩ := sup_pow hΩ h 6 (by norm_num)
  have hΨ : ContDiff ℝ 2 M.Ψ := hc.2.2.2.2.2.2.2.2.2.2.2.1
  have hcont : Continuous (deriv M.Ψ) := hΨ.continuous_deriv (by norm_num)
  refine ⟨Cg * (‖h.J h.one‖ + C6 * R ^ 6), by positivity, fun φ hφ => ?_⟩
  obtain ⟨P6, hP6, hP6n⟩ := sta_mk (h6 φ).1 (by positivity) (h6 φ).2
  have hb : ∀ᵐ x ∂mΩ,
      |deriv M.Ψ (h.J φ x)| ≤ Cg * |(h.J h.one + P6 : L2 Ω) x| := by
    filter_upwards [hP6, h.one_J, Lp.coeFn_add (h.J h.one) P6] with x h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2, abs_of_nonneg (a := 1 + h.J φ x ^ 6) (by positivity)]
    exact hg1 _
  obtain ⟨P, hP, hPn⟩ := sta_dom (h.J h.one + P6)
    (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (h.J φ))) hb
  refine ⟨P, hP, hPn.trans ?_⟩
  gcongr
  refine (norm_add_le _ _).trans ?_
  gcongr
  refine hP6n.trans ?_
  gcongr

private theorem sta_comb {m : Measure (E 2)} (P Z S G₀ G₁ Z₀ Z₁ : Lp ℝ 2 m) (a b c : ℝ) :
    ∫ x, (a * (P x * Z x) + b * (G₀ x * Z₀ x + G₁ x * Z₁ x) - c * (S x * Z x)) ∂m =
      a * ⟪P, Z⟫ + b * (⟪G₀, Z₀⟫ + ⟪G₁, Z₁⟫) - c * ⟪S, Z⟫ := by
  have i1 := (lmt_int P Z).const_mul a
  have i0 : Integrable (fun x => G₀ x * Z₀ x + G₁ x * Z₁ x) m :=
    (lmt_int G₀ Z₀).add (lmt_int G₁ Z₁)
  have i2 := i0.const_mul b
  have i4 : Integrable (fun x => a * (P x * Z x) + b * (G₀ x * Z₀ x + G₁ x * Z₁ x)) m := i1.add i2
  have i3 := (lmt_int S Z).const_mul c
  rw [integral_sub i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, enl_pair, enl_pair, enl_pair, enl_pair,
    integral_add (lmt_int G₀ Z₀) (lmt_int G₁ Z₁)]

omit [CompleteSpace V] in
private theorem sta_Fmu (h : H1 Ω V) (M : Model 2) (χ : ℝ) (φ σ ζ : V) (P : L2 Ω)
    (hP : P =ᵐ[mΩ] fun x => deriv M.Ψ (h.J φ x)) :
    Fmu h M χ φ σ ζ = M.A * ⟪P, h.J ζ⟫ + M.B * (⟪h.G 0 φ, h.G 0 ζ⟫ + ⟪h.G 1 φ, h.G 1 ζ⟫) -
      χ * ⟪h.J σ, h.J ζ⟫ := by
  rw [← sta_comb]
  refine integral_congr_ae ?_
  filter_upwards [hP] with x hx
  rw [hx, Fin.sum_univ_two]
  generalize h.J φ x = a, h.J ζ x = b, h.G 0 φ x = c, h.G 0 ζ x = d, h.G 1 φ x = e,
    h.G 1 ζ x = f, h.J σ x = g
  ring

private theorem sta_nF {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (a p s : H) {A B χ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hχ : 0 < χ) :
    ‖B⁻¹ • (a - A • p + χ • s)‖ ≤ B⁻¹ * (‖a‖ + A * ‖p‖ + χ * ‖s‖) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hB)]
  gcongr
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hχ]

private theorem sta_alg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a p s z : H}
    {A B χ t : ℝ} (hB : 0 < B) (h : ⟪a, z⟫ = A * ⟪p, z⟫ + B * t - χ * ⟪s, z⟫) :
    t = ⟪B⁻¹ • (a - A • p + χ • s), z⟫ := by
  rw [real_inner_smul_left, inner_add_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, h]
  field_simp
  ring

private theorem sta_phiA (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) (χ₁ C₀ : ℝ)
    (hc : CoefficientAssumptions M χ₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ χ, 0 < χ → χ ≤ χ₁ → ∀ φ μ σ : V, ‖φ‖ ^ 2 ≤ C₀ → ‖h.J σ‖ ^ 2 ≤ C₀ →
      (∀ ζ, ⟪h.J μ, h.J ζ⟫ = Fmu h M χ φ σ ζ) → ∀ Y : ℝ, 1 ≤ Y → ‖μ‖ ≤ Y →
      ∃ (P : L2 Ω) (g : Fin 2 → V),
        P =ᵐ[mΩ] (fun x => deriv M.Ψ (h.J φ x)) ∧ ‖P‖ ≤ C ∧ Reg2 h φ g ∧
        (∀ i, ‖g i‖ ≤ C * Y) ∧
        ∀ ζ, ∑ i, ⟪h.G i φ, h.G i ζ⟫ = ⟪M.B⁻¹ • (h.J μ - M.A • P + χ • h.J σ), h.J ζ⟫ := by
  obtain ⟨CP, hCP0, hpot⟩ := sta_pot hΩ h M hc (Real.sqrt_nonneg C₀)
  obtain ⟨C2, hC2, h2⟩ := h2_reg hΩ h
  have hA : 0 < M.A := hc.1
  have hB : 0 < M.B := hc.2.1
  have hχ₁ : 0 < χ₁ := hc.2.2.2.1
  set R := √C₀ with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  set C' := C2 * (M.B⁻¹ * (1 + M.A * CP + χ₁ * R) + R) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨CP + C', by positivity, fun χ hχ hχ1 φ μ σ hφ hσ heq Y hY hμ => ?_⟩
  have hφR : ‖φ‖ ≤ R := Real.le_sqrt_of_sq_le hφ
  have hσR : ‖h.J σ‖ ≤ R := Real.le_sqrt_of_sq_le hσ
  obtain ⟨P, hP, hPC⟩ := hpot φ hφR
  have hweak : ∀ ζ, ∑ i, ⟪h.G i φ, h.G i ζ⟫ =
      ⟪M.B⁻¹ • (h.J μ - M.A • P + χ • h.J σ), h.J ζ⟫ := by
    intro ζ
    rw [Fin.sum_univ_two]
    exact sta_alg hB ((heq ζ).trans (sta_Fmu h M χ φ σ ζ P hP))
  obtain ⟨g, hg, hgn⟩ := h2 φ _ hweak
  refine ⟨P, g, hP, hPC.trans (by linarith), hg, fun i => (hgn i).trans ?_, hweak⟩
  have hF : ‖M.B⁻¹ • (h.J μ - M.A • P + χ • h.J σ)‖ ≤
      M.B⁻¹ * (Y + M.A * CP + χ₁ * R) := by
    refine (sta_nF _ _ _ hA hB hχ).trans ?_
    have := (sob_J_le h μ).trans hμ
    gcongr
  have h3 : ‖h.J φ‖ ≤ R := (sob_J_le h φ).trans hφR
  have e1 : CP ≤ CP * Y := le_mul_of_one_le_right hCP0 hY
  have e2 : R ≤ R * Y := le_mul_of_one_le_right hR0 hY
  calc C2 * (‖M.B⁻¹ • (h.J μ - M.A • P + χ • h.J σ)‖ + ‖h.J φ‖)
      ≤ C2 * (M.B⁻¹ * (Y + M.A * CP + χ₁ * R) + R) := by gcongr
    _ ≤ C2 * (M.B⁻¹ * (Y + M.A * (CP * Y) + χ₁ * (R * Y)) + R * Y) := by gcongr
    _ = C' * Y := by rw [hC']; ring
    _ ≤ (CP + C') * Y := by gcongr; linarith

omit [CompleteSpace V] in
private theorem sta_potV (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) {χ₁ : ℝ}
    (hc : CoefficientAssumptions M χ₁) {R : ℝ} (_ : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : V) (g : Fin 2 → V), ‖φ‖ ≤ R → Reg2 h φ g → ∃ w : V,
      h.J w =ᵐ[mΩ] (fun x => deriv M.Ψ (h.J φ x)) ∧
      ‖w‖ ≤ ‖h.J w‖ + C * ∑ i, ‖g i‖ := by
  obtain ⟨Cg, hCg, -, hg2⟩ := sta_growth hc
  obtain ⟨C4, hC4, h4⟩ := sta_quart hΩ h
  obtain ⟨Cs, -, hs⟩ := sup_bd hΩ h (ε := 1) one_pos le_rfl
  have hΨ : ContDiff ℝ 2 M.Ψ := hc.2.2.2.2.2.2.2.2.2.2.2.1
  have hΨ1 : ContDiff ℝ 1 (deriv M.Ψ) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 (by rw [one_add_one_eq_two]; exact hΨ)).2.2
  refine ⟨Cg * (1 + C4 * R ^ 4), by positivity, fun φ g hφ hg => ?_⟩
  obtain ⟨w, hw, hw'⟩ := h1_comp hΩ h hΨ1 φ (hs φ g hg)
  refine ⟨w, hw, (sta_le h w).trans ?_⟩
  rw [Finset.mul_sum]
  gcongr with i _
  obtain ⟨Q, hQ, hQn⟩ := h4 φ (g i)
  have hb : ∀ᵐ x ∂mΩ,
      ‖h.G i w x‖ ≤ Cg * ‖(h.J (g i) + Q : L2 Ω) x‖ := by
    filter_upwards [hw' i, hQ, Lp.coeFn_add (h.J (g i)) Q] with x h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2, ← hg i, norm_mul, Real.norm_eq_abs,
      show h.J (g i) x + h.J φ x ^ 4 * h.J (g i) x = (1 + h.J φ x ^ 4) * h.J (g i) x by ring,
      norm_mul, Real.norm_eq_abs (1 + _), abs_of_nonneg (a := 1 + h.J φ x ^ 4) (by positivity),
      ← mul_assoc]
    gcongr
    exact hg2 _
  refine (Lp.norm_le_mul_norm_of_ae_le_mul hb).trans ?_
  rw [mul_assoc]
  gcongr
  calc ‖h.J (g i) + Q‖ ≤ ‖h.J (g i)‖ + ‖Q‖ := norm_add_le _ _
    _ ≤ ‖g i‖ + C4 * R ^ 4 * ‖g i‖ := by
        have := sob_J_le h (g i)
        gcongr
        refine hQn.trans ?_
        gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
-- the proof combines many constants
private theorem sta_phiB (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) (χ₁ C₀ : ℝ)
    (hc : CoefficientAssumptions M χ₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ χ, 0 < χ → χ ≤ χ₁ → ∀ φ μ σ : V, ‖φ‖ ^ 2 ≤ C₀ → ‖h.J σ‖ ^ 2 ≤ C₀ →
      (∀ ζ, ⟪h.J μ, h.J ζ⟫ = Fmu h M χ φ σ ζ) → ∀ Y : ℝ, 1 ≤ Y → ‖μ‖ ≤ Y → ‖σ‖ ≤ Y →
      ∃ (g : Fin 2 → V) (k : Fin 2 → Fin 2 → V) (f : V), Reg2 h φ g ∧ (∀ i, Reg2 h (g i) (k i)) ∧
        (∀ ζ, ∑ i, ⟪h.G i φ, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫) ∧
        (∀ i, ‖g i‖ ≤ C * Y ^ (1 / 2 : ℝ)) ∧ (∀ i j, ‖k i j‖ ≤ C * Y) ∧ ‖f‖ ≤ C * Y ∧
        ‖h.J f‖ ≤ C * Y ^ (1 / 2 : ℝ) := by
  obtain ⟨CA, hCA, hA⟩ := sta_phiA hΩ h M χ₁ C₀ hc
  obtain ⟨CV, hCV, hV⟩ := sta_potV hΩ h M hc (Real.sqrt_nonneg C₀)
  obtain ⟨C2, hC2, h2⟩ := h2_reg hΩ h
  obtain ⟨C3, hC3, h3⟩ := h3_reg hΩ h
  have hA0 : 0 < M.A := hc.1
  have hB : 0 < M.B := hc.2.1
  have hχ₁ : 0 < χ₁ := hc.2.2.2.1
  set R := √C₀ with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  set Cw := CA + CV * (CA + CA) with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  set Cf := M.B⁻¹ * (1 + M.A * Cw + χ₁) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  set CJ := √(2 * (R * Cf)) with hCJ
  have hCJ0 : 0 ≤ CJ := Real.sqrt_nonneg _
  refine ⟨C2 * (CJ + R) + C3 * (Cf + R) + Cf + CJ, by positivity,
    fun χ hχ hχ1 φ μ σ hφ hσ heq Y hY hμ hσY => ?_⟩
  have hφR : ‖φ‖ ≤ R := Real.le_sqrt_of_sq_le hφ
  have hY0 : 0 < Y := by linarith
  obtain ⟨P, g₀, hP, hPn, hg₀, hg₀n, hw₀⟩ := hA χ hχ hχ1 φ μ σ hφ hσ heq Y hY hμ
  obtain ⟨w, hw, hwn⟩ := hV φ g₀ hφR hg₀
  have hJw : h.J w = P := Lp.ext (hw.trans hP.symm)
  have hwY : ‖w‖ ≤ Cw * Y := by
    refine hwn.trans ?_
    rw [hJw, Fin.sum_univ_two]
    have h0 := hg₀n 0
    have h1 := hg₀n 1
    have e1 : CA ≤ CA * Y := le_mul_of_one_le_right hCA hY
    calc ‖P‖ + CV * (‖g₀ 0‖ + ‖g₀ 1‖) ≤ CA * Y + CV * (CA * Y + CA * Y) := by
          gcongr; exact hPn.trans e1
      _ = Cw * Y := by rw [hCw]; ring
  set f : V := M.B⁻¹ • (μ - M.A • w + χ • σ) with hf
  have hJf : h.J f = M.B⁻¹ • (h.J μ - M.A • P + χ • h.J σ) := by
    rw [hf, map_smul, map_add, map_sub, map_smul, map_smul, hJw]
  have hfY : ‖f‖ ≤ Cf * Y := by
    refine (sta_nF _ _ _ hA0 hB hχ).trans ?_
    calc M.B⁻¹ * (‖μ‖ + M.A * ‖w‖ + χ * ‖σ‖) ≤ M.B⁻¹ * (Y + M.A * (Cw * Y) + χ₁ * Y) := by
          gcongr
      _ = Cf * Y := by rw [hCf]; ring
  have hwk : ∀ ζ, ∑ i, ⟪h.G i φ, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫ := by
    intro ζ; rw [hJf]; exact hw₀ ζ
  have hYh : Y ^ (1 / 2 : ℝ) = √Y := (Real.sqrt_eq_rpow Y).symm
  have hY1 : 1 ≤ √Y := Real.one_le_sqrt.2 hY
  have hJfn : ‖h.J f‖ ≤ CJ * √Y := by
    rw [hCJ, ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, ← hwk f, Fin.sum_univ_two]
    have key : ∀ i, ⟪h.G i φ, h.G i f⟫ ≤ R * (Cf * Y) := fun i =>
      (real_inner_le_norm _ _).trans (mul_le_mul ((sta_G_le h φ i).trans hφR)
        ((sta_G_le h f i).trans hfY) (norm_nonneg _) hR0)
    calc _ ≤ R * (Cf * Y) + R * (Cf * Y) := add_le_add (key 0) (key 1)
      _ = _ := by ring
  have hJφ : ‖h.J φ‖ ≤ R := (sob_J_le h φ).trans hφR
  obtain ⟨g, k, hg, hk, hkn⟩ := h3 φ f hwk
  obtain ⟨g', hg', hgn⟩ := h2 φ (h.J f) hwk
  have hgg : ∀ i, g i = g' i := fun i => h.inj ((hg i).trans (hg' i).symm)
  refine ⟨g, k, f, hg, hk, hwk, fun i => ?_, fun i j => ?_, ?_, ?_⟩
  · rw [hgg i, hYh]
    have e2 : R ≤ R * √Y := le_mul_of_one_le_right hR0 hY1
    calc ‖g' i‖ ≤ C2 * (CJ * √Y + R * √Y) := (hgn i).trans (by gcongr; exact hJφ.trans e2)
      _ = C2 * (CJ + R) * √Y := by ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ C3 * (Cf + R) := by positivity
          linarith
  · have e2 : R ≤ R * Y := le_mul_of_one_le_right hR0 hY
    calc ‖k i j‖ ≤ C3 * (Cf * Y + R * Y) := (hkn i j).trans (by gcongr; exact hJφ.trans e2)
      _ = C3 * (Cf + R) * Y := by ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ C2 * (CJ + R) := by positivity
          linarith
  · refine hfY.trans ?_
    gcongr
    have : 0 ≤ C2 * (CJ + R) := by positivity
    have : 0 ≤ C3 * (Cf + R) := by positivity
    linarith
  · rw [hYh]
    refine hJfn.trans ?_
    gcongr
    have : 0 ≤ C2 * (CJ + R) := by positivity
    have : 0 ≤ C3 * (Cf + R) := by positivity
    linarith

end

section

open scoped ENNReal RealInnerProductSpace
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

variable [CompleteSpace V]

local notation "mΩ" => volume.restrict Ω

private theorem sta_ie {m : Measure (E 2)} {a b c d : Lp ℝ 2 m}
    (h : (fun x => a x * b x) =ᵐ[m] fun x => c x * d x) : ⟪a, b⟫ = ⟪c, d⟫ := by
  rw [enl_pair, enl_pair]
  exact integral_congr_ae h

private theorem sta_ie2 {m : Measure (E 2)} {a b c d e f : Lp ℝ 2 m}
    (h : (fun x => a x * b x) =ᵐ[m] fun x => c x * d x + e x * f x) :
    ⟪a, b⟫ = ⟪c, d⟫ + ⟪e, f⟫ := by
  rw [enl_pair, enl_pair, enl_pair, integral_congr_ae h]
  exact integral_add (lmt_int c d) (lmt_int e f)

omit [CompleteSpace V] in
private theorem sta_mulE (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u g : V) (Y α β γ : ℝ), 1 ≤ Y → ‖u‖ ≤ A * Y →
      ‖h.J g‖ ≤ A * Y ^ α → ‖g‖ ≤ A * Y ^ β → 1 + ((1 - ε) * α + ε * β) ≤ γ →
      ∃ F : L2 Ω, F =ᵐ[mΩ] (fun x => h.J u x * h.J g x) ∧ ‖F‖ ≤ C * Y ^ γ := by
  obtain ⟨C, hC, h1⟩ := mul_l2 hΩ h hε hε1
  refine ⟨C * A * ((A + 1) * (A + 1)), by positivity,
    fun u g Y α β γ hY hu hJ hg hγ => ?_⟩
  have hY0 : 0 < Y := by linarith
  obtain ⟨h2, h3⟩ := h1 u g
  obtain ⟨F, hF, hFn⟩ := sta_mk h2 (by positivity) h3
  refine ⟨F, hF, hFn.trans ?_⟩
  have h4 := sta_interp hε hε1 hY hA hA (norm_nonneg _) (norm_nonneg _) hJ hg le_rfl
  calc C * ‖u‖ * (‖h.J g‖ ^ (1 - ε) * ‖g‖ ^ ε)
      ≤ C * (A * Y) * ((A + 1) * (A + 1) * Y ^ ((1 - ε) * α + ε * β)) := by gcongr
    _ = C * A * ((A + 1) * (A + 1)) * Y ^ (1 + ((1 - ε) * α + ε * β)) := by
        rw [Real.rpow_add hY0 1, Real.rpow_one]; ring
    _ ≤ _ := by gcongr

omit [CompleteSpace V] in
private theorem sta_supE (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : V) (g : Fin 2 → V) (Y α β γ : ℝ), 1 ≤ Y →
      Reg2 h u g → ‖u‖ ≤ A * Y ^ α → (∀ i, ‖g i‖ ≤ A * Y ^ β) → α ≤ β →
      (1 - ε) * α + ε * β ≤ γ → ∀ᵐ x ∂mΩ, |h.J u x| ≤ C * Y ^ γ := by
  obtain ⟨C, hC, h1⟩ := sup_bd hΩ h hε hε1
  refine ⟨C * ((A + 1) * (3 * A + 1)), by positivity,
    fun u g Y α β γ hY hg hu hgn hαβ hγ => ?_⟩
  have hY0 : 0 < Y := by linarith
  have h2 : ‖u‖ + ∑ i, ‖g i‖ ≤ 3 * A * Y ^ β := by
    rw [Fin.sum_univ_two]
    have h3 : A * Y ^ α ≤ A * Y ^ β := by gcongr
    linarith [hgn 0, hgn 1]
  have h4 := sta_interp hε hε1 hY hA (B := 3 * A) (by positivity) (norm_nonneg _)
    (by positivity) hu h2 hγ
  filter_upwards [h1 u g hg] with x hx
  refine hx.trans ?_
  rw [mul_assoc]
  gcongr

omit [CompleteSpace V] in
private theorem sta_add_ae {m : Measure (E 2)} {F F' : Lp ℝ 2 m} {f f' : E 2 → ℝ} (h : F =ᵐ[m] f)
    (h' : F' =ᵐ[m] f') : (F + F' : Lp ℝ 2 m) =ᵐ[m] fun x => f x + f' x := by
  filter_upwards [h, h', Lp.coeFn_add F F'] with x h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2]

omit [CompleteSpace V] in
private theorem sta_mulb (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (q z : V) {R : ℝ}
    (h0 : ∀ᵐ x ∂mΩ, |h.J z x| ≤ R)
    (h1 : ∀ i, ∀ᵐ x ∂mΩ, |h.G i z x| ≤ R) :
    ∃ w : V, h.J w =ᵐ[mΩ] (fun x => h.J q x * h.J z x) ∧
      ∀ i, h.G i w =ᵐ[mΩ] fun x => h.J q x * h.G i z x + h.J z x * h.G i q x := by
  refine h1_mul hΩ h q z ?_ fun i => ?_
  · obtain ⟨F, hF, -⟩ := sta_bdd (h.J q) (Lp.aestronglyMeasurable (h.J z)) h0
    refine (memLp_congr_ae ?_).1 (Lp.memLp F)
    filter_upwards [hF] with x hx
    rw [hx, mul_comm]
  · obtain ⟨F, hF, -⟩ := sta_bdd (h.J q) (Lp.aestronglyMeasurable (h.G i z)) (h1 i)
    obtain ⟨F', hF', -⟩ := sta_bdd (h.G i q) (Lp.aestronglyMeasurable (h.J z)) h0
    refine (memLp_congr_ae ?_).1 (Lp.memLp (F + F'))
    filter_upwards [sta_add_ae hF hF'] with x hx
    rw [hx, mul_comm (h.G i z x)]

omit [CompleteSpace V] in
private theorem sta_test_bdd (h : H1 Ω V) {z : V} {η : E 2 → ℝ} (hη : IsTestFunctionOn univ η)
    (h0 : h.J z =ᵐ[mΩ] η)
    (h1 : ∀ i, h.G i z =ᵐ[mΩ] partialDeriv i η) :
    ∃ R : ℝ, (∀ᵐ x ∂mΩ, |h.J z x| ≤ R) ∧
      ∀ i, ∀ᵐ x ∂mΩ, |h.G i z x| ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hη.2.1.exists_bound_of_continuous hη.1.continuous
  have h2 : ∀ i, ∃ R : ℝ, ∀ x, ‖partialDeriv i η x‖ ≤ R := fun i => by
    have hc : Continuous (partialDeriv i η) :=
      (hη.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hη.2.1.fderiv_apply (𝕜 := ℝ) _).exists_bound_of_continuous hc
  choose R hR using h2
  refine ⟨|R₀| + ∑ i, |R i|, ?_, fun i => ?_⟩
  · filter_upwards [h0] with x hx
    rw [hx]
    have : 0 ≤ ∑ i, |R i| := by positivity
    linarith [hR₀ x, le_abs_self R₀, Real.norm_eq_abs (η x)]
  · filter_upwards [h1 i] with x hx
    rw [hx]
    have := Finset.single_le_sum (f := fun i => |R i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    linarith [hR i x, le_abs_self (R i), Real.norm_eq_abs (partialDeriv i η x), abs_nonneg R₀]

omit [CompleteSpace V] in
private theorem sta_force (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q φ f : V) (g : Fin 2 → V)
      (k : Fin 2 → Fin 2 → V) (Y : ℝ), 1 ≤ Y → Reg2 h φ g → (∀ i, Reg2 h (g i) (k i)) →
      (∀ ζ, ∑ i, ⟪h.G i φ, h.G i ζ⟫ = ⟪h.J f, h.J ζ⟫) → ‖q‖ ≤ A * Y → ‖φ‖ ≤ A →
      (∀ i, ‖g i‖ ≤ A * Y ^ (1 / 2 : ℝ)) → (∀ i j, ‖k i j‖ ≤ A * Y) → ‖f‖ ≤ A * Y →
      ‖h.J f‖ ≤ A * Y ^ (1 / 2 : ℝ) → ∃ (Φ : Fin 2 → V) (R : L2 Ω),
        (∀ i, h.J (Φ i) =ᵐ[mΩ] fun x => h.J q x * h.G i φ x) ∧
        (∀ ζ, ∑ i, ⟪h.J (Φ i), h.G i ζ⟫ = ⟪R, h.J ζ⟫) ∧
        (∀ i, ‖h.J (Φ i)‖ ≤ C * Y ^ (1 + ε)) ∧ (∀ i, ‖Φ i‖ ≤ C * Y ^ (3 / 2 + ε)) ∧
        ‖R‖ ≤ C * Y ^ (3 / 2 + ε) := by
  obtain ⟨C1, hC1, h1⟩ := sta_mulE hΩ h hε hε1 hA
  obtain ⟨C2, hC2, h2⟩ := sta_supE hΩ h hε hε1 hA
  refine ⟨5 * C1 + 5 * (C2 * A), by positivity,
    fun q φ f g k Y hY hg hk hf hq hφ hgn hkn hfn hJf => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hY1 : Y ^ (1 : ℝ) = Y := Real.rpow_one Y
  have a1 : ∀ i, ∃ F : L2 Ω, F =ᵐ[mΩ] (fun x => h.J q x * h.J (g i) x) ∧
      ‖F‖ ≤ C1 * Y ^ (1 + ε) := fun i => by
    refine h1 q (g i) Y 0 (1 / 2) _ hY hq ?_ (hgn i) (by linarith)
    rw [hg i, Real.rpow_zero, mul_one]
    exact (sta_G_le h φ i).trans hφ
  have a2 : ∀ i j, ∃ F : L2 Ω, F =ᵐ[mΩ] (fun x => h.J q x * h.J (k i j) x) ∧
      ‖F‖ ≤ C1 * Y ^ (3 / 2 + ε) := fun i j => by
    refine h1 q (k i j) Y (1 / 2) 1 _ hY hq ?_ (by rw [hY1]; exact hkn i j) (by linarith)
    rw [hk i j]
    exact (sta_G_le h (g i) j).trans (hgn i)
  have a3 : ∀ i j, ∃ F : L2 Ω, F =ᵐ[mΩ] (fun x => h.J (g i) x * h.G j q x) ∧
      ‖F‖ ≤ C2 * A * Y ^ (3 / 2 + ε) := fun i j => by
    have b1 := h2 (g i) (k i) Y (1 / 2) 1 (1 / 2 + ε) hY (hk i) (hgn i)
      (by rw [hY1]; exact hkn i) (by norm_num) (by linarith)
    obtain ⟨F, hF, hFn⟩ := sta_bdd (h.G j q) (Lp.aestronglyMeasurable (h.J (g i))) b1
    refine ⟨F, hF, hFn.trans ?_⟩
    have b2 : ‖h.G j q‖ ≤ A * Y := (sta_G_le h q j).trans hq
    calc C2 * Y ^ (1 / 2 + ε) * ‖h.G j q‖ ≤ C2 * Y ^ (1 / 2 + ε) * (A * Y) := by gcongr
      _ = C2 * A * (Y ^ (1 / 2 + ε) * Y ^ (1 : ℝ)) := by rw [hY1]; ring
      _ = _ := by rw [← Real.rpow_add hY0]; congr 2; ring
  obtain ⟨T, hT, hTn⟩ := h1 q f Y (1 / 2) 1 (3 / 2 + ε) hY hq hJf (by rw [hY1]; exact hfn)
    (by linarith)
  choose F hF hFn using a1
  choose Q hQ hQn using a2
  choose S hS hSn using a3
  have hQS : ∀ i j, (Q i j + S i j : L2 Ω) =ᵐ[mΩ]
      fun x => h.J q x * h.G j (g i) x + h.J (g i) x * h.G j q x := fun i j => by
    have := sta_add_ae (hQ i j) (hS i j)
    rwa [hk i j] at this
  have a4 : ∀ i, ∃ w : V, h.J w =ᵐ[mΩ] (fun x => h.J q x * h.J (g i) x) ∧
      ∀ j, h.G j w =ᵐ[mΩ]
        fun x => h.J q x * h.G j (g i) x + h.J (g i) x * h.G j q x := fun i =>
    h1_mul hΩ h q (g i) ((memLp_congr_ae (hF i)).1 (Lp.memLp _))
      fun j => (memLp_congr_ae (hQS i j)).1 (Lp.memLp _)
  choose Φ hΦ hΦ' using a4
  have hJΦ : ∀ i, h.J (Φ i) = F i := fun i => Lp.ext ((hΦ i).trans (hF i).symm)
  have hGΦ : ∀ i j, h.G j (Φ i) = Q i j + S i j := fun i j =>
    Lp.ext ((hΦ' i j).trans (hQS i j).symm)
  have hYe : Y ^ (1 + ε) ≤ Y ^ (3 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hP1 : 0 ≤ C1 * Y ^ (1 + ε) := by positivity
  have hP2 : 0 ≤ C1 * Y ^ (3 / 2 + ε) := by positivity
  have hP3 : 0 ≤ C2 * A * Y ^ (3 / 2 + ε) := by positivity
  have hP4 : 0 ≤ C2 * A * Y ^ (1 + ε) := by positivity
  refine ⟨Φ, T - (S 0 0 + S 1 1), fun i => ?_, fun ζ => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · have := hΦ i
    rwa [hg i] at this
  · have hcl : IsClosed {ζ : V | ∑ i, ⟪h.J (Φ i), h.G i ζ⟫ = ⟪T - (S 0 0 + S 1 1), h.J ζ⟫} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine hcl.closure_subset_iff.2 ?_ (h.dense ζ)
    rintro z ⟨η, hη, h3, h4, -⟩
    obtain ⟨R, hR0, hR1⟩ := sta_test_bdd h hη h3 h4
    obtain ⟨w, hw, hw'⟩ := sta_mulb hΩ h q z hR0 hR1
    have e0 := hf w
    have e1 : ⟪h.J f, h.J w⟫ = ⟪T, h.J z⟫ := sta_ie (by
      filter_upwards [hw, hT] with x h5 h6
      rw [h5, h6]; ring)
    have e2 : ∀ i, ⟪h.G i φ, h.G i w⟫ = ⟪h.J (Φ i), h.G i z⟫ + ⟪S i i, h.J z⟫ := fun i =>
      sta_ie2 (by
        filter_upwards [hw' i, hΦ i, hS i i] with x h5 h6 h7
        rw [h5, h6, h7, hg i]; ring)
    rw [e1, Fin.sum_univ_two, e2 0, e2 1] at e0
    change ∑ i, ⟪h.J (Φ i), h.G i z⟫ = ⟪T - (S 0 0 + S 1 1), h.J z⟫
    rw [Fin.sum_univ_two, inner_sub_left, inner_add_left]
    linarith
  · rw [hJΦ i]
    refine (hFn i).trans ?_
    linarith
  · refine (sta_le h (Φ i)).trans ?_
    rw [hJΦ i, Fin.sum_univ_two, hGΦ i 0, hGΦ i 1]
    have b1 := norm_add_le (Q i 0) (S i 0)
    have b2 := norm_add_le (Q i 1) (S i 1)
    have b3 : C1 * Y ^ (1 + ε) ≤ C1 * Y ^ (3 / 2 + ε) := by gcongr
    linarith [hFn i, hQn i 0, hQn i 1, hSn i 0, hSn i 1]
  · have b1 := norm_sub_le T (S 0 0 + S 1 1)
    have b2 := norm_add_le (S 0 0) (S 1 1)
    linarith [hSn 0 0, hSn 1 1]

end

section

open scoped ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable [CompleteSpace V]

local notation "mΩ" => volume.restrict Ω

private theorem sta_quad {x y c d e j C : ℝ} (hC : 0 ≤ C) (n0 : 0 ≤ x) (n1 : 0 ≤ y) (m0 : 0 ≤ c)
    (m1 : 0 ≤ d) (m2 : 0 ≤ e) (hj : j ≤ C * (x + y))
    (h : x ^ 2 + y ^ 2 ≤ e * j + (c * x + d * y)) : x + y ≤ 2 * (C * e + (c + d)) := by
  have d1 : e * j ≤ e * (C * (x + y)) := by gcongr
  have c1 : (x + y) ^ 2 ≤ 2 * (C * e + (c + d)) * (x + y) := by
    nlinarith [sq_nonneg (x - y), mul_nonneg m0 n1, mul_nonneg m1 n0]
  rcases (add_nonneg n0 n1).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

private theorem sta_press (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (p : V) (γ R : L2 Ω) (F : Fin 2 → L2 Ω), (∫ x in Ω, h.J p x = 0) →
      (∀ ζ, ∑ i, ⟪h.G i p, h.G i ζ⟫ = ⟪γ, h.J ζ⟫ + ∑ i, ⟪F i, h.G i ζ⟫) →
      (∀ ζ, ∑ i, ⟪F i, h.G i ζ⟫ = ⟪R, h.J ζ⟫) →
      ‖p‖ ≤ C * (‖γ‖ + (‖F 0‖ + ‖F 1‖)) ∧
        ∃ g : Fin 2 → V, Reg2 h p g ∧ ∀ i, ‖g i‖ ≤ C * (‖γ‖ + ‖R‖ + ‖p‖) := by
  obtain ⟨C1, hC1, h1⟩ := poincare hΩ h
  obtain ⟨C2, hC2, h2⟩ := h2_reg hΩ h
  refine ⟨(C1 + 1) * (2 * (C1 + 1)) + C2, by positivity, fun p γ R F hp h3 h4 => ⟨?_, ?_⟩⟩
  · have a1 := h1 p
    rw [hp, abs_zero, add_zero, Fin.sum_univ_two] at a1
    have a2 := h3 p
    rw [Fin.sum_univ_two, Fin.sum_univ_two, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at a2
    have a3 := sta_le h p
    rw [Fin.sum_univ_two] at a3
    have b1 := real_inner_le_norm γ (h.J p)
    have b2 := real_inner_le_norm (F 0) (h.G 0 p)
    have b3 := real_inner_le_norm (F 1) (h.G 1 p)
    have c2 := sta_quad hC1 (norm_nonneg (h.G 0 p)) (norm_nonneg (h.G 1 p)) (norm_nonneg (F 0))
      (norm_nonneg (F 1)) (norm_nonneg γ) a1 (by linarith)
    have c3 : ‖p‖ ≤ (C1 + 1) * (‖h.G 0 p‖ + ‖h.G 1 p‖) := by linarith
    have m := add_nonneg (norm_nonneg (F 0)) (norm_nonneg (F 1))
    have m2 := norm_nonneg γ
    calc ‖p‖ ≤ (C1 + 1) * (2 * (C1 * ‖γ‖ + (‖F 0‖ + ‖F 1‖))) := c3.trans (by gcongr)
      _ ≤ (C1 + 1) * (2 * ((C1 + 1) * (‖γ‖ + (‖F 0‖ + ‖F 1‖)))) := by
          gcongr
          have := mul_nonneg hC1 m
          linarith
      _ = (C1 + 1) * (2 * (C1 + 1)) * (‖γ‖ + (‖F 0‖ + ‖F 1‖)) := by ring
      _ ≤ _ := by gcongr; linarith
  · obtain ⟨g, hg, hgn⟩ := h2 p (γ + R) (fun ζ => by rw [h3 ζ, h4 ζ, inner_add_left])
    refine ⟨g, hg, fun i => (hgn i).trans ?_⟩
    have a1 := norm_add_le γ R
    have a2 := sob_J_le h p
    have a3 : 0 ≤ (C1 + 1) * (2 * (C1 + 1)) := by positivity
    calc C2 * (‖γ + R‖ + ‖h.J p‖) ≤ C2 * (‖γ‖ + ‖R‖ + ‖p‖) := by gcongr
      _ ≤ _ := by gcongr; linarith

private theorem sta_comb3 {m : Measure (E 2)} (P₀ P₁ Q G₀ G₁ Z : Lp ℝ 2 m) :
    ∫ x, (P₀ x * G₀ x + P₁ x * G₁ x + Q x * Z x) ∂m = ⟪P₀, G₀⟫ + ⟪P₁, G₁⟫ + ⟪Q, Z⟫ := by
  have i0 : Integrable (fun x => P₀ x * G₀ x + P₁ x * G₁ x) m :=
    (lmt_int P₀ G₀).add (lmt_int P₁ G₁)
  rw [integral_add i0 (lmt_int Q Z), integral_add (lmt_int _ _) (lmt_int _ _),
    ← enl_pair, ← enl_pair, ← enl_pair]

private theorem sta_clm {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : W →L[ℝ] H) (P : H) : ∃ l : W →L[ℝ] ℝ, (∀ ζ, l ζ = ⟪P, L ζ⟫) ∧
      ∀ c : ℝ, 0 ≤ c → (∀ ζ, ‖L ζ‖ ≤ c * ‖ζ‖) → ‖l‖ ≤ c * ‖P‖ := by
  refine ⟨(innerSL ℝ P).comp L, fun ζ => rfl, fun c hc hL => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ => ?_
  refine (norm_inner_le_norm (𝕜 := ℝ) P (L ζ)).trans ?_
  calc ‖P‖ * ‖L ζ‖ ≤ ‖P‖ * (c * ‖ζ‖) := by gcongr; exact hL ζ
    _ = c * ‖P‖ * ‖ζ‖ := by ring

omit [CompleteSpace V] in
private theorem sta_fun (h : H1 Ω V) (P : Fin 2 → L2 Ω) (Q : L2 Ω) : ∃ l : V →L[ℝ] ℝ,
    (∀ ζ, l ζ = ∫ x in Ω, (P 0 x * h.G 0 ζ x + P 1 x * h.G 1 ζ x + Q x * h.J ζ x)) ∧
      ‖l‖ ≤ ‖P 0‖ + ‖P 1‖ + ‖Q‖ := by
  obtain ⟨l0, h0, h0'⟩ := sta_clm (h.G 0) (P 0)
  obtain ⟨l1, h1, h1'⟩ := sta_clm (h.G 1) (P 1)
  obtain ⟨l2, h2, h2'⟩ := sta_clm h.J Q
  refine ⟨l0 + l1 + l2, fun ζ => ?_, ?_⟩
  · rw [sta_comb3, ← h0, ← h1, ← h2]
    rfl
  · have a0 := h0' 1 zero_le_one (fun ζ => by rw [one_mul]; exact sta_G_le h ζ 0)
    have a1 := h1' 1 zero_le_one (fun ζ => by rw [one_mul]; exact sta_G_le h ζ 1)
    have a2 := h2' 1 zero_le_one (fun ζ => by rw [one_mul]; exact sob_J_le h ζ)
    refine norm_add₃_le.trans ?_
    linarith

omit [CompleteSpace V] in
private theorem sta_ladyE (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u g : V,
    ∃ F : L2 Ω, F =ᵐ[mΩ] (fun x => h.J u x * h.J g x) ∧
      ‖F‖ ^ 2 ≤ C * (‖h.J u‖ * ‖u‖ * (‖h.J g‖ * ‖g‖)) := by
  obtain ⟨C, hC, h1⟩ := lady hΩ h
  obtain ⟨C', -, h2⟩ := sup_pow hΩ h 2 (by norm_num)
  refine ⟨√C * √C, by positivity, fun u g => ?_⟩
  have h3 : ∀ w : V, ∫ x in Ω, (h.J w x ^ 2) ^ 2 ≤ (√C * (‖h.J w‖ * ‖w‖)) ^ 2 := fun w => by
    refine le_trans (le_of_eq ?_) ((h1 w).trans (le_of_eq ?_))
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change (h.J w x ^ 2) ^ 2 = h.J w x ^ 4
      ring
    · rw [mul_pow, Real.sq_sqrt hC]; ring
  obtain ⟨-, h5⟩ := sta_cs (h2 u).1 (h2 g).1 (by positivity) (by positivity) (h3 u) (h3 g)
  have h6 := ((mul_l2 hΩ h one_pos le_rfl).choose_spec.2 u g).1
  refine ⟨h6.toLp _, h6.coeFn_toLp, ?_⟩
  rw [lp_norm_sq h6.coeFn_toLp]
  refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
  · congr 1; ext x; ring
  · ring

private theorem sta_lin {m : Measure (E 2)} (o a b d : Lp ℝ 2 m) (ho : o =ᵐ[m] fun _ => 1)
    {f : E 2 → ℝ} (hf : AEStronglyMeasurable f m) {R : ℝ}
    (hR : ∀ x, |f x| ≤ R * (1 + |a x| + |b x| + |d x|)) (hR0 : 0 ≤ R) :
    ∃ F : Lp ℝ 2 m, F =ᵐ[m] f ∧ ‖F‖ ≤ R * (‖o‖ + ‖a‖ + ‖b‖ + ‖d‖) := by
  obtain ⟨F, hF, hFn⟩ := sta_dom (c := R) (|o| + |a| + |b| + |d|) hf (by
    filter_upwards [ho, sta_add_ae (sta_add_ae (sta_add_ae (Lp.coeFn_abs o) (Lp.coeFn_abs a))
      (Lp.coeFn_abs b)) (Lp.coeFn_abs d)] with x h1 h2
    rw [h2, h1, abs_one, abs_of_nonneg (a := 1 + |a x| + |b x| + |d x|) (by positivity)]
    exact hR x)
  refine ⟨F, hF, hFn.trans ?_⟩
  gcongr
  have e1 := norm_add_le (|o| + |a| + |b|) |d|
  have e2 := norm_add_le (|o| + |a|) |b|
  have e3 := norm_add_le |o| |a|
  simp only [norm_abs_eq_norm] at e1 e2 e3
  linarith

end

section

open scoped ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

local notation "mΩ" => volume.restrict Ω

private theorem sta_lphi (h : H1 Ω V) (M : Model 2) {χ₁ : ℝ} (hc : CoefficientAssumptions M χ₁)
    {A : ℝ} (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ μ σ : V) (v P : Fin 2 → L2 Ω) (Y : ℝ), 1 ≤ Y →
      ‖φ‖ ≤ A → ‖h.J σ‖ ≤ A → ‖μ‖ ≤ Y →
      (∀ i, P i =ᵐ[mΩ] fun x => h.J φ x * v i x) →
      ∃ l : V →L[ℝ] ℝ, (∀ ζ, l ζ = Fphi h M φ μ σ v ζ) ∧ ‖l‖ ≤ C * Y + (‖P 0‖ + ‖P 1‖) := by
  obtain ⟨-, -, -, -, hm, -, ⟨m₀, m₁, n₀, n₁, hm₀, hm₁, -, -, hmn⟩, hΛ, hΘ, -, -, -, -,
    R₀, R₁, R₂, hR₀, -, -, hgr, -, -, -⟩ := hc
  refine ⟨2 * m₁ + R₀ * (‖h.J h.one‖ + A + A + 1), by positivity,
    fun φ μ σ v P Y hY hφ hσ hμ hP => ?_⟩
  have aφ := Lp.aestronglyMeasurable (h.J φ)
  have aσ := Lp.aestronglyMeasurable (h.J σ)
  have aμ := Lp.aestronglyMeasurable (h.J μ)
  have b1 : ∀ i, ∃ F : L2 Ω, F =ᵐ[mΩ] (fun x => M.m (h.J φ x) * h.G i μ x) ∧
      ‖F‖ ≤ m₁ * ‖h.G i μ‖ := fun i =>
    sta_bdd _ (hm.comp_aestronglyMeasurable aφ) (Eventually.of_forall fun x => by
      rw [abs_of_nonneg (hm₀.le.trans (hmn _).1)]; exact (hmn _).2.1)
  choose N hN hNn using b1
  obtain ⟨Q, hQ, hQn⟩ := sta_lin (f := fun x => M.Γφ (h.J φ x) (h.J μ x) (h.J σ x))
    (h.J h.one) (h.J φ) (h.J σ) (h.J μ) h.one_J
    ((hΛ.comp_aestronglyMeasurable (aφ.prodMk aσ)).sub
      ((hΘ.comp_aestronglyMeasurable (aφ.prodMk aσ)).mul aμ)) (R := R₀) (fun x => by
      obtain ⟨-, g1, -, g2, -⟩ := hgr (h.J φ x) (h.J σ x)
      unfold Model.Γφ
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_right g1 (abs_nonneg (h.J μ x))
      linarith) hR₀.le
  obtain ⟨l, hl, hln⟩ := sta_fun h (fun i => P i - N i) Q
  refine ⟨l, fun ζ => (hl ζ).trans (integral_congr_ae ?_), hln.trans ?_⟩
  · filter_upwards [hP 0, hP 1, hN 0, hN 1, hQ, Lp.coeFn_sub (P 0) (N 0),
      Lp.coeFn_sub (P 1) (N 1)] with x h1 h2 h3 h4 h5 h6 h7
    simp only [h6, h7, Pi.sub_apply, h1, h2, h3, h4, h5, Fin.sum_univ_two]
    ring
  · have e0 := norm_sub_le (P 0) (N 0)
    have e1 := norm_sub_le (P 1) (N 1)
    have e2 : ∀ i, ‖N i‖ ≤ m₁ * Y := fun i =>
      (hNn i).trans (by gcongr; exact (sta_G_le h μ i).trans hμ)
    have e3 : ‖Q‖ ≤ R₀ * (‖h.J h.one‖ + A + A + 1) * Y := by
      refine hQn.trans ?_
      have f1 : ‖h.J φ‖ ≤ A * Y := ((sob_J_le h φ).trans hφ).trans (le_mul_of_one_le_right hA hY)
      have f2 : ‖h.J σ‖ ≤ A * Y := hσ.trans (le_mul_of_one_le_right hA hY)
      have f3 : ‖h.J μ‖ ≤ Y := (sob_J_le h μ).trans hμ
      have f4 : ‖h.J h.one‖ ≤ ‖h.J h.one‖ * Y := le_mul_of_one_le_right (norm_nonneg _) hY
      rw [mul_assoc]
      gcongr
      linarith
    linarith [e2 0, e2 1]

private theorem sta_lsig (h : H1 Ω V) (M : Model 2) {χ₁ L : ℝ} (hc : CoefficientAssumptions M χ₁)
    (hL : 0 ≤ L) {A : ℝ} (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ b : ℝ) (φ μ σ : V)
      (v P : Fin 2 → L2 Ω) (β : E 2 → ℝ) (Y : ℝ), 0 < χ → χ ≤ χ₁ → 0 < b → b ≤ L → 1 ≤ Y →
      ‖φ‖ ≤ A → ‖h.J σ‖ ≤ A → ‖μ‖ ≤ Y → ‖σ‖ ≤ Y → MemLp β 2 (surfaceMeasure Ω) →
      √(∫ x, β x ^ 2 ∂(surfaceMeasure Ω)) ≤ Y →
      (∀ i, P i =ᵐ[mΩ] fun x => h.J σ x * v i x) →
      ∃ l : V →L[ℝ] ℝ, (∀ ζ, l ζ = Fsig h M χ b φ μ σ v β ζ) ∧
        ‖l‖ ≤ C * Y + (‖P 0‖ + ‖P 1‖) := by
  obtain ⟨-, -, hD, hχ₁, -, hn, ⟨m₀, m₁, n₀, n₁, -, -, hn₀, hn₁, hmn⟩, -, -, hΛ, hΘ, -, -,
    R₀, R₁, R₂, hR₀, -, -, hgr, -, -, -⟩ := hc
  refine ⟨2 * (n₁ * (M.D + χ₁ * A)) + R₀ * (‖h.J h.one‖ + A + A + 1) +
    ‖h.Tr‖ * (L * (1 + ‖h.Tr‖)), by positivity,
    fun χ b φ μ σ v P β Y hχ hχ1 hb hbL hY hφ hσ hμ hσY hβ hβY hP => ?_⟩
  have aφ := Lp.aestronglyMeasurable (h.J φ)
  have aσ := Lp.aestronglyMeasurable (h.J σ)
  have aμ := Lp.aestronglyMeasurable (h.J μ)
  have b1 : ∀ i, ∃ F : L2 Ω, F =ᵐ[mΩ]
      (fun x => M.n (h.J φ x) * (M.D • h.G i σ - χ • h.G i φ : L2 Ω) x) ∧
      ‖F‖ ≤ n₁ * ‖(M.D • h.G i σ - χ • h.G i φ : L2 Ω)‖ := fun i =>
    sta_bdd _ (hn.comp_aestronglyMeasurable aφ) (Eventually.of_forall fun x => by
      rw [abs_of_nonneg (hn₀.le.trans (hmn _).2.2.1)]; exact (hmn _).2.2.2)
  choose N hN hNn using b1
  have b2 : ∀ i, (M.D • h.G i σ - χ • h.G i φ : L2 Ω) =ᵐ[mΩ]
      fun x => M.D * h.G i σ x - χ * h.G i φ x := fun i => by
    filter_upwards [Lp.coeFn_sub (M.D • h.G i σ) (χ • h.G i φ), Lp.coeFn_smul M.D (h.G i σ),
      Lp.coeFn_smul χ (h.G i φ)] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    rfl
  obtain ⟨Q, hQ, hQn⟩ := sta_lin (f := fun x => M.S (h.J φ x) (h.J μ x) (h.J σ x))
    (h.J h.one) (h.J φ) (h.J σ) (h.J μ) h.one_J
    ((hΛ.comp_aestronglyMeasurable (aφ.prodMk aσ)).sub
      ((hΘ.comp_aestronglyMeasurable (aφ.prodMk aσ)).mul aμ)) (R := R₀) (fun x => by
      obtain ⟨-, -, g1, -, g2⟩ := hgr (h.J φ x) (h.J σ x)
      unfold Model.S
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_right g1 (abs_nonneg (h.J μ x))
      linarith) hR₀.le
  obtain ⟨l, hl, hln⟩ := sta_fun h (fun i => P i - N i) (-Q)
  obtain ⟨B, hB, hBn⟩ := sta_mk hβ (B := Y) (by linarith) (by
    have h0 : 0 ≤ ∫ x, β x ^ 2 ∂(surfaceMeasure Ω) := integral_nonneg fun x => sq_nonneg _
    rw [← Real.sq_sqrt h0]
    gcongr)
  obtain ⟨l', hl', hln'⟩ := sta_clm h.Tr (b • (B - h.Tr σ))
  have hbd := hln' ‖h.Tr‖ (norm_nonneg _) (fun ζ => h.Tr.le_opNorm ζ)
  refine ⟨l + l', fun ζ => ?_, ?_⟩
  · change l ζ + l' ζ = _
    unfold Fsig
    congr 1
    · refine (hl ζ).trans (integral_congr_ae ?_)
      filter_upwards [hP 0, hP 1, hN 0, hN 1, hQ, Lp.coeFn_sub (P 0) (N 0),
        Lp.coeFn_sub (P 1) (N 1), Lp.coeFn_neg Q, b2 0, b2 1] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h0
      simp only [h6, h7, h8, Pi.sub_apply, Pi.neg_apply, h1, h2, h3, h4, h5, h9, h0,
        Fin.sum_univ_two]
      ring
    · rw [hl' ζ, enl_pair]
      refine integral_congr_ae ?_
      filter_upwards [hB, Lp.coeFn_smul b (B - h.Tr σ), Lp.coeFn_sub B (h.Tr σ)] with x h1 h2 h3
      rw [h2, Pi.smul_apply, h3, Pi.sub_apply, h1, smul_eq_mul]
  · have e0 := norm_sub_le (P 0) (N 0)
    have e1 := norm_sub_le (P 1) (N 1)
    have e2 : ∀ i, ‖N i‖ ≤ n₁ * (M.D + χ₁ * A) * Y := fun i => by
      refine (hNn i).trans ?_
      rw [mul_assoc]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hD,
        abs_of_pos hχ, add_mul]
      have f1 : ‖h.G i σ‖ ≤ Y := (sta_G_le h σ i).trans hσY
      have f2 : ‖h.G i φ‖ ≤ A * Y :=
        ((sta_G_le h φ i).trans hφ).trans (le_mul_of_one_le_right hA hY)
      rw [mul_assoc χ₁]
      gcongr
    have e3 : ‖Q‖ ≤ R₀ * (‖h.J h.one‖ + A + A + 1) * Y := by
      refine hQn.trans ?_
      have f1 : ‖h.J φ‖ ≤ A * Y := ((sob_J_le h φ).trans hφ).trans (le_mul_of_one_le_right hA hY)
      have f2 : ‖h.J σ‖ ≤ A * Y := hσ.trans (le_mul_of_one_le_right hA hY)
      have f3 : ‖h.J μ‖ ≤ Y := (sob_J_le h μ).trans hμ
      have f4 : ‖h.J h.one‖ ≤ ‖h.J h.one‖ * Y := le_mul_of_one_le_right (norm_nonneg _) hY
      rw [mul_assoc]
      gcongr
      linarith
    have e4 : ‖l'‖ ≤ ‖h.Tr‖ * (L * (1 + ‖h.Tr‖)) * Y := by
      refine hbd.trans ?_
      rw [mul_assoc]
      gcongr
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, mul_assoc]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      have f1 : ‖h.Tr σ‖ ≤ ‖h.Tr‖ * Y := (h.Tr.le_opNorm σ).trans (by gcongr)
      linarith
    have e5 := norm_add_le l l'
    rw [norm_neg] at hln
    linarith [e2 0, e2 1]

end

section

open scoped ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable [CompleteSpace V]

local notation "mΩ" => volume.restrict Ω

omit [CompleteSpace V] in
private theorem sta_vel (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ w : V) (t Y ε : ℝ), 1 ≤ Y → 0 < ε → 0 ≤ t → ‖h.J σ‖ ≤ A → ‖σ‖ ≤ Y →
      t * ‖h.J w‖ ≤ Y → t * ‖w‖ ≤ B * Y ^ (3 / 2 + ε) →
      ∃ F : L2 Ω, F =ᵐ[mΩ] (fun x => h.J σ x * h.J w x) ∧
        t * ‖F‖ ≤ C * Y ^ (7 / 4 + ε) := by
  obtain ⟨C, hC, h1⟩ := sta_ladyE hΩ h
  refine ⟨√(C * (A * B)), Real.sqrt_nonneg _, fun σ w t Y ε hY hε ht hσ hσY hw hw' => ?_⟩
  have hY0 : 0 < Y := by linarith
  obtain ⟨F, hF, hFn⟩ := h1 σ w
  refine ⟨F, hF, abs_le_of_sq_le_sq' ?_ (by positivity) |>.2⟩
  have e1 : (√(C * (A * B)) * Y ^ (7 / 4 + ε)) ^ 2 =
      C * (A * B) * Y ^ (7 / 2 + 2 * ε) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    congr 2; push_cast; ring
  have e2 : C * (A * Y * (Y * (B * Y ^ (3 / 2 + ε)))) = C * (A * B) * Y ^ (7 / 2 + ε) := by
    rw [show (7 / 2 + ε : ℝ) = 1 + (1 + (3 / 2 + ε)) by ring, Real.rpow_add hY0 1,
      Real.rpow_add hY0 1, Real.rpow_one]
    ring
  calc (t * ‖F‖) ^ 2 = t ^ 2 * ‖F‖ ^ 2 := by ring
    _ ≤ t ^ 2 * (C * (‖h.J σ‖ * ‖σ‖ * (‖h.J w‖ * ‖w‖))) := by gcongr
    _ = C * (‖h.J σ‖ * ‖σ‖ * ((t * ‖h.J w‖) * (t * ‖w‖))) := by ring
    _ ≤ C * (A * Y * (Y * (B * Y ^ (3 / 2 + ε)))) := by gcongr
    _ = C * (A * B) * Y ^ (7 / 2 + ε) := e2
    _ ≤ C * (A * B) * Y ^ (7 / 2 + 2 * ε) := by
        gcongr
        linarith
    _ = _ := e1.symm

private theorem sta_src {K L : ℝ} (hK : 0 < K) (hL : 0 ≤ L) {γ : E 2 → ℝ}
    (hγ : MemLp γ 2 mΩ) (h : (∀ x, γ x = 0) ∨ 1 / K ≤ L) :
    ∃ F : L2 Ω, F =ᵐ[mΩ] (fun x => 1 / K * γ x) ∧
      ‖F‖ ≤ L * √(∫ x in Ω, γ x ^ 2) := by
  have h0 : 0 ≤ ∫ x in Ω, γ x ^ 2 := integral_nonneg fun x => sq_nonneg _
  refine sta_mk (hγ.const_mul (1 / K)) (by positivity) ?_
  have e : ∀ x, (1 / K * γ x) ^ 2 = (1 / K) ^ 2 * γ x ^ 2 := fun x => by ring
  simp only [e]
  rw [integral_const_mul, mul_pow, Real.sq_sqrt h0]
  rcases h with h | h
  · simp [h]
  · gcongr

set_option maxHeartbeats 1600000 in
-- the proof combines many constants
private theorem static_bounds (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (M : Model 2) (χ₁ L C₀ : ℝ)
    (hc : CoefficientAssumptions M χ₁) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K χ b, Par M χ₁ L K χ b →
      ∀ (γ β : E 2 → ℝ) (φ μ σ p : V) (v : Fin 2 → L2 Ω),
        MemLp γ 2 (volume.restrict Ω) → (∫ x in Ω, γ x = 0) → ((∀ x, γ x = 0) ∨ 1 / K ≤ L) →
        MemLp β 2 (surfaceMeasure Ω) → ‖φ‖ ^ 2 ≤ C₀ → ‖h.J σ‖ ^ 2 ≤ C₀ →
        (∀ ζ, ⟪h.J μ, h.J ζ⟫ = Fmu h M χ φ σ ζ) → Darcy h K χ γ φ μ σ p v →
        ∀ Y : ℝ, Y = 1 + ‖μ‖ + ‖σ‖ + √(∫ x in Ω, γ x ^ 2) + √(1 / K) * ∑ i, ‖v i‖ +
          √(∫ x, β x ^ 2 ∂(surfaceMeasure Ω)) →
        ∃ (gφ : Fin 2 → V) (kφ : Fin 2 → Fin 2 → V) (gp vV : Fin 2 → V)
          (lφ lσ cφ cσ : V →L[ℝ] ℝ),
          Reg2 h φ gφ ∧ (∀ i, Reg2 h (gφ i) (kφ i)) ∧ Reg2 h p gp ∧ (∀ i, h.J (vV i) = v i) ∧
          (∀ i, ‖gφ i‖ ≤ C * Y) ∧ (∀ i j, ‖kφ i j‖ ≤ C * Y) ∧
          ‖p‖ ≤ C * Y ^ (1 + ε) ∧ (∀ i, ‖gp i‖ ≤ C * Y ^ (3 / 2 + ε)) ∧
          (∀ i, √(1 / K) * ‖vV i‖ ≤ C * Y ^ (3 / 2 + ε)) ∧
          (∀ ζ, lφ ζ = Fphi h M φ μ σ v ζ) ∧ ‖lφ‖ ≤ C * Y ^ (1 + ε) ∧
          (∀ ζ, lσ ζ = Fsig h M χ b φ μ σ v β ζ) ∧ ‖lσ‖ ≤ C * Y ^ (7 / 4 + ε) ∧
          (∀ ζ, cφ ζ = ∫ x in Ω, h.J φ x * ∑ i, v i x * h.G i ζ x) ∧
          √(1 / K) * ‖cφ‖ ≤ C * Y ^ (1 + ε) ∧
          (∀ ζ, cσ ζ = ∫ x in Ω, h.J σ x * ∑ i, v i x * h.G i ζ x) ∧
          √(1 / K) * ‖cσ‖ ≤ C * Y ^ (7 / 4 + ε) := by
  obtain ⟨CB, hCB, h1⟩ := sta_phiB hΩ h M χ₁ C₀ hc
  have hχ₁ : 0 < χ₁ := hc.2.2.2.1
  set L' := |L| with hL'
  have hL0 : 0 ≤ L' := abs_nonneg _
  have hLL : L ≤ L' := le_abs_self _
  set A := 1 + χ₁ + √C₀ + CB with hA
  have hR0 : 0 ≤ √C₀ := Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := by positivity
  have hAR : √C₀ ≤ A := by linarith
  have hAB : CB ≤ A := by linarith
  obtain ⟨CF, hCF, h2⟩ := sta_force hΩ h hε hε1 hA0
  obtain ⟨CP, hCP, h3⟩ := sta_press hΩ h
  obtain ⟨CS, hCS, h4⟩ := sta_supE hΩ h hε hε1 hA0
  obtain ⟨C1, hC1, h5⟩ := sta_lphi h M hc hA0
  obtain ⟨C2, hC2, h6⟩ := sta_lsig h M hc hL0 hA0
  set Kp := CP * (L' + 2 * CF) with hKp
  set Kg := CP * (L' + CF + Kp) with hKg
  set Kv := √L' * (Kg + CF) with hKv
  have hKp0 : 0 ≤ Kp := by positivity
  have hKg0 : 0 ≤ Kg := by positivity
  have hKv0 : 0 ≤ Kv := by positivity
  obtain ⟨CV, hCV, h7⟩ := sta_vel hΩ h hA0 hKv0
  set C := CB + Kp + Kg + Kv + (C1 + √L' * CS) + (C2 + √L' * (2 * CV)) + CS + 2 * CV with hC
  have n1 : 0 ≤ √L' * CS := by positivity
  have n2 : 0 ≤ √L' * (2 * CV) := by positivity
  refine ⟨C, by positivity, fun K χ b hP' γ β φ μ σ p v hγ hγ0 hγK hβ hφ hσ heq hD Y hY => ?_⟩
  obtain ⟨hD1, hD2, hD3, hD4⟩ := hD
  have hK := hP'.K_pos
  have hχ := hP'.χ_pos
  have hχ1 := hP'.χ_le
  set t := √(1 / K) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have g0 := Real.sqrt_nonneg (∫ x in Ω, γ x ^ 2)
  have g1 := Real.sqrt_nonneg (∫ x, β x ^ 2 ∂(surfaceMeasure Ω))
  have g2 : 0 ≤ t * ∑ i, ‖v i‖ := by positivity
  have hY1 : 1 ≤ Y := by linarith [norm_nonneg μ, norm_nonneg σ]
  have hμY : ‖μ‖ ≤ Y := by linarith [norm_nonneg μ, norm_nonneg σ]
  have hσY : ‖σ‖ ≤ Y := by linarith [norm_nonneg μ, norm_nonneg σ]
  have hγY : √(∫ x in Ω, γ x ^ 2) ≤ Y := by linarith [norm_nonneg μ, norm_nonneg σ]
  have hβY : √(∫ x, β x ^ 2 ∂(surfaceMeasure Ω)) ≤ Y := by
    linarith [norm_nonneg μ, norm_nonneg σ]
  have hvY : t * (‖v 0‖ + ‖v 1‖) ≤ Y := by
    rw [Fin.sum_univ_two] at hY g2
    linarith [norm_nonneg μ, norm_nonneg σ]
  have hY0 : 0 < Y := by linarith
  have hφR : ‖φ‖ ≤ √C₀ := Real.le_sqrt_of_sq_le hφ
  have hσR : ‖h.J σ‖ ≤ √C₀ := Real.le_sqrt_of_sq_le hσ
  have p1 : Y ≤ Y ^ (1 + ε) := by
    nth_rewrite 1 [← Real.rpow_one Y]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have p2 : Y ^ (1 + ε) ≤ Y ^ (3 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have p3 : Y ≤ Y ^ (7 / 4 + ε) := by
    nth_rewrite 1 [← Real.rpow_one Y]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have p4 : Y ^ (1 / 2 : ℝ) ≤ Y := by
    nth_rewrite 2 [← Real.rpow_one Y]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hq0 : 0 ≤ Y ^ (1 / 2 : ℝ) := by positivity
  have hq1 : 0 ≤ Y ^ (1 + ε) := by positivity
  have hq2 : 0 ≤ Y ^ (3 / 2 + ε) := by positivity
  have hq3 : 0 ≤ Y ^ (7 / 4 + ε) := by positivity
  -- the order parameter
  obtain ⟨g, k, f, hg, hk, hf, hgn, hkn, hfn, hJf⟩ :=
    h1 χ hχ hχ1 φ μ σ hφ hσ heq Y hY1 hμY hσY
  -- the force
  set q : V := μ + χ • σ with hq
  have hqY : ‖q‖ ≤ A * Y := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hχ]
    have e1 : χ * ‖σ‖ ≤ χ₁ * Y := by gcongr
    have e2 : 0 ≤ (√C₀ + CB) * Y := by positivity
    have e3 : A * Y = Y + χ₁ * Y + (√C₀ + CB) * Y := by rw [hA]; ring
    linarith
  have hqJ : h.J q =ᵐ[mΩ] fun x => h.J μ x + χ * h.J σ x := by
    rw [hq, map_add, map_smul]
    filter_upwards [Lp.coeFn_add (h.J μ) (χ • h.J σ), Lp.coeFn_smul χ (h.J σ)] with x e1 e2
    rw [e1, Pi.add_apply, e2]
    rfl
  obtain ⟨Φ, R, hΦ, hΦR, hΦ1, hΦ2, hRn⟩ := h2 q φ f g k Y hY1 hg hk hf hqY (hφR.trans hAR)
    (fun i => (hgn i).trans (by gcongr)) (fun i j => (hkn i j).trans (by gcongr))
    (hfn.trans (by gcongr)) (hJf.trans (by gcongr))
  -- the pressure
  obtain ⟨γ', hγ', hγn⟩ := sta_src (Ω := Ω) hK hL0 hγ (hγK.imp_right fun e => e.trans hLL)
  have hγL : ‖γ'‖ ≤ L' * Y := hγn.trans (by gcongr)
  have hpw : ∀ ζ, ∑ i, ⟪h.G i p, h.G i ζ⟫ = ⟪γ', h.J ζ⟫ + ∑ i, ⟪h.J (Φ i), h.G i ζ⟫ := by
    intro ζ
    rw [hD3 ζ, Fin.sum_univ_two, add_comm, ← sta_comb3]
    refine integral_congr_ae ?_
    filter_upwards [hγ', hΦ 0, hΦ 1, hqJ] with x e1 e2 e3 e4
    rw [e1, e2, e3, e4, Fin.sum_univ_two]
    ring
  obtain ⟨hpn, gp, hgp, hgpn⟩ := h3 p γ' R (fun i => h.J (Φ i)) hD2 hpw hΦR
  have hpY : ‖p‖ ≤ Kp * Y ^ (1 + ε) := by
    calc ‖p‖ ≤ CP * (L' * Y ^ (1 + ε) + (CF * Y ^ (1 + ε) + CF * Y ^ (1 + ε))) :=
          hpn.trans (by
            gcongr
            · exact hγL.trans (by gcongr)
            · exact hΦ1 0
            · exact hΦ1 1)
      _ = _ := by rw [hKp]; ring
  have hgpY : ∀ i, ‖gp i‖ ≤ Kg * Y ^ (3 / 2 + ε) := fun i => by
    calc ‖gp i‖ ≤ CP * (L' * Y ^ (3 / 2 + ε) + CF * Y ^ (3 / 2 + ε) + Kp * Y ^ (3 / 2 + ε)) :=
          (hgpn i).trans (by
            gcongr
            · exact hγL.trans (by gcongr; exact p1.trans p2)
            · exact hpY.trans (by gcongr))
      _ = _ := by rw [hKg]; ring
  -- the velocity
  have hKt : t * K = √K := by
    rw [ht, one_div, Real.sqrt_inv]
    have := Real.sqrt_pos.2 hK
    field_simp
    exact (Real.sq_sqrt hK.le).symm
  have hKL : √K ≤ √L' := Real.sqrt_le_sqrt (hP'.K_le.trans hLL)
  have hx : ∀ x : ℝ, 0 ≤ x → x ≤ √L' * (t * x) := fun x hx => by
    have e1 : √K * t = 1 := by
      rw [ht, ← Real.sqrt_mul hK.le, mul_one_div_cancel hK.ne', Real.sqrt_one]
    calc x = √K * t * x := by rw [e1, one_mul]
      _ = √K * (t * x) := by ring
      _ ≤ _ := by gcongr
  set w : Fin 2 → V := fun i => -(K • (gp i - Φ i)) with hw
  have hwJ : ∀ i, h.J (w i) = v i := fun i => by
    refine Lp.ext ?_
    have e0 : h.J (w i) = -(K • (h.G i p - h.J (Φ i))) := by
      rw [hw, map_neg, map_smul, map_sub, hgp i]
    rw [e0]
    filter_upwards [hD4 i, hΦ i, hqJ, Lp.coeFn_neg (K • (h.G i p - h.J (Φ i))),
      Lp.coeFn_smul K (h.G i p - h.J (Φ i)), Lp.coeFn_sub (h.G i p) (h.J (Φ i))]
      with x e1 e2 e3 e4 e5 e6
    rw [e1, e4, Pi.neg_apply, e5, Pi.smul_apply, e6, Pi.sub_apply, e2, e3, smul_eq_mul]
  have hwY : ∀ i, t * ‖w i‖ ≤ Kv * Y ^ (3 / 2 + ε) := fun i => by
    have e1 : ‖w i‖ = K * ‖gp i - Φ i‖ := by
      rw [hw, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hK]
    have e2 : ‖gp i - Φ i‖ ≤ (Kg + CF) * Y ^ (3 / 2 + ε) := by
      refine (norm_sub_le _ _).trans ?_
      have := hgpY i
      have := hΦ2 i
      linarith
    calc t * ‖w i‖ = √K * ‖gp i - Φ i‖ := by rw [e1, ← mul_assoc, hKt]
      _ ≤ √L' * ((Kg + CF) * Y ^ (3 / 2 + ε)) := by gcongr
      _ = _ := by rw [hKv]; ring
  -- the convective terms
  have hsup : ∀ᵐ x ∂mΩ, |h.J φ x| ≤ CS * Y ^ ε :=
    h4 φ g Y 0 (1 / 2) ε hY1 hg (by rw [Real.rpow_zero, mul_one]; exact hφR.trans hAR)
      (fun i => (hgn i).trans (by gcongr)) (by norm_num) (by linarith)
  have hP1 := fun i => sta_bdd (v i) (Lp.aestronglyMeasurable (h.J φ)) hsup
  choose P hP hPn using hP1
  have hPt : t * (‖P 0‖ + ‖P 1‖) ≤ CS * Y ^ (1 + ε) := by
    calc t * (‖P 0‖ + ‖P 1‖) ≤ t * (CS * Y ^ ε * ‖v 0‖ + CS * Y ^ ε * ‖v 1‖) := by
          gcongr
          · exact hPn 0
          · exact hPn 1
      _ = CS * Y ^ ε * (t * (‖v 0‖ + ‖v 1‖)) := by ring
      _ ≤ CS * Y ^ ε * Y := by gcongr
      _ = _ := by rw [Real.rpow_add hY0 1, Real.rpow_one]; ring
  have hQ1 := fun i => h7 σ (w i) t Y ε hY1 hε ht0 (hσR.trans hAR) hσY (by
    rw [hwJ i]
    refine le_trans ?_ hvY
    gcongr
    fin_cases i
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)) (hwY i)
  choose Q hQ hQn using hQ1
  have hQ' : ∀ i, Q i =ᵐ[mΩ] fun x => h.J σ x * v i x := fun i => by
    have := hQ i
    rwa [hwJ i] at this
  have hQt : t * (‖Q 0‖ + ‖Q 1‖) ≤ 2 * CV * Y ^ (7 / 4 + ε) := by
    linarith [hQn 0, hQn 1]
  obtain ⟨cφ, hcφ, hcφn⟩ := sta_fun h P 0
  obtain ⟨cσ, hcσ, hcσn⟩ := sta_fun h Q 0
  rw [norm_zero, add_zero] at hcφn hcσn
  have hz : ((0 : L2 Ω) : E 2 → ℝ) =ᵐ[mΩ] 0 := Lp.coeFn_zero _ _ _
  obtain ⟨lφ, hlφ, hlφn⟩ := h5 φ μ σ v P Y hY1 (hφR.trans hAR) (hσR.trans hAR) hμY hP
  obtain ⟨lσ, hlσ, hlσn⟩ := h6 χ b φ μ σ v Q β Y hχ hχ1 hP'.b_pos (hP'.b_le.trans hLL) hY1
    (hφR.trans hAR) (hσR.trans hAR) hμY hσY hβ hβY hQ'
  refine ⟨g, k, gp, w, lφ, lσ, cφ, cσ, hg, hk, hgp, hwJ, fun i => ?_, fun i j => ?_, ?_,
    fun i => ?_, fun i => ?_, hlφ, ?_, hlσ, ?_, fun ζ => ?_, ?_, fun ζ => ?_, ?_⟩
  · calc ‖g i‖ ≤ CB * Y := (hgn i).trans (by gcongr)
      _ ≤ C * Y := by gcongr; linarith
  · exact (hkn i j).trans (by gcongr; linarith)
  · exact hpY.trans (by gcongr; linarith)
  · exact (hgpY i).trans (by gcongr; linarith)
  · exact (hwY i).trans (by gcongr; linarith)
  · have e1 := hx (‖P 0‖ + ‖P 1‖) (by positivity)
    have e2 : √L' * (t * (‖P 0‖ + ‖P 1‖)) ≤ √L' * (CS * Y ^ (1 + ε)) := by gcongr
    have e3 : C1 * Y ≤ C1 * Y ^ (1 + ε) := by gcongr
    calc ‖lφ‖ ≤ (C1 + √L' * CS) * Y ^ (1 + ε) := by linarith
      _ ≤ _ := by gcongr; linarith
  · have e1 := hx (‖Q 0‖ + ‖Q 1‖) (by positivity)
    have e2 : √L' * (t * (‖Q 0‖ + ‖Q 1‖)) ≤ √L' * (2 * CV * Y ^ (7 / 4 + ε)) := by gcongr
    have e3 : C2 * Y ≤ C2 * Y ^ (7 / 4 + ε) := by gcongr
    calc ‖lσ‖ ≤ (C2 + √L' * (2 * CV)) * Y ^ (7 / 4 + ε) := by linarith
      _ ≤ _ := by gcongr; linarith
  · refine (hcφ ζ).trans (integral_congr_ae ?_)
    filter_upwards [hP 0, hP 1, hz] with x e1 e2 e3
    rw [e1, e2, e3, Fin.sum_univ_two, Pi.zero_apply]
    ring
  · calc t * ‖cφ‖ ≤ t * (‖P 0‖ + ‖P 1‖) := by gcongr
      _ ≤ CS * Y ^ (1 + ε) := hPt
      _ ≤ _ := by gcongr; linarith
  · refine (hcσ ζ).trans (integral_congr_ae ?_)
    filter_upwards [hQ' 0, hQ' 1, hz] with x e1 e2 e3
    rw [e1, e2, e3, Fin.sum_univ_two, Pi.zero_apply]
    ring
  · calc t * ‖cσ‖ ≤ t * (‖Q 0‖ + ‖Q 1‖) := by gcongr
      _ ≤ 2 * CV * Y ^ (7 / 4 + ε) := hQt
      _ ≤ _ := by gcongr; linarith

end

/-! ### Regular weak solutions -/

section

private theorem pkg_time {Y : ℝ → ℝ} {T : ℝ} (hY : AEStronglyMeasurable Y (tm T))
    (hY1 : ∀ t, 1 ≤ Y t)
    {B : ℝ≥0∞} (hB : eLpNorm Y 2 (tm T) ≤ B) {s e D : ℝ} (hs : 0 < s) (he : e * s ≤ 2)
    (hD : 0 ≤ D) {A : ℝ → ℝ≥0∞} (hAm : AEStronglyMeasurable A (tm T))
    (hA : ∀ᵐ t ∂(tm T), A t ≤ ENNReal.ofReal (D * Y t ^ e)) :
    eLpNorm A (ENNReal.ofReal s) (tm T) ≤ ENNReal.ofReal D * B ^ (2 / s) := by
  have hq : 0 < 2 / s := by positivity
  have h1 : eLpNorm A (ENNReal.ofReal s) (tm T) ≤
      ENNReal.ofReal D * eLpNorm (fun t => ‖Y t‖ ^ (2 / s)) (ENNReal.ofReal s) (tm T) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hAm ?_
    filter_upwards [hA] with t ht
    have hY0 : 0 ≤ Y t := zero_le_one.trans (hY1 t)
    have h2 : Y t ^ e ≤ Y t ^ (2 / s) :=
      Real.rpow_le_rpow_of_exponent_le (hY1 t) ((le_div_iff₀ hs).2 he)
    calc ‖A t‖ₑ = A t := by simp
      _ ≤ ENNReal.ofReal (D * Y t ^ e) := ht
      _ ≤ ENNReal.ofReal (D * Y t ^ (2 / s)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 hD)
      _ = _ := by
        rw [ENNReal.ofReal_mul hD, Real.norm_of_nonneg hY0,
          Real.eNorm_of_nonneg (by positivity)]
  refine h1.trans ?_
  rw [eLpNorm_norm_rpow Y hY hq, ← ENNReal.ofReal_mul hs.le, mul_div_cancel₀ _ hs.ne',
    ENNReal.ofReal_ofNat]
  gcongr

private theorem pkg_top {T D : ℝ} {A : ℝ → ℝ≥0∞} (hAm : AEStronglyMeasurable A (tm T))
    (hA : ∀ᵐ t ∂(tm T), A t ≤ ENNReal.ofReal D) : eLpNorm A ⊤ (tm T) ≤ ENNReal.ofReal D := by
  rw [eLpNorm_exponent_top hAm]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hA] with t ht
  simpa using ht

private theorem pkg_sep (h : H1 Ω V) (G : Eig h.J) : TopologicalSpace.SeparableSpace V := by
  have := G.countable
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have h1 : (Submodule.span ℝ (range G.f)).topologicalClosure = ⊤ := G.f.dense_span
  have h2 : closure (Submodule.span ℝ (range G.f) : Set V) = univ := by
    rw [← Submodule.topologicalClosure_coe, h1]; rfl
  rw [← h2]
  exact ((countable_range G.f).isSeparable.span (R := ℝ)).closure

private theorem pkg_span (h : H1 Ω V) (G : Eig h.J) :
    Dense (Submodule.span ℝ (range G.w) : Set V) := by
  have h1 : (Submodule.span ℝ (range G.f)).topologicalClosure = ⊤ := G.f.dense_span
  have h2 : (Submodule.span ℝ (range G.f) : Set V) ⊆ Submodule.span ℝ (range G.w) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [G.f_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h3 : Dense (Submodule.span ℝ (range G.f) : Set V) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, h1]; rfl
  exact h3.mono h2

private theorem pkg_meas (h : H1 Ω V) (G : Eig h.J) {T : ℝ} {l : ℝ → V →L[ℝ] ℝ}
    (hl : ∀ i, AEStronglyMeasurable (fun t => l t (G.w i)) (tm T)) (z : V) :
    AEStronglyMeasurable (fun t => l t z) (tm T) := by
  have h1 : ∀ z ∈ Submodule.span ℝ (range G.w),
      AEStronglyMeasurable (fun t => l t z) (tm T) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hl i
    | zero => simpa using aestronglyMeasurable_const
    | add x y _ _ hx hy =>
      simp only [map_add]
      exact hx.add hy
    | smul c x _ hx => simpa using hx.const_mul c
  obtain ⟨x, hx, hxz⟩ := mem_closure_iff_seq_limit.1 (pkg_span h G z)
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => h1 _ (hx n))
    (ae_of_all _ fun t => ((l t).continuous.tendsto z).comp hxz)

private theorem pkg_ext (h : H1 Ω V) (G : Eig h.J) {T : ℝ} {l : ℝ → V →L[ℝ] ℝ}
    (hl : ∀ i, AEStronglyMeasurable (fun t => l t (G.w i)) (tm T)) {N : ℝ → ℝ}
    (hN : Integrable N (tm T)) (hlN : ∀ᵐ t ∂(tm T), ‖l t‖ ≤ N t)
    {a : ℝ → L2 Ω} (ha : Integrable a (tm T)) (u₀ : L2 Ω) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (he : ∀ i, -(∫ t in Ioo 0 T, deriv θ t * ⟪a t, h.J (G.w i)⟫) - θ 0 * ⟪u₀, h.J (G.w i)⟫ =
      ∫ t in Ioo 0 T, θ t * l t (G.w i)) (z : V) :
    -(∫ t in Ioo 0 T, deriv θ t * ⟪a t, h.J z⟫) - θ 0 * ⟪u₀, h.J z⟫ =
      ∫ t in Ioo 0 T, θ t * l t z := by
  have hc : Continuous θ := hθ.continuous
  have hc' : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hθc
  obtain ⟨M', hM'⟩ := hc'.bounded_above_of_compact_support hθc.deriv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hb : ∀ z, ∀ᵐ t ∂(tm T), ‖θ t * l t z‖ ≤ M * (N t * ‖z‖) := by
    intro z
    filter_upwards [hlN] with t ht
    rw [norm_mul]
    exact mul_le_mul (hM t) (((l t).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _) hM0
  have hi : ∀ z, Integrable (fun t => θ t * l t z) (tm T) := fun z =>
    Integrable.mono' ((hN.mul_const ‖z‖).const_mul M)
      (hc.aestronglyMeasurable.mul (pkg_meas h G hl z)) (hb z)
  let R : V →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun z => ∫ t in Ioo 0 T, θ t * l t z
      map_add' := fun x y => by
        rw [← integral_add (hi x) (hi y)]
        exact integral_congr_ae (ae_of_all _ fun t => by simp [mul_add])
      map_smul' := fun c x => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun t => by simp [mul_left_comm]) }
    (M * ∫ t in Ioo 0 T, N t) (fun z => by
      refine (norm_integral_le_of_norm_le ((hN.mul_const ‖z‖).const_mul M) (hb z)).trans_eq ?_
      rw [integral_const_mul, integral_mul_const, mul_assoc])
  have hai : Integrable (fun t => deriv θ t • a t) (tm T) :=
    ha.bdd_smul M' hc'.aestronglyMeasurable (ae_of_all _ hM')
  let S : V →L[ℝ] ℝ := -((innerSL ℝ (∫ t in Ioo 0 T, deriv θ t • a t)).comp h.J) -
    θ 0 • (innerSL ℝ u₀).comp h.J
  have hS : ∀ z, S z = -(∫ t in Ioo 0 T, deriv θ t * ⟪a t, h.J z⟫) - θ 0 * ⟪u₀, h.J z⟫ := by
    intro z
    have : ⟪∫ t in Ioo 0 T, deriv θ t • a t, h.J z⟫ =
        ∫ t in Ioo 0 T, deriv θ t * ⟪a t, h.J z⟫ := by
      rw [real_inner_comm, ← integral_inner hai]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      change ⟪h.J z, deriv θ t • a t⟫ = deriv θ t * ⟪a t, h.J z⟫
      rw [real_inner_smul_right, real_inner_comm]
    simp [S, this]
  have hSR : S = R := by
    refine ContinuousLinearMap.ext_on (pkg_span h G) ?_
    rintro _ ⟨i, rfl⟩
    rw [hS]
    exact he i
  rw [← hS, hSR]
  rfl

private def pkg_ball (h : H1 Ω V) : Set V := {z | ∃ (ζ : E 2 → ℝ) (D : (Fin 2 → ℕ) → E 2 → ℝ),
  IsSobolevWitness 1 2 Ω ζ D ∧ witnessSobolevNorm 1 2 Ω D ≤ 1 ∧
    h.J z =ᵐ[volume.restrict Ω] ζ ∧ ∀ i, h.G i z =ᵐ[volume.restrict Ω] D (Pi.single i 1)}

private theorem pkg_dual_eq [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V)
    (L : (E 2 → ℝ) → ((Fin 2 → ℕ) → E 2 → ℝ) → ℝ) (l : V →L[ℝ] ℝ)
    (hL : ∀ ζ D, IsSobolevWitness 1 2 Ω ζ D → ∀ z, h.J z =ᵐ[volume.restrict Ω] ζ →
      (∀ i, h.G i z =ᵐ[volume.restrict Ω] D (Pi.single i 1)) → L ζ D = l z) :
    dualNorm 2 Ω L = ⨆ z ∈ pkg_ball h, ‖l z‖ₑ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ζ => iSup_le fun D => iSup_le fun hζ => iSup_le fun hn => ?_
    obtain ⟨z, h1, h2, -⟩ := of_wit hΩ h hζ
    rw [hL ζ D hζ z h1 h2]
    exact le_iSup₂ (f := fun z (_ : z ∈ pkg_ball h) => ‖l z‖ₑ) z ⟨ζ, D, hζ, hn, h1, h2⟩
  · refine iSup₂_le fun z ⟨ζ, D, hζ, hn, h1, h2⟩ => ?_
    rw [← hL ζ D hζ z h1 h2]
    exact le_iSup_of_le ζ (le_iSup_of_le D (le_iSup_of_le hζ (le_iSup_of_le hn le_rfl)))

private theorem pkg_ball_le [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {z : V}
    (hz : z ∈ pkg_ball h) :
    ‖z‖ ≤ 1 := by
  obtain ⟨ζ, D, hζ, hn, h1, h2⟩ := hz
  obtain ⟨z', h1', -, h3, -⟩ := of_wit hΩ h hζ
  have : z = z' := h.inj (Lp.ext (h1.trans h1'.symm))
  rw [this]
  have h4 := h3.trans hn
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h4

private theorem pkg_sup_le [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V)
    (l : V →L[ℝ] ℝ) :
    ⨆ z ∈ pkg_ball h, ‖l z‖ₑ ≤ ENNReal.ofReal ‖l‖ := by
  refine iSup₂_le fun z hz => ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((l.le_opNorm z).trans ?_)
  exact mul_le_of_le_one_right (norm_nonneg _) (pkg_ball_le hΩ h hz)

private theorem pkg_sup_meas (h : H1 Ω V) (G : Eig h.J) {T : ℝ} {l : ℝ → V →L[ℝ] ℝ}
    (hl : ∀ z, AEStronglyMeasurable (fun t => l t z) (tm T)) :
    AEStronglyMeasurable (fun t => ⨆ z ∈ pkg_ball h, ‖l t z‖ₑ) (tm T) := by
  have := pkg_sep h G
  obtain ⟨c, hcs, hcc, hcd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    (pkg_ball h)).exists_countable_dense_subset
  have h1 : ∀ t, ⨆ z ∈ pkg_ball h, ‖l t z‖ₑ = ⨆ z ∈ c, ‖l t z‖ₑ := by
    intro t
    refine le_antisymm (iSup₂_le fun z hz => ?_) (biSup_mono hcs)
    have h2 : IsClosed {z | ‖l t z‖ₑ ≤ ⨆ z ∈ c, ‖l t z‖ₑ} :=
      isClosed_le (l t).continuous.eNorm continuous_const
    exact h2.closure_subset_iff.2
      (fun y hy => le_iSup₂ (f := fun z (_ : z ∈ c) => ‖l t z‖ₑ) y hy) (hcd hz)
  simp_rw [h1]
  exact (AEMeasurable.biSup c hcc fun z _ => (hl z).eNorm).aestronglyMeasurable

private theorem pkg_J_le (h : H1 Ω V) (v : V) : ‖h.J v‖ ≤ ‖v‖ := by
  have h1 := h.inner_eq v v
  simp only [real_inner_self_eq_norm_sq, Fin.sum_univ_two] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by linarith [sq_nonneg ‖h.G 0 v‖, sq_nonneg ‖h.G 1 v‖])

private theorem pkg_wit_meas (h : H1 Ω V) {T : ℝ} {u : ℝ → V} {g : ℝ → Fin 2 → V}
    {k : ℝ → Fin 2 → Fin 2 → V} (hu : AEStronglyMeasurable u (tm T))
    (hg : ∀ i, AEStronglyMeasurable (fun t => g t i) (tm T))
    (hk : ∀ i j, AEStronglyMeasurable (fun t => k t i j) (tm T)) (α : Fin 2 → ℕ) :
    AEStronglyMeasurable (fun t => wit h (u t) (g t) (k t) α) (tm T) := by
  have hc : ∀ (A : V →L[ℝ] L2 Ω) {f : ℝ → V}, AEStronglyMeasurable f (tm T) →
      AEStronglyMeasurable (fun t => A (f t)) (tm T) := fun A f hf =>
    A.continuous.comp_aestronglyMeasurable hf
  unfold wit
  split
  all_goals first
    | exact hc _ hu
    | exact hc _ (hg _)
    | exact hc _ (hk _ _)
    | exact aestronglyMeasurable_const

private theorem pkg_slice {S : Measure (E 2)} {f : E 2 → ℝ} {F : Lp ℝ 2 S} (hf : f =ᵐ[S] F) :
    eLpNorm f 2 S = ENNReal.ofReal ‖F‖ := by
  rw [eLpNorm_congr_ae hf, ofReal_norm, Lp.eNorm_def]

private theorem pkg_slice_meas {S : Measure (E 2)} {T : ℝ} {f : ℝ → E 2 → ℝ} {F : ℝ → Lp ℝ 2 S}
    (hF : AEStronglyMeasurable F (tm T)) (hf : ∀ᵐ t ∂(tm T), f t =ᵐ[S] F t) :
    AEStronglyMeasurable (fun t => eLpNorm (f t) 2 S) (tm T) := by
  refine (hF.eNorm.aestronglyMeasurable).congr ?_
  filter_upwards [hf] with t ht
  rw [pkg_slice ht, ofReal_norm]

end

section

private structure pkg_St {Ω : Set (E 2)} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : H1 Ω V) (M : Model 2) (χ b : ℝ) (β : E 2 → ℝ) (φ μ σ p : V) (v : Fin 2 → L2 Ω)
    (gφ : Fin 2 → V) (kφ : Fin 2 → Fin 2 → V) (gp vV : Fin 2 → V)
    (lφ lσ cφ cσ : V →L[ℝ] ℝ) : Prop where
  r1 : Reg2 h φ gφ
  r2 : ∀ i, Reg2 h (gφ i) (kφ i)
  r3 : Reg2 h p gp
  r4 : ∀ i, h.J (vV i) = v i
  r5 : ∀ ζ, lφ ζ = Fphi h M φ μ σ v ζ
  r6 : ∀ ζ, lσ ζ = Fsig h M χ b φ μ σ v β ζ
  r7 : ∀ ζ, cφ ζ = ∫ x in Ω, h.J φ x * ∑ i, v i x * h.G i ζ x
  r8 : ∀ ζ, cσ ζ = ∫ x in Ω, h.J σ x * ∑ i, v i x * h.G i ζ x

private theorem pkg_St.unique {Ω : Set (E 2)} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    {h : H1 Ω V} {M : Model 2} {χ b : ℝ} {β : E 2 → ℝ} {φ μ σ p : V} {v : Fin 2 → L2 Ω}
    {gφ gφ' : Fin 2 → V} {kφ kφ' : Fin 2 → Fin 2 → V} {gp vV gp' vV' : Fin 2 → V}
    {lφ lσ cφ cσ lφ' lσ' cφ' cσ' : V →L[ℝ] ℝ}
    (H : pkg_St h M χ b β φ μ σ p v gφ kφ gp vV lφ lσ cφ cσ)
    (H' : pkg_St h M χ b β φ μ σ p v gφ' kφ' gp' vV' lφ' lσ' cφ' cσ') :
    gφ = gφ' ∧ kφ = kφ' ∧ gp = gp' ∧ vV = vV' ∧ lφ = lφ' ∧ lσ = lσ' ∧ cφ = cφ' ∧ cσ = cσ' := by
  have h1 : gφ = gφ' := funext fun i => h.inj ((H.r1 i).trans (H'.r1 i).symm)
  subst h1
  refine ⟨rfl, funext fun i => funext fun j => h.inj ((H.r2 i j).trans (H'.r2 i j).symm),
    funext fun i => h.inj ((H.r3 i).trans (H'.r3 i).symm),
    funext fun i => h.inj ((H.r4 i).trans (H'.r4 i).symm), ?_, ?_, ?_, ?_⟩
  · ext ζ; rw [H.r5, H'.r5]
  · ext ζ; rw [H.r6, H'.r6]
  · ext ζ; rw [H.r7, H'.r7]
  · ext ζ; rw [H.r8, H'.r8]

private noncomputable def pkg_Y {Ω : Set (E 2)} {V : Type} [NormedAddCommGroup V]
    (M : Model 2) (K : ℝ) (μ σ : ℝ → V) (v : ℝ → Fin 2 → L2 Ω) (t : ℝ) : ℝ :=
  1 + ‖μ t‖ + ‖σ t‖ + √(∫ x in Ω, M.Γv t x ^ 2) + √(1 / K) * ∑ i, ‖v t i‖ +
    √(∫ x, M.σInfty t x ^ 2 ∂(surfaceMeasure Ω))

private def pkg_Hyp {Ω : Set (E 2)} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : H1 Ω V) (M : Model 2) (L K χ C₀ : ℝ) (φ μ σ p : ℝ → V) (v : ℝ → Fin 2 → L2 Ω)
    (t : ℝ) : Prop :=
  MemLp (M.Γv t) 2 (volume.restrict Ω) ∧ (∫ x in Ω, M.Γv t x = 0) ∧
  ((∀ x, M.Γv t x = 0) ∨ 1 / K ≤ L) ∧ MemLp (M.σInfty t) 2 (surfaceMeasure Ω) ∧
  ‖φ t‖ ^ 2 ≤ C₀ ∧ ‖h.J (σ t)‖ ^ 2 ≤ C₀ ∧
  (∀ ζ, ⟪h.J (μ t), h.J ζ⟫ = Fmu h M χ (φ t) (σ t) ζ) ∧
  Darcy h K χ (M.Γv t) (φ t) (μ t) (σ t) (p t) (v t)

private theorem pkg_sInfty_meas (M : Model 2) {T : ℝ} (hΩ : IsBoundedC3Domain Ω)
    (hM : DataAssumptions M Ω T) :
    Measurable (fun t => eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω)) := by
  obtain ⟨-, hS, -, -⟩ := finite_measures hΩ
  have h1 : Measurable (Function.uncurry M.σInfty) := hM.2.2.2.1
  have h2 : ∀ t, eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω) =
      (∫⁻ x, ‖M.σInfty t x‖ₑ ^ (2 : ℝ) ∂(surfaceMeasure Ω)) ^ (1 / (2 : ℝ)) := fun t => by
    simpa using eLpNorm_nnreal_eq_lintegral (p := 2) (μ := surfaceMeasure Ω)
      (f := M.σInfty t) (by simp) h1.of_uncurry_left.aestronglyMeasurable
  simp_rw [h2]
  refine Measurable.pow_const ?_ _
  exact Measurable.lintegral_prod_right' (f := fun z : ℝ × E 2 => ‖M.σInfty z.1 z.2‖ₑ ^ (2 : ℝ))
    (h1.eNorm.pow_const _)

private theorem pkg_hyp (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) (M : Model 2) {T : ℝ}
    (hM : DataAssumptions M Ω T) {χ₁ L C₀ K χ b : ℝ} (hP : Par M χ₁ L K χ b)
    {φ μ σ p : ℝ → V} {v : ℝ → Fin 2 → L2 Ω} (hS : WSol h G M K χ b T C₀ φ μ σ p v) :
    ∀ᵐ t ∂(tm T), pkg_Hyp h M L K χ C₀ φ μ σ p v t := by
  have h1 : ∀ᵐ t ∂(tm T), eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω) < ⊤ := by
    have h2 := (pkg_sInfty_meas M hΩ hM)
    have h3 := hM.2.2.2.2.1
    have h4 := eLpNorm_nnreal_eq_lintegral (p := 2) (μ := tm T)
      (f := fun t => eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω)) (by simp)
      h2.aestronglyMeasurable
    have h5 : ∫⁻ t in Ioo 0 T, eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω) ^ (2 : ℝ) ≠ ⊤ := by
      intro h6
      simp only [NNReal.coe_ofNat, eNorm_eq_self] at h4
      rw [h6] at h4
      have h7 : eLpNorm (fun t => eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω)) 2 (tm T) = ⊤ := by
        simpa using h4
      exact h3.ne h7
    filter_upwards [ae_lt_top (h2.pow_const _) h5] with t ht
    by_contra h8
    rw [not_lt, top_le_iff] at h8
    simp [h8] at ht
  filter_upwards [h1, hM.2.1, hS.φ_bd, hS.σ_bd, hS.eq_μ, hS.darcy] with t h1 h2 h3 h4 h5 h6
  exact ⟨h2.1, h2.2, hP.K_inv.imp (fun H => H t) id,
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 h1, h3, h4, h5, h6⟩

omit [InnerProductSpace ℝ V] in
private theorem pkg_Y_one (M : Model 2) (K : ℝ) (μ σ : ℝ → V) (v : ℝ → Fin 2 → L2 Ω) (t : ℝ) :
    1 ≤ pkg_Y M K μ σ v t := by
  unfold pkg_Y
  have : 0 ≤ ∑ i, ‖v t i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  simp only [add_assoc]
  exact le_add_of_nonneg_right (by positivity)

private theorem pkg_sq_bd {T C : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 (tm T))
    (h : ∫ t in Ioo 0 T, f t ^ 2 ≤ C) : eLpNorm f 2 (tm T) ≤ ENNReal.ofReal √C := by
  rw [eLp_sqrt hf]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h)

private theorem pkg_Y_bd (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) (M : Model 2) {T : ℝ}
    (hM : DataAssumptions M Ω T) (C₀ : ℝ) : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (K χ b : ℝ), 0 < K →
      ∀ (φ μ σ p : ℝ → V) (v : ℝ → Fin 2 → L2 Ω), WSol h G M K χ b T C₀ φ μ σ p v →
        AEStronglyMeasurable (pkg_Y M K μ σ v) (tm T) ∧
          eLpNorm (pkg_Y M K μ σ v) 2 (tm T) ≤ B := by
  obtain ⟨hv, hS, hΩo, hΩm⟩ := finite_measures hΩ
  have hg : AEStronglyMeasurable (fun t => √(∫ x in Ω, M.Γv t x ^ 2)) (tm T) := by
    have h1 := hM.1
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    have h2 : AEStronglyMeasurable (fun z : ℝ × E 2 => M.Γv z.1 z.2 ^ 2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) := h1.pow 2
    exact Real.continuous_sqrt.comp_aestronglyMeasurable h2.integral_prod_right'
  have hg4 : eLpNorm (fun t => √(∫ x in Ω, M.Γv t x ^ 2)) 2 (tm T) ≠ ⊤ := by
    have h1 : eLpNorm (fun t => √(∫ x in Ω, M.Γv t x ^ 2)) 4 (tm T) ≤
        eLpNorm (fun t => eLpNorm (M.Γv t) 2 (volume.restrict Ω)) 4 (tm T) := by
      have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := 1) 4 hg
        (g := fun t => eLpNorm (M.Γv t) 2 (volume.restrict Ω)) (by
          filter_upwards [hM.2.1] with t ht
          rw [eLp_sqrt ht.1, one_mul, Real.eNorm_of_nonneg (Real.sqrt_nonneg _), eNorm_eq_self])
      rwa [one_mul] at this
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 4)
      (by norm_num) hg
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top hM.2.2.1.ne h1) ?_) h2
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    norm_num
  have hb : AEStronglyMeasurable (fun t => √(∫ x, M.σInfty t x ^ 2 ∂(surfaceMeasure Ω)))
      (tm T) := by
    have h1 : AEStronglyMeasurable (fun z : ℝ × E 2 => M.σInfty z.1 z.2 ^ 2)
      ((volume.restrict (Ioo 0 T)).prod (surfaceMeasure Ω)) :=
      (hM.2.2.2.1.pow_const 2).aestronglyMeasurable
    exact Real.continuous_sqrt.comp_aestronglyMeasurable h1.integral_prod_right'
  have hb2 : eLpNorm (fun t => √(∫ x, M.σInfty t x ^ 2 ∂(surfaceMeasure Ω))) 2 (tm T) ≤
      eLpNorm (fun t => eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω)) 2 (tm T) := by
    have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := 1) 2 hb
      (g := fun t => eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω)) (ae_of_all _ fun t => by
        rw [one_mul, Real.eNorm_of_nonneg (Real.sqrt_nonneg _), eNorm_eq_self]
        by_cases ht : MemLp (M.σInfty t) 2 (surfaceMeasure Ω)
        · rw [eLp_sqrt ht]
        · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, not_lt, top_le_iff] at ht
          rw [ht]; exact le_top)
    rwa [one_mul] at this
  refine ⟨eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 (tm T) + ENNReal.ofReal √C₀ + ENNReal.ofReal √C₀ +
    eLpNorm (fun t => √(∫ x in Ω, M.Γv t x ^ 2)) 2 (tm T) +
    (ENNReal.ofReal √C₀ + ENNReal.ofReal √C₀) +
    eLpNorm (fun t => √(∫ x, M.σInfty t x ^ 2 ∂(surfaceMeasure Ω))) 2 (tm T), ?_, ?_⟩
  · have h1 : eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 (tm T) ≠ ⊤ :=
      (memLp_const (1 : ℝ)).eLpNorm_ne_top
    have h2 := ne_top_of_le_ne_top hM.2.2.2.2.1.ne hb2
    simp [h1, h2, hg4]
  · intro K χ b hK φ μ σ p v hW
    have hvi : ∀ i, MemLp (fun t => √(1 / K) * ‖v t i‖) 2 (tm T) := fun i =>
      (hW.v_mem i).norm.const_mul _
    have hvb : ∀ i, eLpNorm (fun t => √(1 / K) * ‖v t i‖) 2 (tm T) ≤ ENNReal.ofReal √C₀ := by
      intro i
      refine pkg_sq_bd (hvi i) ?_
      simp_rw [mul_pow, Real.sq_sqrt (one_div_pos.2 hK).le]
      rw [integral_const_mul]
      exact hW.v_int i
    have h1 : AEStronglyMeasurable (fun _ : ℝ => (1 : ℝ)) (tm T) := aestronglyMeasurable_const
    have h2 := h1.add hW.μ_mem.aestronglyMeasurable.norm
    have h3 := h2.add hW.σ_mem.aestronglyMeasurable.norm
    have h4 := h3.add hg
    have h5 := h4.add ((hvi 0).aestronglyMeasurable.add (hvi 1).aestronglyMeasurable)
    have h6 := h5.add hb
    have h7 : pkg_Y M K μ σ v = (fun _ : ℝ => (1 : ℝ)) + (fun t => ‖μ t‖) + (fun t => ‖σ t‖) +
        (fun t => √(∫ x in Ω, M.Γv t x ^ 2)) +
        ((fun t => √(1 / K) * ‖v t 0‖) + fun t => √(1 / K) * ‖v t 1‖) +
        fun t => √(∫ x, M.σInfty t x ^ 2 ∂(surfaceMeasure Ω)) := by
      ext t
      simp [pkg_Y, Fin.sum_univ_two, mul_add]
    rw [h7]
    refine ⟨h6, ?_⟩
    have h0 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
    refine (eLpNorm_add_le h0).trans (add_le_add ?_ le_rfl)
    refine (eLpNorm_add_le h0).trans (add_le_add ?_
      ((eLpNorm_add_le h0).trans (add_le_add (hvb 0) (hvb 1))))
    refine (eLpNorm_add_le h0).trans (add_le_add ?_ le_rfl)
    refine (eLpNorm_add_le h0).trans (add_le_add ?_ (pkg_sq_bd hW.σ_mem.norm hW.σ_int))
    exact (eLpNorm_add_le h0).trans (add_le_add le_rfl (pkg_sq_bd hW.μ_mem.norm hW.μ_int))

end

section

private structure pkg_Rp {Ω : Set (E 2)} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : H1 Ω V) (T : ℝ) (u : ℝ → V) (g : ℝ → Fin 2 → V) (k : ℝ → Fin 2 → Fin 2 → V) where
  f : ℝ → E 2 → ℝ
  D : (Fin 2 → ℕ) → ℝ → E 2 → ℝ
  mf : Measurable (Function.uncurry f)
  mD : ∀ α, Measurable (Function.uncurry (D α))
  af : ∀ᵐ t ∂(tm T), f t =ᵐ[volume.restrict Ω] h.J (u t)
  aD : ∀ᵐ t ∂(tm T), ∀ α, D α t =ᵐ[volume.restrict Ω] wit h (u t) (g t) (k t) α
  mu : AEStronglyMeasurable u (tm T)
  mg : ∀ i, AEStronglyMeasurable (fun t => g t i) (tm T)
  mk' : ∀ i j, AEStronglyMeasurable (fun t => k t i j) (tm T)

private theorem pkg_Rp_exists {Ω : Set (E 2)} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) {T : ℝ} {u : ℝ → V} {g : ℝ → Fin 2 → V}
    {k : ℝ → Fin 2 → Fin 2 → V} (hu : AEStronglyMeasurable u (tm T))
    (hg : ∀ i, AEStronglyMeasurable (fun t => g t i) (tm T))
    (hk : ∀ i j, AEStronglyMeasurable (fun t => k t i j) (tm T)) :
    Nonempty (pkg_Rp h T u g k) := by
  obtain ⟨hv, -, -, -⟩ := finite_measures hΩ
  obtain ⟨f, mf, af⟩ := exists_rep' (h.J.continuous.comp_aestronglyMeasurable hu)
  choose D mD aD using fun α => exists_rep' (pkg_wit_meas h hu hg hk α)
  exact ⟨⟨f, D, mf, mD, af, ae_all_iff.2 aD, hu, hg, hk⟩⟩

private structure pkg_R {Ω : Set (E 2)} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : H1 Ω V) (M : Model 2) (χ b T : ℝ) (φ μ σ p : ℝ → V) (v : ℝ → Fin 2 → L2 Ω) where
  gφ : ℝ → Fin 2 → V
  kφ : ℝ → Fin 2 → Fin 2 → V
  gp : ℝ → Fin 2 → V
  vV : ℝ → Fin 2 → V
  lφ : ℝ → V →L[ℝ] ℝ
  lσ : ℝ → V →L[ℝ] ℝ
  cφ : ℝ → V →L[ℝ] ℝ
  cσ : ℝ → V →L[ℝ] ℝ
  st : ∀ᵐ t ∂(tm T), pkg_St h M χ b (M.σInfty t) (φ t) (μ t) (σ t) (p t) (v t) (gφ t) (kφ t)
    (gp t) (vV t) (lφ t) (lσ t) (cφ t) (cσ t)
  rφ : pkg_Rp h T φ gφ kφ
  rμ : pkg_Rp h T μ (fun _ _ => 0) (fun _ _ _ => 0)
  rσ : pkg_Rp h T σ (fun _ _ => 0) (fun _ _ _ => 0)
  rp : pkg_Rp h T p gp (fun _ _ _ => 0)
  rv : ∀ i, pkg_Rp h T (fun t => vV t i) (fun _ _ => 0) (fun _ _ _ => 0)
  tr : ℝ → E 2 → ℝ
  mtr : Measurable (Function.uncurry tr)
  atr : ∀ᵐ t ∂(tm T), tr t =ᵐ[surfaceMeasure Ω] h.Tr (σ t)

variable [CompleteSpace V]

private theorem pkg_R_exists (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) (M : Model 2)
    {T : ℝ}
    (hM : DataAssumptions M Ω T) {χ₁ L C₀ K χ b : ℝ} (hc : CoefficientAssumptions M χ₁)
    (hP : Par M χ₁ L K χ b)
    {φ μ σ p : ℝ → V} {v : ℝ → Fin 2 → L2 Ω} (hS : WSol h G M K χ b T C₀ φ μ σ p v) :
    Nonempty (pkg_R h M χ b T φ μ σ p v) := by
  obtain ⟨hv, hSf, -, -⟩ := finite_measures hΩ
  obtain ⟨C, hC, H⟩ := static_bounds hΩ h M χ₁ L C₀ hc one_pos le_rfl
  have h1 : ∀ᵐ t ∂(tm T), ∃ x : ((Fin 2 → V) × (Fin 2 → Fin 2 → V) × (Fin 2 → V) × (Fin 2 → V)) ×
      ((V →L[ℝ] ℝ) × (V →L[ℝ] ℝ) × (V →L[ℝ] ℝ) × (V →L[ℝ] ℝ)),
      pkg_St h M χ b (M.σInfty t) (φ t) (μ t) (σ t) (p t) (v t) x.1.1 x.1.2.1
        x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    filter_upwards [pkg_hyp hΩ h G M hM hP hS] with t ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    obtain ⟨gφ, kφ, gp, vV, lφ, lσ, cφ, cσ, a1, a2, a3, a4, -, -, -, -, -, a5, -, a6, -, a7, -,
      a8, -⟩ := H K χ b hP (M.Γv t) (M.σInfty t) (φ t) (μ t) (σ t) (p t) (v t) h1 h2 h3 h4 h5 h6
      h7 h8 _ rfl
    exact ⟨⟨⟨gφ, kφ, gp, vV⟩, lφ, lσ, cφ, cσ⟩, a1, a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨x, hx⟩ := Filter.skolem.1 h1
  have m1 : ∀ i, AEStronglyMeasurable (fun t => (x t).1.1 i) (tm T) := fun i => by
    exact meas_of_J h (((h.G i).continuous.comp_aestronglyMeasurable hS.φ_meas).congr
      (hx.mono fun t ht => (ht.r1 i).symm))
  have m2 : ∀ i j, AEStronglyMeasurable (fun t => (x t).1.2.1 i j) (tm T) := fun i j => by
    exact meas_of_J h (((h.G j).continuous.comp_aestronglyMeasurable (m1 i)).congr
      (hx.mono fun t ht => (ht.r2 i j).symm))
  have m3 : ∀ i, AEStronglyMeasurable (fun t => (x t).1.2.2.1 i) (tm T) := fun i => by
    exact meas_of_J h (((h.G i).continuous.comp_aestronglyMeasurable hS.p_meas).congr
      (hx.mono fun t ht => (ht.r3 i).symm))
  have m4 : ∀ i, AEStronglyMeasurable (fun t => (x t).1.2.2.2 i) (tm T) := fun i => by
    exact meas_of_J h ((hS.v_mem i).aestronglyMeasurable.congr
      (hx.mono fun t ht => (ht.r4 i).symm))
  obtain ⟨tr, mtr, atr⟩ := exists_rep'
    (h.Tr.continuous.comp_aestronglyMeasurable hS.σ_mem.aestronglyMeasurable)
  have R0 : ∀ {u : ℝ → V} {g : ℝ → Fin 2 → V}, AEStronglyMeasurable u (tm T) →
      (∀ i, AEStronglyMeasurable (fun t => g t i) (tm T)) → pkg_Rp h T u g fun _ _ _ => 0 :=
    fun hu hg => (pkg_Rp_exists hΩ h hu hg fun _ _ => aestronglyMeasurable_const).some
  have R1 : ∀ {u : ℝ → V}, AEStronglyMeasurable u (tm T) →
      pkg_Rp h T u (fun _ _ => 0) fun _ _ _ => 0 := fun hu => R0 hu fun _ =>
    aestronglyMeasurable_const
  exact ⟨⟨fun t => (x t).1.1, fun t => (x t).1.2.1, fun t => (x t).1.2.2.1,
    fun t => (x t).1.2.2.2, fun t => (x t).2.1, fun t => (x t).2.2.1, fun t => (x t).2.2.2.1,
    fun t => (x t).2.2.2.2, hx, (pkg_Rp_exists hΩ h hS.φ_meas m1 m2).some,
    R1 hS.μ_mem.aestronglyMeasurable, R1 hS.σ_mem.aestronglyMeasurable, R0 hS.p_meas m3,
    fun i => R1 (m4 i), tr, mtr, atr⟩⟩

private def pkg_Bd (h : H1 Ω V) (K D ε Y : ℝ) (φ μ σ p : V) (v : Fin 2 → L2 Ω)
    (gφ : Fin 2 → V) (kφ : Fin 2 → Fin 2 → V) (gp vV : Fin 2 → V)
    (lφ lσ cφ cσ : V →L[ℝ] ℝ) : Prop :=
  ‖φ‖ ≤ D ∧ ‖h.J σ‖ ≤ D ∧ ‖μ‖ ≤ Y ∧ ‖σ‖ ≤ Y ∧ (∀ i, ‖v i‖ ≤ √K * Y) ∧
  (∀ i, ‖gφ i‖ ≤ D * Y) ∧ (∀ i j, ‖kφ i j‖ ≤ D * Y) ∧
  ‖p‖ ≤ D * Y ^ (1 + ε) ∧ (∀ i, ‖gp i‖ ≤ D * Y ^ (3 / 2 + ε)) ∧
  (∀ i, ‖vV i‖ ≤ √K * (D * Y ^ (3 / 2 + ε))) ∧
  ‖lφ‖ ≤ D * Y ^ (1 + ε) ∧ ‖lσ‖ ≤ D * Y ^ (7 / 4 + ε) ∧
  ‖cφ‖ ≤ √K * (D * Y ^ (1 + ε)) ∧ ‖cσ‖ ≤ √K * (D * Y ^ (7 / 4 + ε))

private theorem pkg_scale {K x y : ℝ} (hK : 0 < K) (h : √(1 / K) * x ≤ y) : x ≤ √K * y := by
  have h1 : √K * √(1 / K) = 1 := by
    rw [← Real.sqrt_mul hK.le, mul_one_div_cancel hK.ne', Real.sqrt_one]
  calc x = √K * (√(1 / K) * x) := by rw [← mul_assoc, h1, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

private theorem pkg_bds (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) (M : Model 2) {T : ℝ}
    (hM : DataAssumptions M Ω T) (χ₁ L C₀ : ℝ) (hc : CoefficientAssumptions M χ₁) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ D : ℝ, 0 ≤ D ∧ ∀ K χ b, Par M χ₁ L K χ b →
      ∀ (φ μ σ p : ℝ → V) (v : ℝ → Fin 2 → L2 Ω), WSol h G M K χ b T C₀ φ μ σ p v →
        ∀ R : pkg_R h M χ b T φ μ σ p v, ∀ᵐ t ∂(tm T),
          pkg_Bd h K D ε (pkg_Y M K μ σ v t) (φ t) (μ t) (σ t) (p t) (v t) (R.gφ t) (R.kφ t)
            (R.gp t) (R.vV t) (R.lφ t) (R.lσ t) (R.cφ t) (R.cσ t) := by
  obtain ⟨C, hC, H⟩ := static_bounds hΩ h M χ₁ L C₀ hc hε hε1
  refine ⟨C + √C₀, by positivity, fun K χ b hP φ μ σ p v hS R => ?_⟩
  filter_upwards [pkg_hyp hΩ h G M hM hP hS, R.st] with t ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ hst
  obtain ⟨gφ, kφ, gp, vV, lφ, lσ, cφ, cσ, a1, a2, a3, a4, b1, b2, b3, b4, b5, a5, b6, a6, b7,
    a7, b8, a8, b9⟩ := H K χ b hP (M.Γv t) (M.σInfty t) (φ t) (μ t) (σ t) (p t) (v t) h1 h2 h3
      h4 h5 h6 h7 h8 (pkg_Y M K μ σ v t) rfl
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hst.unique ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  have hY := pkg_Y_one M K μ σ v t
  have hY0 : 0 ≤ pkg_Y M K μ σ v t := zero_le_one.trans hY
  have hK := hP.K_pos
  have hs : 0 ≤ √C₀ := Real.sqrt_nonneg _
  have hw : ∀ {x y : ℝ}, 0 ≤ y → x ≤ C * y → x ≤ (C + √C₀) * y := fun hy hx =>
    hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs) hy)
  have hp : ∀ e : ℝ, 0 ≤ pkg_Y M K μ σ v t ^ e := fun e => Real.rpow_nonneg hY0 e
  have g1 : 0 ≤ √(∫ x in Ω, M.Γv t x ^ 2) := Real.sqrt_nonneg _
  have g2 : 0 ≤ √(∫ x, M.σInfty t x ^ 2 ∂(surfaceMeasure Ω)) := Real.sqrt_nonneg _
  have g3 : 0 ≤ √(1 / K) * ∑ i, ‖v t i‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have g4 := norm_nonneg (μ t)
  have g5 := norm_nonneg (σ t)
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => hw hY0 (b1 i), fun i j => hw hY0 (b2 i j),
    hw (hp _) b3, fun i => hw (hp _) (b4 i), fun i => pkg_scale hK (hw (hp _) (b5 i)),
    hw (hp _) b6, hw (hp _) b7, pkg_scale hK (hw (hp _) b8), pkg_scale hK (hw (hp _) b9)⟩
  · exact (Real.le_sqrt_of_sq_le h5).trans (le_add_of_nonneg_left hC)
  · exact (Real.le_sqrt_of_sq_le h6).trans (le_add_of_nonneg_left hC)
  · unfold pkg_Y; linarith
  · unfold pkg_Y; linarith
  · refine pkg_scale hK ?_
    have g6 : √(1 / K) * ‖v t i‖ ≤ √(1 / K) * ∑ i, ‖v t i‖ :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ‖v t i‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ i)) (Real.sqrt_nonneg _)
    unfold pkg_Y; linarith

end

section

open scoped Classical in
private noncomputable def pkg_z (h : H1 Ω V) (ζ : E 2 → ℝ) : V :=
  if H : ∃ z, h.J z =ᵐ[volume.restrict Ω] ζ then H.choose else 0

private theorem pkg_z_eq (h : H1 Ω V) {ζ : E 2 → ℝ} {z : V} (hz : h.J z =ᵐ[volume.restrict Ω] ζ) :
    pkg_z h ζ = z := by
  have H : ∃ z, h.J z =ᵐ[volume.restrict Ω] ζ := ⟨z, hz⟩
  rw [pkg_z, dite_eq_left H]
  exact h.inj (Lp.ext (H.choose_spec.trans hz.symm))

private theorem pkg_wn_meas {h : H1 Ω V} {T : ℝ} {u : ℝ → V} {g : ℝ → Fin 2 → V}
    {k : ℝ → Fin 2 → Fin 2 → V} (R : pkg_Rp h T u g k) (j : ℕ) :
    AEStronglyMeasurable (fun t => witnessSobolevNorm j 2 Ω fun α => R.D α t) (tm T) := by
  unfold witnessSobolevNorm
  refine Finset.aestronglyMeasurable_fun_sum _ fun α _ => ?_
  refine pkg_slice_meas (pkg_wit_meas h R.mu R.mg R.mk' α) ?_
  filter_upwards [R.aD] with t ht using ht α

private theorem pkg_boch {h : H1 Ω V} {T : ℝ} {u : ℝ → V} {g : ℝ → Fin 2 → V}
    {k : ℝ → Fin 2 → Fin 2 → V} (R : pkg_Rp h T u g k) (j : ℕ) {s B : ℝ≥0∞}
    (hj : ∀ᵐ t ∂(tm T), IsSobolevWitness j 2 Ω (R.f t) fun α => R.D α t)
    (hB : bochnerSobolevNorm j 2 s Ω T R.D ≤ B) (hB' : B ≠ ⊤) :
    IsBochnerSobolev j 2 s Ω T R.f R.D :=
  ⟨R.mf.aestronglyMeasurable, fun α _ => (R.mD α).aestronglyMeasurable, hj,
    hB.trans_lt hB'.lt_top⟩

private theorem pkg_tder [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J)
    {T : ℝ}
    {u₀ : E 2 → ℝ} (hu₀ : MemLp u₀ 2 (volume.restrict Ω)) {f : ℝ → E 2 → ℝ}
    (mf : Measurable (Function.uncurry f)) {a : ℝ → L2 Ω}
    (haf : ∀ᵐ t ∂(tm T), f t =ᵐ[volume.restrict Ω] a t) (ha : Integrable a (tm T))
    {l : ℝ → V →L[ℝ] ℝ} {F : ℝ → V → ℝ} (hlF : ∀ᵐ t ∂(tm T), ∀ ζ, l t ζ = F t ζ)
    (hF : ∀ i, Integrable (fun t => F t (G.w i)) (tm T)) {N : ℝ → ℝ} (hN : Integrable N (tm T))
    (hlN : ∀ᵐ t ∂(tm T), ‖l t‖ ≤ N t)
    (he : ∀ i, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Iio T →
      -(∫ t in Ioo 0 T, deriv θ t * ⟪a t, G.e i⟫) - θ 0 * (∫ x in Ω, u₀ x * G.e i x) =
        ∫ t in Ioo 0 T, θ t * F t (G.w i)) {s B : ℝ≥0∞}
    (hd : eLpNorm (fun t => dualNorm 2 Ω fun ζ _ => l t (pkg_z h ζ)) s (tm T) ≤ B)
    (hB : B ≠ ⊤) :
    IsWeakTimeDerivDual 2 s Ω T f u₀ fun t ζ => l t (pkg_z h ζ) := by
  have hl : ∀ i, AEStronglyMeasurable (fun t => l t (G.w i)) (tm T) := fun i =>
    (hF i).1.congr (by filter_upwards [hlF] with t ht using (ht _).symm)
  refine ⟨hu₀, mf.aestronglyMeasurable, ?_, ?_, fun ζ D hζ => pkg_meas h G hl _,
    hd.trans_lt hB.lt_top, fun ζ D hζ θ h1 h2 h3 => ?_⟩
  · filter_upwards [haf] with t ht
    exact (memLp_congr_ae ht).2 (Lp.memLp (a t))
  · have h1 : (fun t => eLpNorm (f t) 2 (volume.restrict Ω)) =ᵐ[tm T] fun t => ‖a t‖ₑ := by
      filter_upwards [haf] with t ht
      rw [pkg_slice ht, ofReal_norm]
    rw [eLpNorm_congr_ae h1, eLpNorm_eNorm _ ha.1]
    exact (memLp_one_iff_integrable.2 ha).eLpNorm_lt_top
  · obtain ⟨z, z1, -, -, -⟩ := of_wit hΩ h hζ
    have h4 : ∀ (F : L2 Ω) {F' ζ : E 2 → ℝ} (z : L2 Ω), F' =ᵐ[volume.restrict Ω] F →
        z =ᵐ[volume.restrict Ω] ζ → ∫ x in Ω, F' x * ζ x = ⟪F, z⟫ := fun F F' ζ z hF hz =>
      (inner_toFun hF.symm hz).symm
    have h5 := pkg_ext h G hl hN hlN ha (hu₀.toLp u₀) h1 h2 (fun i => ?_) z
    · dsimp only
      rw [pkg_z_eq h z1, ← h5, h4 (hu₀.toLp u₀) (h.J z) hu₀.coeFn_toLp.symm z1]
      congr 2
      refine integral_congr_ae ?_
      filter_upwards [haf] with t ht
      rw [h4 (a t) (h.J z) ht z1]
    · rw [G.J_w, ← h4 (hu₀.toLp u₀) (G.e i) hu₀.coeFn_toLp.symm (ae_eq_refl _), he i θ h1 h2 h3]
      refine integral_congr_ae ?_
      filter_upwards [hlF] with t ht
      rw [ht]

private theorem pkg_unscale {K : ℝ} (hK : 0 < K) {A X : ℝ≥0∞} (h : A ≤ ENNReal.ofReal √K * X) :
    ENNReal.ofReal (1 / √K) * A ≤ X := by
  have h1 : ENNReal.ofReal (1 / √K) * ENNReal.ofReal √K = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (Real.sqrt_pos.2 hK).ne',
      ENNReal.ofReal_one]
  calc _ ≤ ENNReal.ofReal (1 / √K) * (ENNReal.ofReal √K * X) := by gcongr
    _ = X := by rw [← mul_assoc, h1, one_mul]

end

section

private noncomputable def pkg_X (Dt : ℝ) (B : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal Dt * (1 + B) ^ (2 : ℝ)

private theorem pkg_absorb {D Dt e : ℝ} {B : ℝ≥0∞} (hD : D ≤ Dt) (h0 : 0 ≤ e) (h2 : e ≤ 2) :
    ENNReal.ofReal D * B ^ e ≤ pkg_X Dt B :=
  mul_le_mul' (ENNReal.ofReal_le_ofReal hD) ((ENNReal.rpow_le_rpow le_add_self h0).trans
    (ENNReal.rpow_le_rpow_of_exponent_le le_self_add h2))

private structure pkg_Cx {Ω : Set (E 2)} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : H1 Ω V) (G : Eig h.J) (M : Model 2) (K χ b T C₀ L w r k q ε c D Dt : ℝ) (B : ℝ≥0∞)
    {φ μ σ p : ℝ → V} {v : ℝ → Fin 2 → L2 Ω} (R : pkg_R h M χ b T φ μ σ p v) : Prop where
  hS : WSol h G M K χ b T C₀ φ μ σ p v
  hbL : b ≤ L
  hD : 0 ≤ D
  hε : 0 < ε
  hc0 : 0 ≤ c
  hx : ∀ x, x ≤ 7 * D + 1 → c * x ≤ Dt
  hx' : ∀ x, x ≤ 7 * D + 1 → x ≤ Dt
  hTD : √L * ‖h.Tr‖ ≤ Dt
  Hw : ∀ (u : V) (g k) (D : (Fin 2 → ℕ) → E 2 → ℝ),
    (∀ α, D α =ᵐ[volume.restrict Ω] wit h u g k α) →
    witnessSobolevNorm 0 2 Ω D ≤ ENNReal.ofReal c * ENNReal.ofReal ‖h.J u‖ ∧
    witnessSobolevNorm 1 2 Ω D ≤ ENNReal.ofReal c * ENNReal.ofReal ‖u‖ ∧
    witnessSobolevNorm 2 2 Ω D ≤ ENNReal.ofReal c * ENNReal.ofReal (‖u‖ + ∑ i, ‖g i‖) ∧
    witnessSobolevNorm 3 2 Ω D ≤
      ENNReal.ofReal c * ENNReal.ofReal (‖u‖ + ∑ i, ‖g i‖ + ∑ i, ∑ j, ‖k i j‖)
  sk : (1 + ε) * k ≤ 2
  sw : (1 + ε) * w ≤ 2
  sq : (3 / 2 + ε) * q ≤ 2
  sr : (7 / 4 + ε) * r ≤ 2
  hk : 1 ≤ k
  hq : 1 ≤ q
  hr : 1 ≤ r
  hr2 : r ≤ 2
  hw : 1 ≤ w
  hw2 : w ≤ 2
  hYm : AEStronglyMeasurable (pkg_Y M K μ σ v) (tm T)
  hY1 : ∀ t, 1 ≤ pkg_Y M K μ σ v t
  hYB : eLpNorm (pkg_Y M K μ σ v) 2 (tm T) ≤ B
  bd : ∀ᵐ t ∂(tm T), pkg_Bd h K D ε (pkg_Y M K μ σ v t) (φ t) (μ t) (σ t) (p t) (v t)
    (R.gφ t) (R.kφ t) (R.gp t) (R.vV t) (R.lφ t) (R.lσ t) (R.cφ t) (R.cσ t)

variable {h : H1 Ω V} {G : Eig h.J} {M : Model 2} {K χ b T C₀ L w r k q ε c D Dt : ℝ}
  {B : ℝ≥0∞} {φ μ σ p : ℝ → V} {v : ℝ → Fin 2 → L2 Ω} {R : pkg_R h M χ b T φ μ σ p v}
  (H : pkg_Cx h G M K χ b T C₀ L w r k q ε c D Dt B R)

include H

private theorem pkg_tX {κ s e D' : ℝ} (hκ : 0 ≤ κ) (hs : 1 ≤ s) (he : e * s ≤ 2) (hD : 0 ≤ D')
    (hDt : D' ≤ Dt) {A : ℝ → ℝ≥0∞} (hAm : AEStronglyMeasurable A (tm T))
    (hA : ∀ᵐ t ∂(tm T), A t ≤ ENNReal.ofReal (κ * (D' * pkg_Y M K μ σ v t ^ e))) :
    eLpNorm A (ENNReal.ofReal s) (tm T) ≤ ENNReal.ofReal κ * pkg_X Dt B := by
  have h0 : 0 < s := zero_lt_one.trans_le hs
  refine (pkg_time H.hYm H.hY1 H.hYB h0 he (mul_nonneg hκ hD) hAm
    (by simpa only [mul_assoc] using hA)).trans ?_
  rw [ENNReal.ofReal_mul hκ, mul_assoc]
  refine mul_le_mul' le_rfl (pkg_absorb hDt (by positivity) ?_)
  rw [div_le_iff₀ h0]
  linarith

private theorem pkg_wt {u : ℝ → V} {g : ℝ → Fin 2 → V} {k' : ℝ → Fin 2 → Fin 2 → V}
    (R' : pkg_Rp h T u g k') {j : ℕ} {κ s e : ℝ} (hκ : 0 ≤ κ) (hs : 1 ≤ s) (he : e * s ≤ 2)
    {N : ℝ → ℝ} (hw : ∀ᵐ t ∂(tm T), witnessSobolevNorm j 2 Ω (fun α => R'.D α t) ≤
      ENNReal.ofReal c * ENNReal.ofReal (N t))
    (hN : ∀ᵐ t ∂(tm T), N t ≤ κ * ((7 * D + 1) * pkg_Y M K μ σ v t ^ e)) :
    bochnerSobolevNorm j 2 (ENNReal.ofReal s) Ω T R'.D ≤ ENNReal.ofReal κ * pkg_X Dt B := by
  have h0 := H.hD
  refine pkg_tX H hκ hs he (mul_nonneg H.hc0 (by positivity)) (H.hx _ le_rfl)
    (pkg_wn_meas R' j) ?_
  filter_upwards [hw, hN] with t h1 h2
  refine h1.trans ?_
  rw [← ENNReal.ofReal_mul H.hc0]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h2 H.hc0).trans_eq (by ring))

private theorem pkg_wtop {u : ℝ → V} {g : ℝ → Fin 2 → V} {k' : ℝ → Fin 2 → Fin 2 → V}
    (R' : pkg_Rp h T u g k') {j : ℕ} {N : ℝ → ℝ} (hw : ∀ᵐ t ∂(tm T),
      witnessSobolevNorm j 2 Ω (fun α => R'.D α t) ≤ ENNReal.ofReal c * ENNReal.ofReal (N t))
    (hN : ∀ᵐ t ∂(tm T), N t ≤ D) : bochnerSobolevNorm j 2 ⊤ Ω T R'.D ≤ pkg_X Dt B := by
  refine (pkg_top (D := c * D) (pkg_wn_meas R' j) ?_).trans ((ENNReal.ofReal_le_ofReal
    (H.hx D (by linarith [H.hD]))).trans (le_mul_of_one_le_right'
      (ENNReal.one_le_rpow le_self_add (by norm_num))))
  filter_upwards [hw, hN] with t h1 h2
  refine h1.trans ?_
  rw [← ENNReal.ofReal_mul H.hc0]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 H.hc0)

private theorem pkg_dt [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω) {κ s e : ℝ} (hκ : 0 ≤ κ)
    (hs : 1 ≤ s) (he : e * s ≤ 2) {l : ℝ → V →L[ℝ] ℝ}
    (hl : ∀ z, AEStronglyMeasurable (fun t => l t z) (tm T))
    (hlb : ∀ᵐ t ∂(tm T), ‖l t‖ ≤ κ * (D * pkg_Y M K μ σ v t ^ e))
    {Λ : ℝ → (E 2 → ℝ) → ((Fin 2 → ℕ) → E 2 → ℝ) → ℝ}
    (hL : ∀ᵐ t ∂(tm T), ∀ ζ D, IsSobolevWitness 1 2 Ω ζ D → ∀ z, h.J z =ᵐ[volume.restrict Ω] ζ →
      (∀ i, h.G i z =ᵐ[volume.restrict Ω] D (Pi.single i 1)) → Λ t ζ D = l t z) :
    eLpNorm (fun t => dualNorm 2 Ω (Λ t)) (ENNReal.ofReal s) (tm T) ≤
      ENNReal.ofReal κ * pkg_X Dt B := by
  have h1 : (fun t => dualNorm 2 Ω (Λ t)) =ᵐ[tm T] fun t => ⨆ z ∈ pkg_ball h, ‖l t z‖ₑ := by
    filter_upwards [hL] with t ht
    exact pkg_dual_eq hΩ h (Λ t) (l t) ht
  rw [eLpNorm_congr_ae h1]
  refine pkg_tX H hκ hs he H.hD (H.hx' _ (by linarith [H.hD])) (pkg_sup_meas h G hl) ?_
  filter_upwards [hlb] with t ht
  exact (pkg_sup_le hΩ h (l t)).trans (ENNReal.ofReal_le_ofReal ht)

private theorem pkg_one {x : ℝ} (t : ℝ) (hx : x ≤ D) : x ≤ D * pkg_Y M K μ σ v t :=
  hx.trans (le_mul_of_one_le_right H.hD (H.hY1 t))

private theorem pkg_du [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω) {u : ℝ → V} {g k'}
    (R' : pkg_Rp h T u g k') {s : ℝ} (hs : 1 ≤ s) (hs2 : s ≤ 2)
    (hu : ∀ᵐ t ∂(tm T), ‖h.J (u t)‖ ≤ D) :
    eLpNorm (fun t => dualNorm 2 Ω fun ζ _ => ∫ x in Ω, R'.f t x * ζ x) (ENNReal.ofReal s)
      (tm T) ≤ pkg_X Dt B := by
  simpa using pkg_dt H hΩ (κ := 1) (e := 1) zero_le_one hs (by linarith)
    (l := fun t => (innerSL ℝ (h.J (u t))).comp h.J)
    (fun z => (h.J.continuous.comp_aestronglyMeasurable R'.mu).inner aestronglyMeasurable_const)
    (by
      filter_upwards [hu] with t ht
      rw [Real.rpow_one, one_mul]
      refine pkg_one H t (le_trans ?_ ht)
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z =>
        (norm_inner_le_norm _ (h.J z)).trans
          (mul_le_mul_of_nonneg_left (pkg_J_le h z) (norm_nonneg _)))
    (by filter_upwards [R'.af] with t ha ζ D hζ z z1 z2 using (inner_toFun ha.symm z1).symm)

private theorem pkg_dl [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω) {s e : ℝ} (hs : 1 ≤ s)
    (he : e * s ≤ 2) {l : ℝ → V →L[ℝ] ℝ} {F : ℝ → V → ℝ}
    (hF : ∀ i, Integrable (fun t => F t (G.w i)) (tm T)) (hl : ∀ᵐ t ∂(tm T), ∀ ζ, l t ζ = F t ζ)
    (hlb : ∀ᵐ t ∂(tm T), ‖l t‖ ≤ D * pkg_Y M K μ σ v t ^ e) :
    eLpNorm (fun t => dualNorm 2 Ω fun ζ _ => l t (pkg_z h ζ)) (ENNReal.ofReal s) (tm T) ≤
      pkg_X Dt B := by
  simpa using pkg_dt H hΩ (κ := 1) zero_le_one hs he
    (pkg_meas h G fun i => (hF i).1.congr
      (by filter_upwards [hl] with t ht using (ht _).symm))
    (by simpa using hlb) (ae_of_all _ fun t ζ D hζ z z1 z2 => by rw [pkg_z_eq h z1])

private theorem pkg_dc [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω) {s e : ℝ} (hs : 1 ≤ s)
    (he : e * s ≤ 2) {u : ℝ → V} {g k'} (R' : pkg_Rp h T u g k') {l : ℝ → V →L[ℝ] ℝ}
    (hl : ∀ᵐ t ∂(tm T), ∀ ζ, l t ζ = ∫ x in Ω, h.J (u t) x * ∑ i, v t i x * h.G i ζ x)
    (hlb : ∀ᵐ t ∂(tm T), ‖l t‖ ≤ √K * (D * pkg_Y M K μ σ v t ^ e)) :
    eLpNorm (fun t => dualNorm 2 Ω fun _ Dζ => -∫ x in Ω, R'.f t x *
      ∑ i, (R.rv i).f t x * Dζ (Pi.single i 1) x) (ENNReal.ofReal s) (tm T) ≤
        ENNReal.ofReal √K * pkg_X Dt B := by
  obtain ⟨hv, -, -, -⟩ := finite_measures hΩ
  have e1 : ∀ᵐ t ∂(tm T), ∀ (ζ : Fin 2 → E 2 → ℝ) z,
      (∀ i, h.G i z =ᵐ[volume.restrict Ω] ζ i) →
        ∫ x in Ω, R'.f t x * ∑ i, (R.rv i).f t x * ζ i x = l t z := by
    filter_upwards [hl, R'.af, (R.rv 0).af, (R.rv 1).af, R.st] with t h1 a1 a2 a3 ht ζ z hz
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [a1, a2, a3, hz 0, hz 1] with x b1 b2 b3 b4 b5
    rw [Fin.sum_univ_two, Fin.sum_univ_two, b1, b2, b3, b4, b5, ht.r4, ht.r4]
  refine pkg_dt H hΩ (Real.sqrt_nonneg _) hs he (l := fun t => -l t) (fun z => ?_)
    (by simpa using hlb) ?_
  · have h1 : AEStronglyMeasurable (fun y : ℝ × E 2 => R'.f y.1 y.2 *
        ∑ i, (R.rv i).f y.1 y.2 * h.G i z y.2) ((tm T).prod (volume.restrict Ω)) :=
      R'.mf.aestronglyMeasurable.mul (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (R.rv i).mf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (h.G i z)).comp_snd)
    refine (h1.integral_prod_right'.congr ?_).neg
    filter_upwards [e1] with t ht using ht _ z fun i => ae_eq_refl _
  · filter_upwards [e1] with t ht ζ Dζ hζ z z1 z2
    rw [ht (fun i => Dζ (Pi.single i 1)) z z2, neg_apply]

private theorem pkg_n10 : ENNReal.ofReal √b * eLpNorm
    (fun t => eLpNorm (R.tr t) 2 (surfaceMeasure Ω)) 2
    (tm T) ≤ pkg_X Dt B := by
  have h3 : eLpNorm (fun t => eLpNorm (R.tr t) 2 (surfaceMeasure Ω)) (ENNReal.ofReal 2) (tm T) ≤
      ENNReal.ofReal ‖h.Tr‖ * B ^ (2 / 2 : ℝ) := by
    refine pkg_time H.hYm H.hY1 H.hYB (e := 1) two_pos (by norm_num) (norm_nonneg _)
      (pkg_slice_meas (h.Tr.continuous.comp_aestronglyMeasurable R.rσ.mu) R.atr) ?_
    filter_upwards [H.bd, R.atr] with t ht ha
    rw [pkg_slice ha, Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal ((h.Tr.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ht.2.2.2.1 (norm_nonneg _)))
  rw [ENNReal.ofReal_ofNat] at h3
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt H.hbL)) h3).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact pkg_absorb H.hTD (by norm_num) (by norm_num)

private theorem pkg_n13 (i : Fin 2) : eLpNorm
    (fun t => eLpNorm ((R.rv i).f t) 2 (volume.restrict Ω)) 2
    (tm T) ≤ ENNReal.ofReal √K * pkg_X Dt B := by
  have h0 := pkg_tX H (s := 2) (e := 1) (D' := 1) (Real.sqrt_nonneg K) one_le_two (by norm_num)
    zero_le_one (H.hx' _ (by linarith [H.hD]))
    (pkg_slice_meas (h.J.continuous.comp_aestronglyMeasurable (R.rv i).mu) (R.rv i).af) ?_
  · rwa [ENNReal.ofReal_ofNat] at h0
  filter_upwards [H.bd, (R.rv i).af, R.st] with t ht ha hst
  rw [pkg_slice ha, hst.r4, Real.rpow_one, one_mul]
  exact ENNReal.ofReal_le_ofReal (ht.2.2.2.2.1 i)

omit H

private theorem pkg_cx [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J)
    (M : Model 2) {T : ℝ} (hM : DataAssumptions M Ω T) (χ₁ L C₀ : ℝ)
    (hc : CoefficientAssumptions M χ₁) {k q r w : ℝ} (hk : 1 ≤ k) (hk2 : k < 2) (hq : 1 ≤ q)
    (hq2 : q < 4 / 3) (hr : 1 < r) (hr2 : r < 8 / 7) (hw : 4 / 3 ≤ w) (hw2 : w < 2) :
    ∃ (ε c D Dt : ℝ) (B : ℝ≥0∞), B ≠ ⊤ ∧ ∀ K χ b, Par M χ₁ L K χ b →
      ∀ (φ μ σ p : ℝ → V) (v : ℝ → Fin 2 → L2 Ω), WSol h G M K χ b T C₀ φ μ σ p v →
        ∀ R : pkg_R h M χ b T φ μ σ p v,
          pkg_Cx h G M K χ b T C₀ L w r k q ε c D Dt B R := by
  have key : ∀ {a s : ℝ}, 0 < s → a * s < 2 → 0 < 2 / s - a := fun h0 h1 => by
    rwa [sub_pos, lt_div_iff₀ h0]
  have key2 : ∀ {a s ε : ℝ}, 0 < s → ε ≤ 2 / s - a → (a + ε) * s ≤ 2 := fun h0 h1 => by
    rw [← le_div_iff₀ h0]; linarith
  obtain ⟨ε, hε, h1, h2, h3, h4, h5⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ 2 / k - 1 ∧ ε ≤ 2 / w - 1 ∧
      ε ≤ 2 / q - 3 / 2 ∧ ε ≤ 2 / r - 7 / 4 :=
    ⟨min 1 (min (2 / k - 1) (min (2 / w - 1) (min (2 / q - 3 / 2) (2 / r - 7 / 4)))),
      lt_min one_pos (lt_min (key (by linarith) (by linarith)) (lt_min
        (key (by linarith) (by linarith)) (lt_min (key (by linarith) (by linarith))
          (key (by linarith) (by linarith))))), by simp⟩
  obtain ⟨D, hD, H'⟩ := pkg_bds hΩ h G M hM χ₁ L C₀ hc hε h1
  obtain ⟨B, hBt, HB⟩ := pkg_Y_bd hΩ h G M hM C₀
  obtain ⟨Cw, hCw, Hw⟩ := wit_norm h
  have hc0 : 0 ≤ Cw.toReal := ENNReal.toReal_nonneg
  have h6 : 0 ≤ √L * ‖h.Tr‖ := by positivity
  have h7 : 0 ≤ Cw.toReal * (7 * D + 1) := by positivity
  refine ⟨ε, Cw.toReal, D, (Cw.toReal + 1) * (7 * D + 1) + √L * ‖h.Tr‖, B, hBt,
    fun K χ b hP φ μ σ p v hS R => ?_⟩
  obtain ⟨hYm, hYB⟩ := HB K χ b hP.K_pos φ μ σ p v hS
  exact ⟨hS, hP.b_le, hD, hε, hc0, fun x h => by linarith [mul_le_mul_of_nonneg_left h hc0],
    fun x h => by linarith, by linarith, (ENNReal.ofReal_toReal hCw).symm ▸ Hw,
    key2 (by linarith) h2, key2 (by linarith) h3, key2 (by linarith) h4, key2 (by linarith) h5,
    hk, hq, hr.le, by linarith, by linarith, hw2.le, hYm, pkg_Y_one M K μ σ v, hYB,
    H' K χ b hP φ μ σ p v hS R⟩

end

section

private theorem pkg_Rp.d1 {h : H1 Ω V} {T : ℝ} {u : ℝ → V} {g : ℝ → Fin 2 → V}
    {k : ℝ → Fin 2 → Fin 2 → V} (R : pkg_Rp h T u g k) :
    ∀ᵐ t ∂(tm T), ∀ i, R.D (Pi.single i 1) t =ᵐ[volume.restrict Ω] h.G i (u t) := by
  filter_upwards [R.aD] with t ht i
  have := ht (Pi.single i 1)
  fin_cases i <;> simpa [wit] using this

section
variable {h : H1 Ω V} {G : Eig h.J} {M : Model 2} {T C₀ K χ b : ℝ}
  {φ μ σ p : ℝ → V} {v : ℝ → Fin 2 → L2 Ω}

private theorem pkg_eq_φ [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω)
    (R : pkg_R h M χ b T φ μ σ p v) :
    ∀ᵐ t ∂(tm T), ∀ (ζ : E 2 → ℝ) (Dζ : (Fin 2 → ℕ) → E 2 → ℝ), IsSobolevWitness 1 2 Ω ζ Dζ →
      R.lφ t (pkg_z h ζ) = ∫ x in Ω, (-(M.m (R.rφ.f t x) *
          ∑ i, R.rμ.D (Pi.single i 1) t x * Dζ (Pi.single i 1) x) +
        M.Γφ (R.rφ.f t x) (R.rμ.f t x) (R.rσ.f t x) * ζ x +
        R.rφ.f t x * ∑ i, (R.rv i).f t x * Dζ (Pi.single i 1) x) := by
  filter_upwards [R.st, R.rφ.af, R.rμ.af, R.rσ.af, R.rμ.d1, (R.rv 0).af, (R.rv 1).af] with
    t ht a1 a2 a3 a4 a5 a6 ζ Dζ hζ
  obtain ⟨z, z1, z2, -, -⟩ := of_wit hΩ h hζ
  rw [pkg_z_eq h z1, ht.r5, Fphi]
  refine integral_congr_ae ?_
  rw [ht.r4] at a5 a6
  filter_upwards [a1, a2, a3, a4 0, a4 1, a5, a6, z1, z2 0, z2 1] with x
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  simp only [Fin.sum_univ_two, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]

private theorem pkg_eq_σ [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω)
    (R : pkg_R h M χ b T φ μ σ p v) :
    ∀ᵐ t ∂(tm T), ∀ (ζ : E 2 → ℝ) (Dζ : (Fin 2 → ℕ) → E 2 → ℝ) (g : E 2 → ℝ),
      IsSobolevWitness 1 2 Ω ζ Dζ → IsTraceOn 2 Ω ζ Dζ g →
      R.lσ t (pkg_z h ζ) = (∫ x in Ω, (-(M.n (R.rφ.f t x) * ∑ i,
            (M.D * R.rσ.D (Pi.single i 1) t x - χ * R.rφ.D (Pi.single i 1) t x) *
              Dζ (Pi.single i 1) x) -
          M.S (R.rφ.f t x) (R.rμ.f t x) (R.rσ.f t x) * ζ x +
          R.rσ.f t x * ∑ i, (R.rv i).f t x * Dζ (Pi.single i 1) x)) +
        ∫ x, b * (M.σInfty t x - R.tr t x) * g x ∂(surfaceMeasure Ω) := by
  filter_upwards [R.st, R.rφ.af, R.rμ.af, R.rσ.af, R.rσ.d1, R.rφ.d1, (R.rv 0).af, (R.rv 1).af,
    R.atr] with t ht a1 a2 a3 a4 a4' a5 a6 a7 ζ Dζ g hζ hg
  obtain ⟨z, z1, z2, -, z3⟩ := of_wit hΩ h hζ
  rw [pkg_z_eq h z1, ht.r6, Fsig]
  rw [ht.r4] at a5 a6
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [a1, a2, a3, a4 0, a4 1, a4' 0, a4' 1, a5, a6, z1, z2 0, z2 1] with x
      c1 c2 c3 c4 c5 c4' c5' c6 c7 c8 c9 c10
    simp only [Fin.sum_univ_two, c1, c2, c3, c4, c5, c4', c5', c6, c7, c8, c9, c10]
  · refine integral_congr_ae ?_
    filter_upwards [a7, z3 g hg] with x c1 c2
    simp only [c1, c2]

private theorem pkg_eq_μ [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω)
    (hS : WSol h G M K χ b T C₀ φ μ σ p v) (R : pkg_R h M χ b T φ μ σ p v) :
    ∀ᵐ t ∂(tm T), ∀ (ζ : E 2 → ℝ) (Dζ : (Fin 2 → ℕ) → E 2 → ℝ), IsSobolevWitness 1 2 Ω ζ Dζ →
      ∫ x in Ω, R.rμ.f t x * ζ x = ∫ x in Ω, (M.A * deriv M.Ψ (R.rφ.f t x) * ζ x +
        M.B * (∑ i, R.rφ.D (Pi.single i 1) t x * Dζ (Pi.single i 1) x) -
          χ * R.rσ.f t x * ζ x) := by
  filter_upwards [hS.eq_μ, R.rφ.af, R.rμ.af, R.rσ.af, R.rφ.d1] with t ht a1 a2 a3 a4 ζ Dζ hζ
  obtain ⟨z, z1, z2, -, -⟩ := of_wit hΩ h hζ
  have h1 := ht z
  rw [inner_toFun a2.symm z1] at h1
  rw [h1, Fmu]
  refine integral_congr_ae ?_
  filter_upwards [a1, a3, a4 0, a4 1, z1, z2 0, z2 1] with x c1 c2 c3 c4 c5 c6 c7
  simp only [Fin.sum_univ_two, c1, c2, c3, c4, c5, c6, c7]

private theorem pkg_eq_p [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω)
    (hS : WSol h G M K χ b T C₀ φ μ σ p v) (R : pkg_R h M χ b T φ μ σ p v) :
    ∀ᵐ t ∂(tm T), ∀ (ζ : E 2 → ℝ) (Dζ : (Fin 2 → ℕ) → E 2 → ℝ), IsSobolevWitness 1 2 Ω ζ Dζ →
      ∫ x in Ω, ∑ i, R.rp.D (Pi.single i 1) t x * Dζ (Pi.single i 1) x =
        ∫ x in Ω, (1 / K * M.Γv t x * ζ x + (R.rμ.f t x + χ * R.rσ.f t x) *
          ∑ i, R.rφ.D (Pi.single i 1) t x * Dζ (Pi.single i 1) x) := by
  filter_upwards [hS.darcy, R.rp.d1, R.rφ.d1, R.rμ.af, R.rσ.af] with t ht a1 a2 a3 a4 ζ Dζ hζ
  obtain ⟨z, z1, z2, -, -⟩ := of_wit hΩ h hζ
  have h1 := ht.2.2.1 z
  have h2 : ∑ i, ⟪h.G i (p t), h.G i z⟫ = ∫ x in Ω, ∑ i, h.G i (p t) x * h.G i z x := by
    have h4 : ∀ i, Integrable (fun x => h.G i (p t) x * h.G i z x) (volume.restrict Ω) :=
      fun i => (Lp.memLp (h.G i (p t))).integrable_mul (Lp.memLp (h.G i z))
    rw [integral_finsetSum _ fun i _ => h4 i]
    exact Finset.sum_congr rfl fun i _ => inner_toFun (ae_eq_refl _) (ae_eq_refl _)
  have h3 : ∫ x in Ω, ∑ i, R.rp.D (Pi.single i 1) t x * Dζ (Pi.single i 1) x =
      ∫ x in Ω, ∑ i, h.G i (p t) x * h.G i z x := by
    refine integral_congr_ae ?_
    filter_upwards [a1 0, a1 1, z2 0, z2 1] with x c1 c2 c3 c4
    simp only [Fin.sum_univ_two, c1, c2, c3, c4]
  rw [h3, ← h2, h1]
  refine integral_congr_ae ?_
  filter_upwards [a2 0, a2 1, a3, a4, z1, z2 0, z2 1] with x c1 c2 c3 c4 c5 c6 c7
  simp only [Fin.sum_univ_two, c1, c2, c3, c4, c5, c6, c7]

private theorem pkg_eq_v (hS : WSol h G M K χ b T C₀ φ μ σ p v) (R : pkg_R h M χ b T φ μ σ p v) :
    ∀ᵐ t ∂(tm T), ∀ w : Fin 2 → E 2 → ℝ, (∀ i, MemLp (w i) 2 (volume.restrict Ω)) →
      ∫ x in Ω, ∑ i, (R.rv i).f t x * w i x =
        ∫ x in Ω, ∑ i, -(K * (R.rp.D (Pi.single i 1) t x -
          (R.rμ.f t x + χ * R.rσ.f t x) * R.rφ.D (Pi.single i 1) t x)) * w i x := by
  filter_upwards [hS.darcy, R.st, R.rp.d1, R.rφ.d1, R.rμ.af, R.rσ.af, (R.rv 0).af,
    (R.rv 1).af] with t ht hst a1 a2 a3 a4 a5 a6 w _
  rw [hst.r4] at a5 a6
  refine integral_congr_ae ?_
  filter_upwards [ht.2.2.2 0, ht.2.2.2 1, a1 0, a1 1, a2 0, a2 1, a3, a4, a5, a6] with x
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  simp only [Fin.sum_univ_two, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]

end

set_option maxHeartbeats 1000000 in
-- one term with all the fields of the solution
private theorem pkg_final [CompleteSpace V] (hΩ : IsBoundedC3Domain Ω) {h : H1 Ω V} {G : Eig h.J}
    {M : Model 2} {T : ℝ} (hM : DataAssumptions M Ω T) {C₀ K χ b L w r k q ε c D Dt : ℝ}
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hK : 0 < K) {φ μ σ p : ℝ → V} {v : ℝ → Fin 2 → L2 Ω}
    {R : pkg_R h M χ b T φ μ σ p v} (H : pkg_Cx h G M K χ b T C₀ L w r k q ε c D Dt B R) :
    ∃ S : RegularWeakSolution M K χ b Ω T (ENNReal.ofReal w) 2 (ENNReal.ofReal r)
      (ENNReal.ofReal k) (ENNReal.ofReal q) R.rφ.f R.rμ.f R.rσ.f R.rp.f (fun i => (R.rv i).f),
      S.normSum ≤ 18 * pkg_X Dt B := by
  obtain ⟨hv, -, -, -⟩ := finite_measures hΩ
  have hS := H.hS
  have b0 := H.bd
  have hX : pkg_X Dt B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hB⟩))
  have hKX : ENNReal.ofReal √K * pkg_X Dt B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX
  have hN : Integrable (fun t => D * pkg_Y M K μ σ v t ^ 2) (tm T) :=
    (show MemLp _ 2 (tm T) from (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (H.hYB.trans_lt hB.lt_top)).integrable_sq.const_mul D
  have hpow : ∀ {t x e : ℝ}, x ≤ D * pkg_Y M K μ σ v t ^ e → 1 ≤ e → e * r ≤ 2 ∨ e * w ≤ 2 →
      x ≤ D * pkg_Y M K μ σ v t ^ 2 := fun {t x e} h1 h2 h3 => by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ H.hD)
    rw [← Real.rpow_two]
    refine Real.rpow_le_rpow_of_exponent_le (H.hY1 t) ?_
    rcases h3 with h3 | h3 <;> nlinarith [H.hr, H.hw]
  have w1 : ∀ {u : ℝ → V} {g k} (R' : pkg_Rp h T u g k), ∀ᵐ t ∂(tm T),
      IsSobolevWitness 1 2 Ω (R'.f t) (fun α => R'.D α t) ∧
        IsSobolevWitness 0 2 Ω (R'.f t) (fun α => R'.D α t) := fun R' => by
    filter_upwards [R'.af, R'.aD] with t a1 a2 using wit_one hΩ h _ _ _ _ _ a1 a2
  have n1 : bochnerSobolevNorm 1 2 ⊤ Ω T R.rφ.D ≤ pkg_X Dt B := pkg_wtop H R.rφ
    (R.rφ.aD.mono fun t ha => (H.Hw _ _ _ _ ha).2.1) (b0.mono fun t ht => ht.1)
  have n2 : bochnerSobolevNorm 3 2 2 Ω T R.rφ.D ≤ pkg_X Dt B := by
    simpa using pkg_wt H R.rφ (κ := 1) (s := 2) (e := 1) zero_le_one one_le_two (by norm_num)
      (R.rφ.aD.mono fun t ha => (H.Hw _ _ _ _ ha).2.2.2) (by
        filter_upwards [b0] with t ⟨a1, _, _, _, _, a6, a7, _⟩
        simp only [Fin.sum_univ_two, Real.rpow_one, one_mul]
        linarith [pkg_one H t a1, a6 0, a6 1, a7 0 0, a7 0 1, a7 1 0, a7 1 1, H.hY1 t])
  have n4 := pkg_dl H hΩ H.hw H.sw hS.Fφ_int (R.st.mono fun t ht => ht.r5)
    (b0.mono fun t ⟨_, _, _, _, _, _, _, _, _, _, a, _⟩ => a)
  have n5 : bochnerSobolevNorm 0 2 ⊤ Ω T R.rσ.D ≤ pkg_X Dt B := pkg_wtop H R.rσ
    (R.rσ.aD.mono fun t ha => (H.Hw _ _ _ _ ha).1) (b0.mono fun t ht => ht.2.1)
  have n7 := pkg_dl H hΩ H.hr H.sr hS.Fσ_int (R.st.mono fun t ht => ht.r6)
    (b0.mono fun t ⟨_, _, _, _, _, _, _, _, _, _, _, a, _⟩ => a)
  have n89 : ∀ {u : ℝ → V} {g k} (R' : pkg_Rp h T u g k),
      (∀ᵐ t ∂(tm T), ‖u t‖ ≤ pkg_Y M K μ σ v t) →
        bochnerSobolevNorm 1 2 2 Ω T R'.D ≤ pkg_X Dt B := fun R' hu => by
    simpa using pkg_wt H R' (κ := 1) (s := 2) (e := 1) zero_le_one one_le_two (by norm_num)
      (R'.aD.mono fun t ha => (H.Hw _ _ _ _ ha).2.1) (by
        filter_upwards [hu] with t ht
        rw [Real.rpow_one, one_mul]
        linarith [mul_nonneg H.hD (zero_le_one.trans (H.hY1 t))])
  have hY0 : ∀ (t e : ℝ), 0 ≤ D * pkg_Y M K μ σ v t ^ e := fun t e =>
    mul_nonneg H.hD (Real.rpow_nonneg (zero_le_one.trans (H.hY1 t)) e)
  have hY2 : ∀ (t e : ℝ), 0 ≤ pkg_Y M K μ σ v t ^ e := fun t e =>
    Real.rpow_nonneg (zero_le_one.trans (H.hY1 t)) e
  have n11 : bochnerSobolevNorm 1 2 (ENNReal.ofReal k) Ω T R.rp.D ≤ pkg_X Dt B := by
    simpa using pkg_wt H R.rp (κ := 1) zero_le_one H.hk H.sk
      (R.rp.aD.mono fun t ha => (H.Hw _ _ _ _ ha).2.1) (by
        filter_upwards [b0] with t ⟨_, _, _, _, _, _, _, a, _⟩
        linarith [hY0 t (1 + ε), hY2 t (1 + ε)])
  have n12 : bochnerSobolevNorm 2 2 (ENNReal.ofReal q) Ω T R.rp.D ≤ pkg_X Dt B := by
    simpa using pkg_wt H R.rp (κ := 1) zero_le_one H.hq H.sq
      (R.rp.aD.mono fun t ha => (H.Hw _ _ _ _ ha).2.2.1) (by
        filter_upwards [b0] with t ⟨_, _, _, _, _, _, _, a, a', _⟩
        have h3 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (H.hY1 t)
          (by linarith : 1 + ε ≤ 3 / 2 + ε)) H.hD
        rw [Fin.sum_univ_two]
        linarith [a' 0, a' 1, hY0 t (3 / 2 + ε), hY2 t (3 / 2 + ε)])
  have n14 : ∀ i, bochnerSobolevNorm 1 2 (ENNReal.ofReal q) Ω T (R.rv i).D ≤
      ENNReal.ofReal √K * pkg_X Dt B := fun i => by
    refine pkg_wt H (R.rv i) (Real.sqrt_nonneg _) H.hq H.sq
      ((R.rv i).aD.mono fun t ha => (H.Hw _ _ _ _ ha).2.1) ?_
    filter_upwards [b0] with t ⟨_, _, _, _, _, _, _, _, _, a, _⟩
    exact (a i).trans (mul_le_mul_of_nonneg_left
      (by linarith [hY0 t (3 / 2 + ε), hY2 t (3 / 2 + ε)]) (Real.sqrt_nonneg _))
  refine ⟨{
    Dφ := R.rφ.D
    Dμ := R.rμ.D
    Dσ := R.rσ.D
    Dp := R.rp.D
    trσ := R.tr
    φt := fun t ζ => R.lφ t (pkg_z h ζ)
    σt := fun t ζ => R.lσ t (pkg_z h ζ)
    φ_linfty_h1 := pkg_boch R.rφ 1 ((w1 R.rφ).mono fun t ht => ht.1) n1 hX
    φ_l2_h3 := pkg_boch R.rφ 3 (by
      filter_upwards [R.rφ.af, R.rφ.aD, R.st] with t a1 a2 hst
      exact wit_three hΩ h _ _ _ hst.r1 hst.r2 _ _ a1 a2) n2 hX
    φ_time := pkg_tder hΩ h G hM.2.2.2.2.2.2.choose_spec.1 R.rφ.mf R.rφ.af
      (Integrable.of_bound (h.J.continuous.comp_aestronglyMeasurable hS.φ_meas) D
        (b0.mono fun t ht => (pkg_J_le h _).trans ht.1))
      (F := fun t ζ => Fphi h M (φ t) (μ t) (σ t) (v t) ζ) (R.st.mono fun t ht => ht.r5)
      hS.Fφ_int hN (b0.mono fun t ⟨_, _, _, _, _, _, _, _, _, _, a, _⟩ =>
        hpow a (by linarith [H.hε]) (Or.inr H.sw)) hS.eq_φ n4 hX
    σ_linfty_l2 := pkg_boch R.rσ 0 ((w1 R.rσ).mono fun t ht => ht.2) n5 hX
    σ_l2_h1 := pkg_boch R.rσ 1 ((w1 R.rσ).mono fun t ht => ht.1)
      (n89 R.rσ (b0.mono fun t ht => ht.2.2.2.1)) hX
    σ_time := pkg_tder hΩ h G hM.2.2.2.2.2.1 R.rσ.mf R.rσ.af
      (h.J.integrable_comp (hS.σ_mem.integrable one_le_two))
      (F := fun t ζ => Fsig h M χ b (φ t) (μ t) (σ t) (v t) (M.σInfty t) ζ)
      (R.st.mono fun t ht => ht.r6) hS.Fσ_int hN
      (b0.mono fun t ⟨_, _, _, _, _, _, _, _, _, _, _, a, _⟩ =>
        hpow a (by linarith [H.hε]) (Or.inl H.sr)) hS.eq_σ n7 hX
    trσ_measurable := R.mtr
    σ_trace := by
      filter_upwards [R.rσ.af, R.rσ.d1, R.atr] with t a1 a2 a3 using trace_of h (σ t) a1 a2 a3
    μ_l2_h1 := pkg_boch R.rμ 1 ((w1 R.rμ).mono fun t ht => ht.1)
      (n89 R.rμ (b0.mono fun t ht => ht.2.2.1)) hX
    p_h1 := pkg_boch R.rp 1 ((w1 R.rp).mono fun t ht => ht.1) n11 hX
    p_mean := by
      filter_upwards [hS.darcy, R.rp.af] with t ht a1 using (integral_congr_ae a1).trans ht.2.1
    v_l2 := fun i => ⟨(R.rv i).mf.aestronglyMeasurable, (pkg_n13 H i).trans_lt hKX.lt_top⟩
    eq_φ := pkg_eq_φ hΩ R
    eq_μ := pkg_eq_μ hΩ hS R
    eq_σ := pkg_eq_σ hΩ R
    eq_p := pkg_eq_p hΩ hS R
    eq_v := pkg_eq_v hS R
    Dv := fun i => (R.rv i).D
    p_h2 := pkg_boch R.rp 2 (by
      filter_upwards [R.rp.af, R.rp.aD, R.st] with t a1 a2 hst
      exact wit_two hΩ h _ _ _ hst.r3 _ _ a1 a2) n12 hX
    v_h1 := fun i => pkg_boch (R.rv i) 1 ((w1 (R.rv i)).mono fun t ht => ht.1) (n14 i) hKX },
    ?_⟩
  have e : 18 * pkg_X Dt B = pkg_X Dt B + pkg_X Dt B + pkg_X Dt B + pkg_X Dt B + pkg_X Dt B +
      pkg_X Dt B + pkg_X Dt B + pkg_X Dt B + pkg_X Dt B + pkg_X Dt B + pkg_X Dt B + pkg_X Dt B +
      (pkg_X Dt B + pkg_X Dt B + (pkg_X Dt B + pkg_X Dt B) + pkg_X Dt B + pkg_X Dt B) := by ring
  rw [e]
  unfold RegularWeakSolution.normSum
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add n1 n2)
    (pkg_du H hΩ R.rφ H.hw H.hw2 (b0.mono fun t ht => (pkg_J_le h _).trans ht.1))) n4) n5)
    (pkg_du H hΩ R.rσ H.hr H.hr2 (b0.mono fun t ht => ht.2.1))) n7)
    (n89 R.rσ (b0.mono fun t ht => ht.2.2.2.1))) (n89 R.rμ (b0.mono fun t ht => ht.2.2.1)))
    (pkg_n10 H)) n11) n12) (pkg_unscale hK ?_)
  rw [mul_add, mul_add, mul_add, mul_add, Fin.sum_univ_two, Fin.sum_univ_two]
  exact add_le_add (add_le_add (add_le_add (add_le_add (pkg_n13 H 0) (pkg_n13 H 1))
    (add_le_add (n14 0) (n14 1))) (pkg_dc H hΩ H.hw H.sw R.rφ (R.st.mono fun t ht => ht.r7)
      (b0.mono fun t ⟨_, _, _, _, _, _, _, _, _, _, _, _, a, _⟩ => a)))
    (pkg_dc H hΩ H.hr H.sr R.rσ (R.st.mono fun t ht => ht.r8)
      (b0.mono fun t ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, a⟩ => a))

end

section

variable [CompleteSpace V]

/-- A weak solution with values in `H¹(Ω)` gives a regular weak solution, with bounds that depend
only on the constant of the energy bounds and on the exponents. -/
private theorem package (hΩ : IsBoundedC3Domain Ω) (h : H1 Ω V) (G : Eig h.J) (M : Model 2) {T : ℝ}
    (hT : 0 < T) (hM : DataAssumptions M Ω T) (χ₁ L C₀ : ℝ)
    (hc : CoefficientAssumptions M χ₁) :
    ∃ C : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞, (∀ k q r w, C k q r w ≠ ⊤) ∧
      ∀ K χ b, Par M χ₁ L K χ b → ∀ (φ μ σ p : ℝ → V) (v : ℝ → Fin 2 → L2 Ω),
        WSol h G M K χ b T C₀ φ μ σ p v →
        ∃ (φ' μ' σ' p' : ℝ → E 2 → ℝ) (v' : Fin 2 → ℝ → E 2 → ℝ),
          ∀ k q r w : ℝ, 1 ≤ k → k < 2 → 1 ≤ q → q < 4 / 3 → 1 < r → r < 8 / 7 →
            4 / 3 ≤ w → w < 2 →
            ∃ S : RegularWeakSolution M K χ b Ω T (ENNReal.ofReal w) 2 (ENNReal.ofReal r)
              (ENNReal.ofReal k) (ENNReal.ofReal q) φ' μ' σ' p' v', S.normSum ≤ C k q r w := by
  have _ := hT
  have key : ∀ k q r w : ℝ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (1 ≤ k ∧ k < 2 ∧ 1 ≤ q ∧ q < 4 / 3 ∧ 1 < r ∧
      r < 8 / 7 ∧ 4 / 3 ≤ w ∧ w < 2 → ∀ K χ b, Par M χ₁ L K χ b →
        ∀ (φ μ σ p : ℝ → V) (v : ℝ → Fin 2 → L2 Ω), WSol h G M K χ b T C₀ φ μ σ p v →
        ∀ R : pkg_R h M χ b T φ μ σ p v,
          ∃ S : RegularWeakSolution M K χ b Ω T (ENNReal.ofReal w) 2 (ENNReal.ofReal r)
            (ENNReal.ofReal k) (ENNReal.ofReal q) R.rφ.f R.rμ.f R.rσ.f R.rp.f
            (fun i => (R.rv i).f), S.normSum ≤ C) := by
    intro k q r w
    by_cases H : 1 ≤ k ∧ k < 2 ∧ 1 ≤ q ∧ q < 4 / 3 ∧ 1 < r ∧ r < 8 / 7 ∧ 4 / 3 ≤ w ∧ w < 2
    · obtain ⟨hk, hk2, hq, hq2, hr, hr2, hw, hw2⟩ := id H
      obtain ⟨ε, c, D, Dt, B, hB, HX⟩ :=
        pkg_cx hΩ h G M hM χ₁ L C₀ hc hk hk2 hq hq2 hr hr2 hw hw2
      refine ⟨18 * pkg_X Dt B, ?_, fun _ K χ b hP φ μ σ p v hS R =>
        pkg_final hΩ hM hB hP.K_pos (HX K χ b hP φ μ σ p v hS R)⟩
      simp [pkg_X, ENNReal.mul_eq_top, hB]
    · exact ⟨0, ENNReal.zero_ne_top, fun h => absurd h H⟩
  choose C hC HC using key
  refine ⟨C, hC, fun K χ b hP φ μ σ p v hS => ?_⟩
  obtain ⟨R⟩ := pkg_R_exists hΩ h G M hM hc hP hS
  exact ⟨R.rφ.f, R.rμ.f, R.rσ.f, R.rp.f, fun i => (R.rv i).f, fun k q r w h1 h2 h3 h4 h5 h6 h7
    h8 => HC k q r w ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ K χ b hP φ μ σ p v hS R⟩

end

/-! ### The theorem -/

section

variable {Ω : Set (E 2)}

/-- Regular weak solutions with bounds that are uniform in the admissible parameters. -/
private theorem main_uniform (hΩ : IsBoundedC3Domain Ω) {T : ℝ} (hT : 0 < T) (M : Model 2)
    (hM : DataAssumptions M Ω T) (χ₁ L : ℝ) (hc : CoefficientAssumptions M χ₁) :
    ∃ C : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞, (∀ k q r w, C k q r w ≠ ⊤) ∧
      ∀ K χ b, Par M χ₁ L K χ b →
        ∃ (φ μ σ p : ℝ → E 2 → ℝ) (v : Fin 2 → ℝ → E 2 → ℝ),
          ∀ k q r w : ℝ, 1 ≤ k → k < 2 → 1 ≤ q → q < 4 / 3 → 1 < r → r < 8 / 7 →
            4 / 3 ≤ w → w < 2 →
            ∃ S : RegularWeakSolution M K χ b Ω T (ENNReal.ofReal w) 2 (ENNReal.ofReal r)
              (ENNReal.ofReal k) (ENNReal.ofReal q) φ μ σ p v, S.normSum ≤ C k q r w := by
  obtain ⟨V, _, _, _, ⟨h⟩⟩ := exists_H1 hΩ
  have hfin := finite_measures hΩ
  have : IsFiniteMeasure (volume.restrict Ω) := hfin.1
  have : TopologicalSpace.SeparableSpace (L2 Ω) :=
    NeumannToolkit.sep_Lp _
  obtain ⟨G⟩ := exists_eig h.J h.compact h.denseRange h.inj
  obtain ⟨D₀, hD₀⟩ := hM.2.2.2.2.2.2
  obtain ⟨φ₀, hφ₀, -⟩ := of_wit hΩ h hD₀
  obtain ⟨C₀, -, hgal⟩ := galerkin hΩ h G M hT hM φ₀ hφ₀ χ₁ L hc
  obtain ⟨C, hC, hpk⟩ := package hΩ h G M hT hM χ₁ L C₀ hc
  refine ⟨C, hC, fun K χ b hP => ?_⟩
  obtain ⟨φ, μ, σ, p, v, hS⟩ := limit_exists hΩ h G M hT hM φ₀ hφ₀ χ₁ L C₀ K χ b hc hP
    (hgal K χ b hP)
  exact hpk K χ b hP φ μ σ p v hS

/-- **Global weak solutions of the Cahn–Hilliard–Darcy tumour model in two dimensions** (Garcke
and Lam, Theorem 2.2). Let `Ω ⊆ ℝ²` be a bounded domain with `C³` boundary
(`IsBoundedC3Domain Ω`), let `T > 0`, and let the data `M` satisfy Assumption 2.1 (A4) and (A6)
on `Ω` and `(0, T)` (`DataAssumptions M Ω T`). Call exponents admissible when `1 ≤ k < 2`,
`1 ≤ q < 4/3`, `1 < r < 8/7` and `4/3 ≤ w < 2`. Then:

1. for every `K > 0`, `b > 0` and `χ` with `CoefficientAssumptions M χ` there is one quintuple
   `(φ, μ, σ, v, p)` that, for all admissible `k, q, r, w`, is a `RegularWeakSolution` with
   `sφ = w`, `ℓ = 2`, `sσ = r`, `kp = k` and `q`: it solves the weak formulation of
   Definition 2.1 with the nutrient equation tested against `H¹`, with
   `φ ∈ W^{1,w}(0, T; (H¹)*)`, `σ ∈ W^{1,r}(0, T; (H¹)*)`,
   `p ∈ L^k(0, T; H¹ ∩ L²₀) ∩ L^q(0, T; H²)` and `v ∈ L^q(0, T; H¹)`, and attains
   `φ(0) = φ₀` and `σ(0) = σ₀` as in Definition 2.1;
2. (the analogue of the estimate (2.14)) for all admissible `k, q, r, w`, every `χ₁ ≤ 1` with
   `CoefficientAssumptions M χ₁` and every `K > 0` there is a finite constant `C` such that for
   all `b ∈ (0, 1]` and `χ ∈ (0, χ₁]` there is such a solution with `normSum ≤ C`;
3. if `Γ_v = 0`, then for all admissible `k, q, r, w` and every `χ₁ ≤ 1` with
   `CoefficientAssumptions M χ₁` there is a finite constant `C` such that for all
   `K, b ∈ (0, 1]` and `χ ∈ (0, χ₁]` there is such a solution with `normSum ≤ C`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Theorem 2.2 and Section 7 (Lemma 7.1 and
the estimates that follow it). -/
public theorem exists_weakSolution_two (Ω : Set (E 2)) (hΩ : IsBoundedC3Domain Ω)
    (T : ℝ) (hT : 0 < T) (M : Model 2) (hM : DataAssumptions M Ω T) :
    (∀ K χ b : ℝ, 0 < K → 0 < b → CoefficientAssumptions M χ →
      ∃ (φ μ σ p : ℝ → E 2 → ℝ) (v : Fin 2 → ℝ → E 2 → ℝ),
        ∀ k q r w : ℝ, 1 ≤ k → k < 2 → 1 ≤ q → q < 4 / 3 → 1 < r → r < 8 / 7 →
          4 / 3 ≤ w → w < 2 →
          Nonempty (RegularWeakSolution M K χ b Ω T (ENNReal.ofReal w) 2 (ENNReal.ofReal r)
            (ENNReal.ofReal k) (ENNReal.ofReal q) φ μ σ p v)) ∧
    (∀ k q r w : ℝ, 1 ≤ k → k < 2 → 1 ≤ q → q < 4 / 3 → 1 < r → r < 8 / 7 →
      4 / 3 ≤ w → w < 2 →
      ∀ χ₁ : ℝ, χ₁ ≤ 1 → CoefficientAssumptions M χ₁ → ∀ K : ℝ, 0 < K →
        ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ b χ : ℝ, 0 < b → b ≤ 1 → 0 < χ → χ ≤ χ₁ →
          ∃ (φ μ σ p : ℝ → E 2 → ℝ) (v : Fin 2 → ℝ → E 2 → ℝ)
            (S : RegularWeakSolution M K χ b Ω T (ENNReal.ofReal w) 2 (ENNReal.ofReal r)
              (ENNReal.ofReal k) (ENNReal.ofReal q) φ μ σ p v),
            S.normSum ≤ C) ∧
    ((∀ t x, M.Γv t x = 0) →
      ∀ k q r w : ℝ, 1 ≤ k → k < 2 → 1 ≤ q → q < 4 / 3 → 1 < r → r < 8 / 7 →
        4 / 3 ≤ w → w < 2 →
        ∀ χ₁ : ℝ, χ₁ ≤ 1 → CoefficientAssumptions M χ₁ →
          ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ K b χ : ℝ, 0 < K → K ≤ 1 → 0 < b → b ≤ 1 → 0 < χ →
            χ ≤ χ₁ →
            ∃ (φ μ σ p : ℝ → E 2 → ℝ) (v : Fin 2 → ℝ → E 2 → ℝ)
              (S : RegularWeakSolution M K χ b Ω T (ENNReal.ofReal w) 2 (ENNReal.ofReal r)
                (ENNReal.ofReal k) (ENNReal.ofReal q) φ μ σ p v),
              S.normSum ≤ C) := by
  refine ⟨fun K χ b hK hb hc => ?_, fun k q r w hk hk' hq hq' hr hr' hw hw' χ₁ _ hc K hK => ?_,
    fun hΓ k q r w hk hk' hq hq' hr hr' hw hw' χ₁ _ hc => ?_⟩
  · obtain ⟨C, -, h⟩ := main_uniform hΩ hT M hM χ (max b (max K (1 / K))) hc
    obtain ⟨φ, μ, σ, p, v, h⟩ := h K χ b ⟨hc.2.2.2.1, le_rfl, hb, le_max_left _ _, hK,
      (le_max_left _ _).trans (le_max_right _ _),
      Or.inr ((le_max_right _ _).trans (le_max_right _ _))⟩
    refine ⟨φ, μ, σ, p, v, fun k q r w hk hk' hq hq' hr hr' hw hw' => ?_⟩
    exact ⟨(h k q r w hk hk' hq hq' hr hr' hw hw').choose⟩
  · obtain ⟨C, hC, h⟩ := main_uniform hΩ hT M hM χ₁ (max 1 (max K (1 / K))) hc
    refine ⟨C k q r w, hC k q r w, fun b χ hb hb' hχ hχ' => ?_⟩
    obtain ⟨φ, μ, σ, p, v, h⟩ := h K χ b ⟨hχ, hχ', hb, hb'.trans (le_max_left _ _), hK,
      (le_max_left _ _).trans (le_max_right _ _),
      Or.inr ((le_max_right _ _).trans (le_max_right _ _))⟩
    obtain ⟨S, hS⟩ := h k q r w hk hk' hq hq' hr hr' hw hw'
    exact ⟨φ, μ, σ, p, v, S, hS⟩
  · obtain ⟨C, hC, h⟩ := main_uniform hΩ hT M hM χ₁ 1 hc
    refine ⟨C k q r w, hC k q r w, fun K b χ hK hK' hb hb' hχ hχ' => ?_⟩
    obtain ⟨φ, μ, σ, p, v, h⟩ := h K χ b ⟨hχ, hχ', hb, hb', hK, hK', Or.inl hΓ⟩
    obtain ⟨S, hS⟩ := h k q r w hk hk' hq hq' hr hr' hw hw'
    exact ⟨φ, μ, σ, p, v, S, hS⟩

end

end WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted
