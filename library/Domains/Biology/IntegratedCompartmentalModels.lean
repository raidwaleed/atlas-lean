/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining
import MathlibExt.Analysis.ODE.Duhamel
import MathlibExt.Analysis.ODE.LinearizedStability

/-!
# Integrated form of compartmental epidemic models

The definitions give the response `Ψ(x) = N (1 - exp (-x))`, the infectivity kernel
`A(τ) = U exp (τ Σ) V`, the integrated and standard compartment states, the renewal equation, the
closed integrated ODE and the boundary condition in the infinite past.

`integrated_compartmental_models` relates them for a compartment matrix whose complex spectrum
lies in the open left half-plane. A continuous history that tends to zero in the infinite past and
satisfies renewal yields a solution of the integrated ODE. A solution of that ODE on all real times
whose homogeneous part vanishes in the infinite past satisfies renewal, with integrals read as
limits. The Kermack–McKendrick system with force of infection `F` and susceptibles `S` satisfies
both, with cumulative force `w(t) = ∫_{-∞}^t F`.

The proof uses the exponential decay of a Hurwitz semigroup. The convolution of the semigroup with a
continuous input that is bounded in the past solves the inhomogeneous linear equation, and a
solution of the homogeneous equation that tends to zero in the infinite past is zero. The proof
does not use the positivity of the population size or the nonnegativity of the infectivity kernel,
which the statement keeps because they belong to the model.

Source: O. Diekmann and H. Inaba, "A systematic procedure for incorporating separable static
heterogeneity into compartmental epidemic models", Journal of Mathematical Biology (2023),
Sections 2–4, https://doi.org/10.1007/s00285-023-01865-0.
-/

@[expose] public section

namespace WantedExt.Biology.IntegratedCompartmentalModelsWanted

open MeasureTheory Filter
open scoped Topology

/-- For real $N$ (the population size) and $x$, the response is $\Psi(x) = N(1 - e^{-x})$: the
cumulative incidence as a function of the cumulative force of infection $x$. -/
noncomputable def response (N x : ℝ) : ℝ := N * (1 - Real.exp (-x))

/-- The infectivity kernel $A(\tau) = U e^{\tau\Sigma} V$ of the finite-dimensional realization
given by a linear functional $U$ on $\mathbb R^n$ (a row vector), a linear map $\Sigma$ of
$\mathbb R^n$ and a vector $V \in \mathbb R^n$ (a column vector), at a real time $\tau$. -/
noncomputable def infectionKernel {n : ℕ}
    (U : (Fin n → ℝ) →L[ℝ] ℝ)
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (V : Fin n → ℝ) (τ : ℝ) : ℝ :=
  U ((NormedSpace.exp (τ • sigma)) V)

/-- The integrated compartment state of a cumulative infection history $w$ is
$Q(t) = \int_0^\infty \Psi(w(t-\tau))\, e^{\tau\Sigma} V\, d\tau$, where $\Psi(x) = N(1 - e^{-x})$
for a real $N$, $\Sigma$ is a linear map of $\mathbb R^n$ and $V \in \mathbb R^n$ (the integral is
taken to be $0$ when the integrand is not integrable). -/
noncomputable def integratedState {n : ℕ} (N : ℝ)
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (V : Fin n → ℝ)
    (w : ℝ → ℝ) (t : ℝ) : Fin n → ℝ :=
  ∫ τ in Set.Ici (0 : ℝ), response N (w (t - τ)) • (NormedSpace.exp (τ • sigma)) V

/-- The standard compartment state of an incidence history $FS$, with force of infection $F$ and
susceptibles $S$, is $Y(t) = \int_0^\infty F(t-\tau) S(t-\tau)\, e^{\tau\Sigma} V\, d\tau$, where
$\Sigma$ is a linear map of $\mathbb R^n$ and $V \in \mathbb R^n$ (the integral is taken to be $0$
when the integrand is not integrable). -/
noncomputable def standardState {n : ℕ}
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (V : Fin n → ℝ)
    (F S : ℝ → ℝ) (t : ℝ) : Fin n → ℝ :=
  ∫ τ in Set.Ici (0 : ℝ), (F (t - τ) * S (t - τ)) •
    (NormedSpace.exp (τ • sigma)) V

/-- The cumulative force of infection $w$ solves the renewal equation when
$w(t) = \int_0^\infty A(\tau)\, \Psi(w(t-\tau))\, d\tau$ for every real $t$, with kernel
$A(\tau) = U e^{\tau\Sigma} V$, for a linear functional $U$ on $\mathbb R^n$, a linear map $\Sigma$
of $\mathbb R^n$ and a vector $V \in \mathbb R^n$, and $\Psi(x) = N(1 - e^{-x})$ for a real $N$. -/
def RenewalEquation {n : ℕ} (N : ℝ) (U : (Fin n → ℝ) →L[ℝ] ℝ)
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (V : Fin n → ℝ)
    (w : ℝ → ℝ) : Prop :=
  ∀ t, w t = ∫ τ in Set.Ici (0 : ℝ),
    infectionKernel U sigma V τ * response N (w (t - τ))

/-- The closed integrated compartmental ODE on all real times: $Q : \mathbb R \to \mathbb R^n$ is
differentiable at every real $t$ with $\dot Q(t) = \Sigma Q(t) + \Psi(UQ(t))\, V$, where $U$ is a
linear functional on $\mathbb R^n$, $\Sigma$ a linear map of $\mathbb R^n$, $V \in \mathbb R^n$ and
$\Psi(x) = N(1 - e^{-x})$ for a real $N$. -/
def IntegratedODE {n : ℕ} (N : ℝ) (U : (Fin n → ℝ) →L[ℝ] ℝ)
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (V : Fin n → ℝ)
    (Q : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ t, HasDerivAt Q (sigma (Q t) + response N (U (Q t)) • V) t

/-- Vanishing homogeneous contribution from the infinite past, for $Q : \mathbb R \to \mathbb R^n$
and a linear map $\Sigma$ of $\mathbb R^n$: for every real $t$, $e^{(t-s)\Sigma} Q(s) \to 0$ as
$s \to -\infty$. -/
def PastBoundary {n : ℕ}
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (Q : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ t, Tendsto (fun s => (NormedSpace.exp ((t - s) • sigma)) (Q s)) atBot (𝓝 0)

section Semigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A continuous function with a limit at `-∞` is bounded on every half-line `(-∞, t]`. -/
private theorem exists_norm_le_of_tendsto_atBot {f : ℝ → E} (hf : Continuous f) {a : E}
    (ha : Tendsto f atBot (𝓝 a)) (t : ℝ) : ∃ C, ∀ s ≤ t, ‖f s‖ ≤ C := by
  obtain ⟨R, hR⟩ := eventually_atBot.1
    (ha.norm.eventually (gt_mem_nhds (lt_add_one ‖a‖)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := R) (b := t)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max (‖a‖ + 1) C, fun s hs => ?_⟩
  rcases le_total s R with h | h
  · exact (hR s h).le.trans (le_max_left _ _)
  · exact (hC s ⟨h, hs⟩).trans (le_max_right _ _)

/-- The semigroup generated by `A` decays exponentially with constant `M` and rate `c`. -/
private structure DecayBound (A : E →L[ℝ] E) (M c : ℝ) : Prop where
  pos : 0 < M
  rate_pos : 0 < c
  bound : ∀ τ : ℝ, 0 ≤ τ → ∀ v : E,
    ‖(NormedSpace.exp (τ • A)) v‖ ≤ M * Real.exp (-(c * τ)) * ‖v‖

/-- The convolution state `∫_0^∞ exp (τ A) b(t - τ) dτ` of an input `b`. -/
private noncomputable def memoryState (A : E →L[ℝ] E) (b : ℝ → E) (t : ℝ) : E :=
  ∫ τ in Set.Ici (0 : ℝ), (NormedSpace.exp (τ • A)) (b (t - τ))

variable {A : E →L[ℝ] E} {M c : ℝ}

private theorem integrableOn_memory_bound (hc : 0 < c) (C : ℝ) :
    IntegrableOn (fun τ : ℝ => M * Real.exp (-c * τ) * C) (Set.Ici 0) :=
  Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (((exp_neg_integrableOn_Ioi 0 hc).const_mul M).mul_const C)

private theorem norm_memory_le (hA : DecayBound A M c)
    {b : ℝ → E} {t C : ℝ} (hC : ∀ s ≤ t, ‖b s‖ ≤ C) :
    ∀ᵐ τ ∂volume.restrict (Set.Ici (0 : ℝ)),
      ‖(NormedSpace.exp (τ • A)) (b (t - τ))‖ ≤ M * Real.exp (-c * τ) * C := by
  refine (ae_restrict_mem measurableSet_Ici).mono fun τ hτ => ?_
  have hτ' : 0 ≤ τ := hτ
  have hM := hA.pos
  rw [neg_mul]
  exact (hA.bound τ hτ' _).trans (mul_le_mul_of_nonneg_left (hC _ (by linarith)) (by positivity))

private theorem norm_memoryState_le (hA : DecayBound A M c)
    {b : ℝ → E} {t C : ℝ} (hC : ∀ s ≤ t, ‖b s‖ ≤ C) :
    ‖memoryState A b t‖ ≤ M / c * C := by
  refine (norm_integral_le_of_norm_le (integrableOn_memory_bound hA.rate_pos C)
    (norm_memory_le hA hC)).trans_eq ?_
  rw [integral_Ici_eq_integral_Ioi, integral_mul_const, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.2 hA.rate_pos) 0]
  simp [div_eq_mul_inv]

/-- If the input tends to zero in the infinite past, so does its convolution state. -/
private theorem tendsto_memoryState (hA : DecayBound A M c) {b : ℝ → E}
    (hb : Tendsto b atBot (𝓝 0)) :
    Tendsto (memoryState A b) atBot (𝓝 0) := by
  have hM := hA.pos
  have hc := hA.rate_pos
  rw [Metric.tendsto_nhds] at hb ⊢
  simp only [dist_zero_right] at hb ⊢
  intro ε hε
  have hδ : 0 < ε / (2 * (M / c)) := by positivity
  obtain ⟨R, hR⟩ := eventually_atBot.1 (hb _ hδ)
  filter_upwards [eventually_le_atBot R] with t ht
  refine (norm_memoryState_le hA fun s hs => (hR s (hs.trans ht)).le).trans_lt ?_
  have hMc : M / c ≠ 0 := (div_pos hM hc).ne'
  have : M / c * (ε / (2 * (M / c))) = ε / 2 := by
    field_simp
  linarith

/-- If `Q` is bounded in the past, its homogeneous contribution from the infinite past
vanishes. -/
private theorem tendsto_exp_smul_apply_atBot (hA : DecayBound A M c)
    {Q : ℝ → E} {C : ℝ} (hC : ∀ s ≤ 0, ‖Q s‖ ≤ C) (t : ℝ) :
    Tendsto (fun s => (NormedSpace.exp ((t - s) • A)) (Q s)) atBot (𝓝 0) := by
  have hsub : Tendsto (fun s : ℝ => c * (t - s)) atBot atTop :=
    (tendsto_atTop_add_const_left atBot t tendsto_neg_atBot_atTop).const_mul_atTop hA.rate_pos
  have hbound : Tendsto (fun s : ℝ => M * Real.exp (-(c * (t - s))) * C) atBot (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hsub).const_mul M).mul_const C
  have hM := hA.pos
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_le_atBot 0, eventually_le_atBot t] with s hs hst
  exact (hA.bound _ (sub_nonneg.2 hst) _).trans
    (mul_le_mul_of_nonneg_left (hC s hs) (by positivity))

variable [CompleteSpace E]

/-- The integral over `(-∞, u]` of a continuous function that is integrable on every such
half-line has derivative the integrand. -/
private theorem hasDerivAt_pastIntegral {g : ℝ → E} (hg : Continuous g)
    (hint : ∀ t, IntegrableOn g (Set.Iic t)) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in Set.Iic u, g s) (g t) t :=
  ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const
    (∫ s in Set.Iic 0, g s)).congr_of_eventuallyEq <| Eventually.of_forall fun u =>
      sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic (hint 0) (hint u))

private theorem continuous_exp_smul (A : E →L[ℝ] E) :
    Continuous (fun τ : ℝ => NormedSpace.exp (τ • A)) :=
  (differentiable_exp_smul_const ℝ A).continuous

private theorem continuous_memoryIntegrand (A : E →L[ℝ] E) {b : ℝ → E} (hb : Continuous b)
    (t : ℝ) : Continuous (fun τ : ℝ => (NormedSpace.exp (τ • A)) (b (t - τ))) :=
  (continuous_exp_smul A).clm_apply (hb.comp (continuous_const.sub continuous_id))

private theorem exp_smul_apply_exp_smul_apply (A : E →L[ℝ] E) (r s : ℝ) (v : E) :
    (NormedSpace.exp (r • A)) ((NormedSpace.exp (s • A)) v) =
      (NormedSpace.exp ((r + s) • A)) v := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ (E →L[ℝ] E)
  rw [add_smul, NormedSpace.exp_add_of_commute
    (((Commute.refl A).smul_left r).smul_right s)]
  rfl

/-- For a solution `Q` of `Q' = A Q + b`, the truncated convolution of the input is
`Q(t) - exp (r A) Q(t - r)`. -/
private theorem intervalIntegral_memory (A : E →L[ℝ] E) {b : ℝ → E} (hb : Continuous b)
    {Q : ℝ → E} (hQ : ∀ t, HasDerivAt Q (A (Q t) + b t) t) (t r : ℝ) :
    ∫ τ in (0 : ℝ)..r, (NormedSpace.exp (τ • A)) (b (t - τ)) =
      Q t - (NormedSpace.exp (r • A)) (Q (t - r)) := by
  obtain ⟨x, -, hx, -, huniq⟩ :=
    MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants
      A b (t - r) (Q (t - r)) hb
  have ht := (congrFun (huniq Q rfl hQ) t).trans (hx t)
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := r)
    (fun s => (NormedSpace.exp ((t - s) • A)) (b s)) t
  simp only [sub_sub_cancel, sub_zero] at hsub ht
  rw [hsub, ht, add_sub_cancel_left]

/-- The convolution integrand is integrable when the input is continuous and bounded in the
past. -/
private theorem integrableOn_memory (hA : DecayBound A M c)
    {b : ℝ → E} (hb : Continuous b) {t C : ℝ} (hC : ∀ s ≤ t, ‖b s‖ ≤ C) :
    IntegrableOn (fun τ : ℝ => (NormedSpace.exp (τ • A)) (b (t - τ))) (Set.Ici 0) :=
  Integrable.mono' (integrableOn_memory_bound hA.rate_pos C)
    (continuous_memoryIntegrand A hb t).aestronglyMeasurable (norm_memory_le hA hC)

/-- The convolution state of a continuous input that is bounded in the past solves
`P' = A P + b`. -/
private theorem hasDerivAt_memoryState (hA : DecayBound A M c)
    {b : ℝ → E} (hb : Continuous b) (hbdd : ∀ t, ∃ C, ∀ s ≤ t, ‖b s‖ ≤ C) (t : ℝ) :
    HasDerivAt (memoryState A b) (A (memoryState A b t) + b t) t := by
  let G : ℝ → E := fun s => (NormedSpace.exp ((-s) • A)) (b s)
  have hG : Continuous G := ((continuous_exp_smul A).comp continuous_neg).clm_apply hb
  have hemb (u : ℝ) : MeasurableEmbedding (fun τ : ℝ => u - τ) :=
    (Homeomorph.subLeft u).measurableEmbedding
  have hpre (u : ℝ) : (fun τ : ℝ => u - τ) ⁻¹' Set.Iic u = Set.Ici 0 := by
    ext τ
    simp
  have hGint (u : ℝ) : IntegrableOn G (Set.Iic u) := by
    obtain ⟨C, hC⟩ := hbdd u
    rw [← (Measure.measurePreserving_sub_left volume u).integrableOn_comp_preimage (hemb u),
      hpre u]
    refine ((NormedSpace.exp ((-u) • A)).integrable_comp
      (integrableOn_memory hA hb hC)).congr (Eventually.of_forall fun τ => ?_)
    simp only [G, Function.comp_apply, exp_smul_apply_exp_smul_apply]
    ring_nf
  have heq (u : ℝ) : memoryState A b u =
      (NormedSpace.exp (u • A)) (∫ s in Set.Iic u, G s) := by
    rw [← ContinuousLinearMap.integral_comp_comm _ (hGint u),
      ← (Measure.measurePreserving_sub_left volume u).setIntegral_preimage_emb (hemb u), hpre u]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [G, exp_smul_apply_exp_smul_apply]
    ring_nf
  have hprod := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_pastIntegral hG hGint t)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall heq)).congr_deriv ?_
  rw [heq t]
  simp only [G, exp_smul_apply_exp_smul_apply, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  rfl

/-- Under an exponential decay bound `DecayBound A M c` on `exp (t • A)`, a solution of
`Z' = A Z` on all real times that tends to zero in the infinite past is zero. -/
private theorem eq_zero_of_homogeneous (hA : DecayBound A M c)
    {Z : ℝ → E} (hZ : ∀ t, HasDerivAt Z (A (Z t)) t) (hZ0 : Tendsto Z atBot (𝓝 0)) (t : ℝ) :
    Z t = 0 := by
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZ t).continuousAt
  obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto_atBot hZc hZ0 0
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun s => ?_)
    (tendsto_exp_smul_apply_atBot hA hC t)
  have h := intervalIntegral_memory A (b := fun _ => 0) continuous_const
    (by simpa using hZ) t (t - s)
  simp only [map_zero, intervalIntegral.integral_zero, sub_sub_cancel] at h
  exact sub_eq_zero.1 h.symm

/-- The convolution state of an input that is integrable on `(-∞, t]` is integrable there. -/
private theorem integrableOn_memoryState (hA : DecayBound A M c)
    {β : ℝ → ℝ} (V : E) {t : ℝ} (hβ : IntegrableOn β (Set.Iic t)) :
    IntegrableOn (memoryState A (fun s => β s • V)) (Set.Iic t) := by
  let k : ℝ → E := (Set.Ici (0 : ℝ)).indicator fun τ => (NormedSpace.exp (τ • A)) V
  let g : ℝ → ℝ := (Set.Iic t).indicator β
  have hk : Integrable k := (integrable_indicator_iff measurableSet_Ici).2
    (integrableOn_memory hA (b := fun _ => V) continuous_const (t := 0)
      fun _ _ => le_rfl)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Iic).2 hβ
  have hconv := hk.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ).flip hg
  refine hconv.integrableOn.congr_fun (fun s hs => ?_) measurableSet_Iic
  rw [memoryState, ← integral_indicator measurableSet_Ici, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  by_cases hτ : 0 ≤ τ
  · have hst : s - τ ≤ t := by linarith [Set.mem_Iic.1 hs]
    simp [k, g, hτ, hst]
  · simp [k, hτ]

end Semigroup

/-- Exponential decay of the semigroup generated by a compartment matrix whose complex spectrum
lies in the open left half-plane. -/
private theorem exists_exp_smul_decay {n : ℕ} (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hstable : ∀ z ∈ spectrum ℂ
      ((LinearMap.toMatrix' sigma.toLinearMap).map Complex.ofReal), z.re < 0) :
    ∃ M c : ℝ, DecayBound sigma M c := by
  have hA : (LinearMap.toMatrix' sigma.toLinearMap).IsHurwitz := hstable
  obtain ⟨M, c, hM, hc, hbound⟩ := hA.exists_norm_exp_smul_mulVec_le
  refine ⟨M, c, hM, hc, fun τ hτ v => ?_⟩
  have hsigma : LinearMap.toContinuousLinearMap
      (LinearMap.toMatrix' sigma.toLinearMap).toLin' = sigma := by
    ext v : 1
    simp
  have h := hbound τ hτ v
  rwa [← Matrix.exp_to_clm, hsigma] at h

section Compartments

variable {n : ℕ} {N : ℝ} {U : (Fin n → ℝ) →L[ℝ] ℝ}
  {sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {V : Fin n → ℝ}

private theorem hasDerivAt_response (N : ℝ) {w : ℝ → ℝ} {w' t : ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => response N (w s)) (N * Real.exp (-w t) * w') t := by
  refine ((hw.neg.exp.const_sub 1).const_mul N).congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

private theorem continuous_response (N : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous (fun s => response N (w s)) :=
  continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp hw.neg))

/-- The compartment input `Ψ(w) V` tends to zero in the infinite past when `w` does. -/
private theorem tendsto_response_smul (N : ℝ) (V : Fin n → ℝ) {w : ℝ → ℝ}
    (hw : Tendsto w atBot (𝓝 0)) :
    Tendsto (fun s => response N (w s) • V) atBot (𝓝 0) := by
  have h : Tendsto (fun s => response N (w s)) atBot (𝓝 (response N 0)) :=
    ((continuous_response N continuous_id).tendsto 0).comp hw
  simpa [response] using h.smul_const V

private theorem integratedState_eq_memoryState (w : ℝ → ℝ) :
    integratedState N sigma V w = memoryState sigma (fun s => response N (w s) • V) := by
  funext t
  simp only [integratedState, memoryState, map_smul]

private theorem standardState_eq_memoryState (F S : ℝ → ℝ) :
    standardState sigma V F S = memoryState sigma (fun s => (F s * S s) • V) := by
  funext t
  simp only [standardState, memoryState, map_smul]

/-- Applying `U` to an absolutely convergent integrated state gives the renewal integral. -/
private theorem apply_integratedState {w : ℝ → ℝ} {t : ℝ}
    (hint : IntegrableOn
      (fun τ => response N (w (t - τ)) • (NormedSpace.exp (τ • sigma)) V) (Set.Ici (0 : ℝ))) :
    U (integratedState N sigma V w t) =
      ∫ τ in Set.Ici (0 : ℝ), infectionKernel U sigma V τ * response N (w (t - τ)) := by
  rw [integratedState, ← U.integral_comp_comm hint]
  simp only [map_smul, smul_eq_mul, infectionKernel, mul_comm]

end Compartments

set_option linter.unusedVariables false in
/-- **Integrated form of compartmental epidemic models.** Let `N > 0`. The state space is
`ℝⁿ`, `U` represents a row vector, `V` a column vector, and `sigma` the compartment matrix.
Its complex spectrum lies in the open left half-plane, and the realized infectivity kernel
is nonnegative. Write `Ψ(x) = N (1 - exp(-x))`.

A continuous cumulative history tending to zero in the infinite past and satisfying
renewal has the convolution state `Q`; this state satisfies
`Q' = sigma Q + Ψ(UQ) V` and `w = UQ`. Conversely, an all-real-time solution of this ODE
has the convolution representation and satisfies renewal provided its homogeneous
contribution vanishes in the infinite past. Boundedness on `(-∞, 0]` suffices for this
boundary condition. In the converse, improper integrals are stated as limits of
finite-interval integrals; when the vector integrand is absolutely integrable, the
Bochner convolution and renewal equalities also hold.

For the Kermack–McKendrick system `S' = -FS` and `F = A * (FS)`, the cumulative force
`w(t) = ∫_{-∞}^t F` gives `S(t) = N exp(-w(t))`, renewal, and the integrated ODE.
The convolution state `Y` satisfies `Y' = sigma Y + (FS) V`, `F = UY`, and
`Q(t) = ∫_{-∞}^t Y`. Continuity of `F`, its nonnegativity, finite cumulative force on
every past half-line, `F(-∞) = 0`, and `S(-∞) = N` make the page's history and
improper-integral assumptions explicit. No entrywise positivity of `U`, `V`, or
`sigma` is required.

Prerequisite: `MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants`.
Source: O. Diekmann and H. Inaba, "A systematic procedure for incorporating separable
static heterogeneity into compartmental epidemic models", Journal of Mathematical
Biology (2023), Sections 2–4, Equations (2.1)–(2.6), (3.1)–(3.5), and (4.1)–(4.11),
https://doi.org/10.1007/s00285-023-01865-0. The past boundary condition corrects the
unqualified converse printed after Equation (3.5). The source does not state the boundedness
criterion for the boundary condition, nor the stability, continuity and integrability
assumptions. -/
public theorem integrated_compartmental_models
    (n : ℕ) (N : ℝ) (hN : 0 < N)
    (U : (Fin n → ℝ) →L[ℝ] ℝ)
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (V : Fin n → ℝ)
    (hstable : ∀ z ∈ spectrum ℂ
      ((LinearMap.toMatrix' sigma.toLinearMap).map Complex.ofReal), z.re < 0)
    (hkernel : ∀ τ, 0 ≤ τ → 0 ≤ infectionKernel U sigma V τ) :
    (∀ (w : ℝ → ℝ) (hw : Continuous w) (hwpast : Tendsto w atBot (𝓝 0))
      (hrenewal : RenewalEquation N U sigma V w),
      (∀ t, IntegrableOn
        (fun τ => response N (w (t - τ)) • (NormedSpace.exp (τ • sigma)) V)
        (Set.Ici (0 : ℝ))) ∧
      IntegratedODE N U sigma V (integratedState N sigma V w) ∧
      (∀ t, w t = U (integratedState N sigma V w t))) ∧
    (∀ (Q : ℝ → (Fin n → ℝ)) (hode : IntegratedODE N U sigma V Q)
      (hboundary : PastBoundary sigma Q),
      (∀ t, Tendsto
        (fun r => ∫ τ in (0 : ℝ)..r,
          response N (U (Q (t - τ))) • (NormedSpace.exp (τ • sigma)) V)
        atTop (𝓝 (Q t))) ∧
      (∀ t, Tendsto
        (fun r => ∫ τ in (0 : ℝ)..r,
          infectionKernel U sigma V τ * response N (U (Q (t - τ))))
        atTop (𝓝 (U (Q t)))) ∧
      (∀ (hint : ∀ t, IntegrableOn
        (fun τ => response N (U (Q (t - τ))) • (NormedSpace.exp (τ • sigma)) V)
        (Set.Ici (0 : ℝ))),
        Q = integratedState N sigma V (fun t => U (Q t)) ∧
        RenewalEquation N U sigma V (fun t => U (Q t)))) ∧
    (∀ (Q : ℝ → (Fin n → ℝ))
      (hbounded : ∃ C : ℝ, ∀ s, s ≤ 0 → ‖Q s‖ ≤ C), PastBoundary sigma Q) ∧
    (∀ (F S : ℝ → ℝ) (hF : Continuous F) (hFnonneg : ∀ t, 0 ≤ F t)
      (hFint : ∀ t, IntegrableOn F (Set.Iic t))
      (hFpast : Tendsto F atBot (𝓝 0))
      (hS : ∀ t, HasDerivAt S (-(F t * S t)) t)
      (hSpast : Tendsto S atBot (𝓝 N))
      (hforce : ∀ t, F t = ∫ τ in Set.Ici (0 : ℝ),
        infectionKernel U sigma V τ * F (t - τ) * S (t - τ)),
      let w : ℝ → ℝ := fun t => ∫ s in Set.Iic t, F s
      let Q := integratedState N sigma V w
      let Y := standardState sigma V F S
      (∀ t, HasDerivAt w (F t) t) ∧
      (∀ t, S t = N * Real.exp (-w t)) ∧
      RenewalEquation N U sigma V w ∧
      IntegratedODE N U sigma V Q ∧
      (∀ t, w t = U (Q t)) ∧
      (∀ t, HasDerivAt Y (sigma (Y t) + (F t * S t) • V) t) ∧
      (∀ t, F t = U (Y t)) ∧
      (∀ t, IntegrableOn Y (Set.Iic t)) ∧
      (∀ t, Q t = ∫ s in Set.Iic t, Y s)) := by
  obtain ⟨M, c, hA⟩ := exists_exp_smul_decay sigma hstable
  -- The integrated state of a continuous history that tends to zero in the infinite past.
  have hstate (w : ℝ → ℝ) (hw : Continuous w) (hw0 : Tendsto w atBot (𝓝 0)) :
      (∀ t, IntegrableOn
        (fun τ => response N (w (t - τ)) • (NormedSpace.exp (τ • sigma)) V)
        (Set.Ici (0 : ℝ))) ∧
      (∀ t, HasDerivAt (integratedState N sigma V w)
        (sigma (integratedState N sigma V w t) + response N (w t) • V) t) ∧
      Tendsto (integratedState N sigma V w) atBot (𝓝 0) := by
    have hb : Continuous (fun s => response N (w s) • V) :=
      (continuous_response N hw).smul continuous_const
    have hb0 := tendsto_response_smul N V hw0
    have hbdd := exists_norm_le_of_tendsto_atBot hb hb0
    refine ⟨fun t => ?_, fun t => ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hbdd t
      simpa only [map_smul] using integrableOn_memory hA hb hC
    · rw [integratedState_eq_memoryState]
      exact hasDerivAt_memoryState hA hb hbdd t
    · rw [integratedState_eq_memoryState]
      exact tendsto_memoryState hA hb0
  refine ⟨fun w hw hw0 hrenewal => ?_, fun Q hode hboundary => ?_, ?_, ?_⟩
  · obtain ⟨hint, hderiv, -⟩ := hstate w hw hw0
    have hU (t : ℝ) : w t = U (integratedState N sigma V w t) :=
      (hrenewal t).trans (apply_integratedState (hint t)).symm
    refine ⟨hint, fun t => ?_, hU⟩
    rw [← hU t]
    exact hderiv t
  · have hQ : Continuous Q := continuous_iff_continuousAt.2 fun t => (hode t).continuousAt
    have hβ : Continuous (fun s => response N (U (Q s))) :=
      continuous_response N (U.continuous.comp hQ)
    have hb : Continuous (fun s => response N (U (Q s)) • V) := hβ.smul continuous_const
    have hlim (t : ℝ) : Tendsto
        (fun r => ∫ τ in (0 : ℝ)..r,
          response N (U (Q (t - τ))) • (NormedSpace.exp (τ • sigma)) V)
        atTop (𝓝 (Q t)) := by
      have hsub : Tendsto (fun r : ℝ => t - r) atTop atBot :=
        tendsto_atBot_add_const_left atTop t tendsto_neg_atTop_atBot
      have h := ((hboundary t).comp hsub).const_sub (Q t)
      rw [sub_zero] at h
      refine h.congr fun r => ?_
      have hr := intervalIntegral_memory sigma hb hode t r
      simp only [map_smul] at hr
      rw [hr, Function.comp_apply, sub_sub_cancel]
    refine ⟨hlim, fun t => ?_, fun hint => ?_⟩
    · refine ((U.continuous.tendsto (Q t)).comp (hlim t)).congr fun r => ?_
      have hcont : Continuous
          (fun τ => response N (U (Q (t - τ))) • (NormedSpace.exp (τ • sigma)) V) :=
        (hβ.comp (continuous_const.sub continuous_id)).smul
          ((continuous_exp_smul sigma).clm_apply continuous_const)
      rw [Function.comp_apply, ← U.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 r)]
      simp only [map_smul, smul_eq_mul, infectionKernel, mul_comm]
    · have hrep (t : ℝ) : Q t = integratedState N sigma V (fun s => U (Q s)) t := by
        rw [integratedState, integral_Ici_eq_integral_Ioi]
        exact tendsto_nhds_unique (hlim t) (intervalIntegral_tendsto_integral_Ioi 0
          ((hint t).mono_set Set.Ioi_subset_Ici_self) tendsto_id)
      exact ⟨funext hrep, fun t =>
        (congrArg U (hrep t)).trans (apply_integratedState (hint t))⟩
  · rintro Q ⟨C, hC⟩ t
    exact tendsto_exp_smul_apply_atBot hA hC t
  · intro F S hF hFnonneg hFint hFpast hS hSpast hforce w Q Y
    have hw (t : ℝ) : HasDerivAt w (F t) t := hasDerivAt_pastIntegral hF hFint t
    have hwc : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
    have hw0 : Tendsto w atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id
    have hSc : Continuous S := continuous_iff_continuousAt.2 fun t => (hS t).continuousAt
    -- `S exp w` is constant, and its limit in the infinite past is `N`.
    have hSw (t : ℝ) : S t = N * Real.exp (-w t) := by
      have hd (s : ℝ) : HasDerivAt (fun u => S u * Real.exp (w u)) 0 s := by
        refine ((hS s).mul (hw s).exp).congr_deriv ?_
        ring
      have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        fun s => (hd s).deriv
      have hlim : Tendsto (fun u => S u * Real.exp (w u)) atBot (𝓝 N) := by
        simpa using hSpast.mul ((Real.continuous_exp.tendsto 0).comp hw0)
      have hN' : S t * Real.exp (w t) = N :=
        tendsto_nhds_unique (tendsto_const_nhds.congr fun s => hconst t s) hlim
      rw [← hN', mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    obtain ⟨hint, hQ, hQ0⟩ := hstate w hwc hw0
    -- The standard state solves its own linear equation and vanishes in the infinite past.
    have hb : Continuous (fun s => (F s * S s) • V) := (hF.mul hSc).smul continuous_const
    have hb0 : Tendsto (fun s => (F s * S s) • V) atBot (𝓝 0) := by
      simpa using (hFpast.mul hSpast).smul_const V
    have hbdd := exists_norm_le_of_tendsto_atBot hb hb0
    have hYeq : Y = memoryState sigma (fun s => (F s * S s) • V) :=
      standardState_eq_memoryState F S
    have hY (t : ℝ) : HasDerivAt Y (sigma (Y t) + (F t * S t) • V) t := by
      rw [hYeq]
      exact hasDerivAt_memoryState hA hb hbdd t
    have hY0 : Tendsto Y atBot (𝓝 0) := by
      rw [hYeq]
      exact tendsto_memoryState hA hb0
    have hYint (t : ℝ) : IntegrableOn Y (Set.Iic t) := by
      rw [hYeq]
      refine integrableOn_memoryState hA V ?_
      obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto_atBot hSc hSpast t
      refine Integrable.mono' ((hFint t).mul_const C) (hF.mul hSc).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Iic).mono fun s hs => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hFnonneg s)]
      exact mul_le_mul_of_nonneg_left (hC s hs) (hFnonneg s)
    have hFY (t : ℝ) : F t = U (Y t) := by
      obtain ⟨C, hC⟩ := hbdd t
      have hYi : IntegrableOn
          (fun τ => (F (t - τ) * S (t - τ)) • (NormedSpace.exp (τ • sigma)) V)
          (Set.Ici (0 : ℝ)) := by
        simpa only [map_smul] using integrableOn_memory hA hb hC
      change F t = U (standardState sigma V F S t)
      rw [hforce t, standardState, ← U.integral_comp_comm hYi]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      simp only [map_smul, smul_eq_mul, infectionKernel]
      ring
    -- The derivative of `Q` and the state `Y` solve the same equation, so they agree.
    have hQY (t : ℝ) : HasDerivAt Q (Y t) t := by
      let Z : ℝ → Fin n → ℝ := fun s => sigma (Q s) + response N (w s) • V - Y s
      have hZ (s : ℝ) : HasDerivAt Z (sigma (Z s)) s := by
        have hr : HasDerivAt (fun u => response N (w u) • V) ((F s * S s) • V) s := by
          refine ((hasDerivAt_response N (hw s)).smul_const V).congr_deriv ?_
          rw [hSw s, mul_comm (F s)]
        refine (((sigma.hasFDerivAt.comp_hasDerivAt s (hQ s)).add hr).sub (hY s)).congr_deriv ?_
        simp only [Z, Q, map_sub, map_add]
        abel
      have hZ0 : Tendsto Z atBot (𝓝 0) := by
        simpa using (((sigma.continuous.tendsto 0).comp hQ0).add
          (tendsto_response_smul N V hw0)).sub hY0
      have hzero : sigma (Q t) + response N (w t) • V - Y t = 0 :=
        eq_zero_of_homogeneous hA hZ hZ0 t
      rw [← sub_eq_zero.1 hzero]
      exact hQ t
    have hwQ (t : ℝ) : w t = U (Q t) := by
      have hd (s : ℝ) : HasDerivAt (fun u => w u - U (Q u)) 0 s := by
        refine ((hw s).sub (U.hasFDerivAt.comp_hasDerivAt s (hQY s))).congr_deriv ?_
        rw [hFY s, sub_self]
      have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        fun s => (hd s).deriv
      have hlim : Tendsto (fun u => w u - U (Q u)) atBot (𝓝 0) := by
        simpa using hw0.sub ((U.continuous.tendsto 0).comp hQ0)
      exact sub_eq_zero.1
        (tendsto_nhds_unique (tendsto_const_nhds.congr fun s => hconst t s) hlim)
    refine ⟨hw, hSw, fun t => (hwQ t).trans (apply_integratedState (hint t)), fun t => ?_, hwQ,
      hY, hFY, hYint, fun t => ?_⟩
    · rw [← hwQ t]
      exact hQ t
    · rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun s _ => hQY s) (hYint t) hQ0, sub_zero]

end WantedExt.Biology.IntegratedCompartmentalModelsWanted
