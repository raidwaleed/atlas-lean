/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import MathlibExt.Analysis.Complex.CauchyGreen.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.LocallyCompact

@[expose] public section

/-!
# Hartogs extension in `ℂⁿ`

Let `n ≥ 2`, let `U ⊆ ℂⁿ` be open and connected, and let `K ⊆ U` be compact with `U \ K` connected.
This file proves that every function `f : ℂⁿ → ℂ` holomorphic on `U \ K` agrees there with a
function holomorphic on `U` (`hartogs_extension`). It also proves:

* every function `ℂⁿ → ℂ` holomorphic on an open set has continuous derivative on that set
  (`continuousOn_fderiv_of_differentiableOn`);
* the Wirtinger derivative `∂f/∂z̄` of `f : ℂ → ℂ` vanishes wherever `f` is complex differentiable
  (`barDeriv_eq_zero_of_differentiableAt`), and `f` is complex differentiable wherever it is real
  differentiable with `∂f/∂z̄ = 0` (`differentiableAt_of_barDeriv_eq_zero`);
* if `g : ℂ → ℂ` is real differentiable with continuous real derivative and compact support, then
  `∂u/∂z̄ = g` for some real differentiable `u : ℂ → ℂ`
  (`exists_differentiable_barDeriv_eq_of_hasCompactSupport`).
-/

namespace MathlibExt.Analysis.Complex.HartogsWanted

open MeasureTheory Set Filter Metric
open scoped Topology

/-- **Holomorphic functions on open subsets of ℂⁿ have continuous derivative.** Let $n \in
\mathbb{N}$, let $s$ be an open subset of $\mathbb{C}^n$ and let $f : \mathbb{C}^n \to \mathbb{C}$
be complex differentiable at every point of $s$. Then the complex derivative $x \mapsto Df(x)$,
with values in the complex linear maps $\mathbb{C}^n \to \mathbb{C}$, is continuous on $s$. Here
$\mathbb{C}^n$ carries the Euclidean norm. -/
theorem continuousOn_fderiv_of_differentiableOn
    {n : ℕ} {s : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) : ContinuousOn (fderiv ℂ f) s := by
  rw [hs.continuousOn_iff]
  intro x hx
  have hd {z} (hz : z ∈ s) : DifferentiableAt ℂ f z := hf.differentiableAt (hs.mem_nhds hz)
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 (hs.mem_nhds hx)
  refine Metric.continuousAt_iff'.2 fun ε hε ↦ ?_
  -- for `y` near `x`, translation by `y - x` changes `f` little on the ball of radius `r` about `x`
  have h : ∀ᶠ y in 𝓝 x, ∀ z ∈ closedBall x r,
      z + (y - x) ∈ s ∧ ‖f (z + (y - x)) - f z‖ < ε * r / 4 := by
    refine (isCompact_closedBall x r).eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have h1 : Tendsto (fun p : _ × _ ↦ p.2 + (p.1 - x)) (𝓝 (x, z)) (𝓝 z) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h2 := (hd (hrs hz)).continuousAt.tendsto
    have h3 := ((h2.comp h1).sub (h2.comp (continuous_snd.tendsto (x, z)))).norm
    rw [sub_self, norm_zero] at h3
    exact (h1.eventually (hs.mem_nhds (hrs hz))).and (h3.eventually_lt_const (by positivity))
  filter_upwards [h] with y hy
  -- so the Schwarz lemma bounds the derivative at `x` of the difference `g`
  let g (z : EuclideanSpace ℂ (Fin n)) : ℂ := f (z + (y - x)) - f z
  have hdy {z} (hz : z ∈ closedBall x r) : DifferentiableAt ℂ (fun z ↦ f (z + (y - x))) z :=
    (hd (hy z hz).1).comp z (by fun_prop)
  have hxr := mem_closedBall_self (x := x) hr.le
  have hgx : fderiv ℂ g x = fderiv ℂ f y - fderiv ℂ f x := by
    rw [fderiv_fun_sub (hdy hxr) (hd hx), fderiv_comp_add_right, add_sub_cancel]
  rw [dist_eq_norm, ← hgx]
  refine (Complex.norm_fderiv_le_div_of_mapsTo_ball (R₂ := ε * r / 2) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) hr).trans_lt ?_
  · have hz := ball_subset_closedBall hz
    exact ((hdy hz).sub (hd (hrs hz))).differentiableWithinAt
  · rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (g z) (g x), (hy z (ball_subset_closedBall hz)).2, (hy x hxr).2]
  · rw [div_lt_iff₀ hr]
    linarith [mul_pos hε hr]

/-- **Vanishing of the Wirtinger derivative at points of complex differentiability.** Let
$f : \mathbb{C} \to \mathbb{C}$ and $z \in \mathbb{C}$. If $f$ is complex differentiable at $z$,
then the Wirtinger derivative $\partial f / \partial \bar z$ of $f$ vanishes at $z$. -/
theorem barDeriv_eq_zero_of_differentiableAt
    {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) : barDeriv f z = 0 := by
  simp [barDeriv, (differentiableAt_complex_iff_differentiableAt_real.1 hf).2, ← mul_assoc]

/-- **Cauchy–Riemann criterion for complex differentiability.** Let $f : \mathbb{C} \to
\mathbb{C}$ and $z \in \mathbb{C}$. If $f$ is real differentiable at $z$ and its Wirtinger
derivative $\partial f / \partial \bar z$ vanishes at $z$, then $f$ is complex differentiable at
$z$. -/
theorem differentiableAt_of_barDeriv_eq_zero
    {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hbar : barDeriv f z = 0) : DifferentiableAt ℂ f z := by
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hf, ?_⟩
  have h := (mul_eq_zero.1 hbar).resolve_left (by norm_num)
  rw [smul_eq_mul]
  linear_combination (-Complex.I) * h + fderiv ℝ f z Complex.I * Complex.I_mul_I

/-- **Solving the ∂̄-equation for compactly supported C¹ data.** Let $g : \mathbb{C} \to
\mathbb{C}$ be real differentiable on all of $\mathbb{C}$, with continuous real derivative and
compact support. Then there is a function $u : \mathbb{C} \to \mathbb{C}$, real differentiable on
all of $\mathbb{C}$, whose Wirtinger derivative satisfies
$\frac{\partial u}{\partial \bar z}(z) = g(z)$ for every $z \in \mathbb{C}$. -/
theorem exists_differentiable_barDeriv_eq_of_hasCompactSupport
    {g : ℂ → ℂ} (hg : Differentiable ℝ g) (hDg : Continuous (fderiv ℝ g))
    (hgc : HasCompactSupport g) :
    ∃ u : ℂ → ℂ, Differentiable ℝ u ∧ ∀ z, barDeriv u z = g z := by
  have hg' : ContDiff ℝ 1 g := contDiff_one_iff_fderiv.mpr ⟨hg, hDg⟩
  exact ⟨Complex.cauchyGreenTransform g,
    (Complex.contDiff_cauchyGreenTransform hgc hg').differentiable (by norm_num),
    Complex.barDeriv_cauchyGreenTransform hgc hg'⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For a vector `v` of the complex normed space `E`, the functional `L ↦ ½ (L v + i L (i v))` on
the continuous real-linear maps `L : E → ℂ`. Its value at the real derivative of a function `E → ℂ`
is the `∂̄`-derivative of that function in the direction `v`. -/
private noncomputable def dbar (v : E) : (E →L[ℝ] ℂ) →L[ℂ] ℂ where
  toFun L := (2 : ℂ)⁻¹ * (L v + Complex.I * L (Complex.I • v))
  map_add' L M := by simp only [add_apply]; ring
  map_smul' c L := by simp only [smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  cont := by fun_prop

private theorem dbar_apply (v : E) (L : E →L[ℝ] ℂ) :
    dbar v L = (2 : ℂ)⁻¹ * (L v + Complex.I * L (Complex.I • v)) := rfl

/-- Let `f : E → ℂ` be complex differentiable and `a : E → ℂ` real differentiable at `x`. Then the
`∂̄`-derivative of the product `f * a` at `x` in any direction is `f x` times that of `a`. -/
private theorem dbar_fderiv_mul {f a : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x)
    (ha : DifferentiableAt ℝ a x) (v : E) :
    dbar v (fderiv ℝ (fun y ↦ f y * a y) x) = f x * dbar v (fderiv ℝ a x) := by
  have h : dbar v (fderiv ℝ f x) = 0 := by
    simp [dbar_apply, hf.fderiv_restrictScalars ℝ, ← mul_assoc]
  rw [fderiv_fun_mul (hf.restrictScalars ℝ) ha, map_add, map_smul, map_smul, h, smul_zero,
    add_zero, smul_eq_mul]

/-- **Cauchy–Riemann criterion.** If `f : E → ℂ` is real differentiable at `x` and its
`∂̄`-derivatives at `x` vanish in all directions, then `f` is complex differentiable at `x`. -/
private theorem differentiableAt_of_dbar_eq_zero {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (h : ∀ v, dbar v (fderiv ℝ f x) = 0) : DifferentiableAt ℂ f x := by
  have hI v : fderiv ℝ f x (Complex.I • v) = Complex.I * fderiv ℝ f x v := by
    have h := (mul_eq_zero.1 (h v)).resolve_left (by norm_num)
    linear_combination (-Complex.I) * h + fderiv ℝ f x (Complex.I • v) * Complex.I_mul_I
  refine (differentiableAt_iff_restrictScalars ℝ hf).2 ⟨{ fderiv ℝ f x with
    map_smul' := fun c v ↦ ?_ }, rfl⟩
  simpa using real_linearMap_map_smul_complex (ℓ := (fderiv ℝ f x).toLinearMap ∘ₗ
    (LinearMap.toSpanSingleton ℂ E v).restrictScalars ℝ) (by simpa using hI v) c 1

/-- The `∂̄`-derivatives in two directions `v` and `w` of a real `C²` function `φ : E → ℂ`
commute. -/
private theorem dbar_comm {φ : E → ℂ} (hφ : ContDiff ℝ 2 φ) (v w x : E) :
    dbar w (fderiv ℝ (fun y ↦ dbar v (fderiv ℝ φ y)) x) =
      dbar v (fderiv ℝ (fun y ↦ dbar w (fderiv ℝ φ y)) x) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hd (v : E) : fderiv ℝ (fun y ↦ dbar v (fderiv ℝ φ y)) x =
      ((dbar v).restrictScalars ℝ).comp (fderiv ℝ (fderiv ℝ φ) x) :=
    (((dbar v).restrictScalars ℝ).hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  have hs : IsSymmSndFDerivAt ℝ φ x := hφ.contDiffAt.isSymmSndFDerivAt (by norm_num)
  rw [hd, hd]
  simp only [dbar_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', hs.eq w, hs.eq (Complex.I • w)]
  ring

/-- The Cauchy–Green transform of `g : E → ℂ` along the complex lines with direction `v`. Its value
at `x` is the value at `0` of the Cauchy–Green transform of `s ↦ g (x + s • v)`. -/
private noncomputable def lineTransform (v : E) (g : E → ℂ) (x : E) : ℂ :=
  Complex.cauchyGreenTransform (fun s ↦ g (x + s • v)) 0

private theorem lineTransform_eq_integral (v : E) (g : E → ℂ) (x : E) :
    lineTransform v g x = ∫ t : ℂ, Complex.cauchyGreenKernel t * g (x - t • v) := by
  simp [lineTransform, Complex.cauchyGreenTransform, convolution_def, sub_eq_add_neg]

/-- If `v ≠ 0` and `g : E → F`, with `F` a complex normed space, is continuous with compact support,
then the Cauchy–Green kernel times `t ↦ g (x - t • v)` is integrable on `ℂ`. -/
private theorem integrable_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {v : E} (hv : v ≠ 0) {g : E → F} (hgc : HasCompactSupport g) (hg : Continuous g) (x : E) :
    Integrable fun t : ℂ ↦ Complex.cauchyGreenKernel t • g (x - t • v) :=
  Complex.locallyIntegrable_cauchyGreenKernel.integrable_smul_right_of_hasCompactSupport
    (by fun_prop) (hgc.comp_isClosedEmbedding
      ((Homeomorph.subLeft x).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)))

/-- Differentiation under the integral sign: if `E` is proper, `v ≠ 0` and `g : E → ℂ` is real `C¹`
with compact support, then the transform of `g` along `v` has the real derivative
`∫ k(t) Dg(x - t v) dt` at `x`, where `k` is the Cauchy–Green kernel. -/
private theorem hasFDerivAt_lineTransform [ProperSpace E] {v : E} (hv : v ≠ 0) {g : E → ℂ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) (x : E) :
    HasFDerivAt (lineTransform v g)
      (∫ t : ℂ, Complex.cauchyGreenKernel t • fderiv ℝ g (x - t • v)) x := by
  have hDg : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hDg.bounded_above_of_compact_support (hgc.fderiv ℝ)
  -- for `y` within distance `1` of `x`, only `t` in the compact set `T` contribute
  let T : Set ℂ := (fun t ↦ t • v) ⁻¹' ((fun p : E × E ↦ p.1 - p.2) '' closedBall x 1 ×ˢ tsupport g)
  have hT : IsCompact T := (isClosedEmbedding_smul_left hv).isCompact_preimage
    (((isCompact_closedBall x 1).prod hgc).image continuous_sub)
  rw [funext (lineTransform_eq_integral v g)]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x one_pos)
    (F' := fun y t ↦ Complex.cauchyGreenKernel t • fderiv ℝ g (y - t • v))
    (bound := T.indicator fun t ↦ ‖Complex.cauchyGreenKernel t‖ * C)
    (.of_forall fun y ↦ (integrable_line hv hgc hg.continuous y).aestronglyMeasurable)
    (integrable_line hv hgc hg.continuous x)
    (integrable_line hv (hgc.fderiv ℝ) hDg x).aestronglyMeasurable
    (.of_forall fun t y hy ↦ ?_)
    ((integrable_indicator_iff hT.measurableSet).2
      ((Complex.locallyIntegrable_cauchyGreenKernel.integrableOn_isCompact hT).norm.mul_const C))
    (.of_forall fun t y _ ↦ ((hg.differentiable one_ne_zero _).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const (t • v))).const_mul _)
  by_cases ht : t ∈ T
  · rw [indicator_of_mem ht, norm_smul]
    gcongr
    exact hC _
  · rw [indicator_of_notMem ht, fderiv_of_notMem_tsupport ℝ, norm_smul, norm_zero, mul_zero]
    exact fun h ↦ ht ⟨(y, _), ⟨ball_subset_closedBall hy, h⟩, sub_sub_cancel _ _⟩

/-- The Cauchy–Pompeiu formula on complex lines: if `v ≠ 0` and `g : E → ℂ` is real `C¹` with
compact support, then `g` is the transform along `v` of its `∂̄`-derivative in the direction `v`. -/
private theorem lineTransform_dbar {v : E} (hv : v ≠ 0) {g : E → ℂ} (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ 1 g) (x : E) : lineTransform v (fun y ↦ dbar v (fderiv ℝ g y)) x = g x := by
  have hd (s : ℂ) : dbar v (fderiv ℝ g (x + s • v)) = barDeriv (fun s ↦ g (x + s • v)) s := by
    have h : HasFDerivAt (fun s : ℂ ↦ g (x + s • v)) ((fderiv ℝ g (x + s • v)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ)) s :=
      (hg.differentiable one_ne_zero _).hasFDerivAt.comp s
        (((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ).hasFDerivAt.const_add x)
    simp [barDeriv, h.fderiv, dbar_apply]
  rw [lineTransform, funext hd, Complex.cauchyGreenTransform_barDeriv (g := fun s ↦ g (x + s • v))
    (hgc.comp_isClosedEmbedding ((Homeomorph.addLeft x).isClosedEmbedding.comp
      (isClosedEmbedding_smul_left hv))) (hg.comp (by fun_prop))]
  simp

/-- Let `E` be proper and `v ≠ 0`, and let `b w`, for `w : E`, be real `C¹` functions `E → ℂ` with
compact support such that, for every `w`, the `∂̄`-derivative of `b v` in the direction `w` is that
of `b w` in the direction `v`. Then, for every `w`, the `∂̄`-derivative of the transform of `b v`
along `v` in the direction `w` is `b w`. -/
private theorem dbar_fderiv_lineTransform [ProperSpace E] {v : E} (hv : v ≠ 0) {b : E → E → ℂ}
    (hbc : ∀ w, HasCompactSupport (b w)) (hb : ∀ w, ContDiff ℝ 1 (b w))
    (h : ∀ w x, dbar w (fderiv ℝ (b v) x) = dbar v (fderiv ℝ (b w) x)) (w x : E) :
    dbar w (fderiv ℝ (lineTransform v (b v)) x) = b w x := by
  rw [(hasFDerivAt_lineTransform hv (hbc v) (hb v) x).fderiv, ← (dbar w).integral_comp_comm
    (integrable_line hv ((hbc v).fderiv ℝ) ((hb v).continuous_fderiv one_ne_zero) x),
    ← lineTransform_dbar hv (hbc w) (hb w) x, lineTransform_eq_integral]
  simp only [map_smul, h, smul_eq_mul]

/-- **Identity theorem.** If `s ⊆ E` is open and preconnected, `f, g : E → ℂ` are complex
differentiable on `s`, and `f = g` near some point `x₀` of `s`, then `f = g` on `s`. -/
private theorem eqOn_of_eventuallyEq {s : Set E} {f g : E → ℂ} (hs : IsOpen s)
    (hsc : IsPreconnected s) (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) {x₀ : E}
    (hx₀ : x₀ ∈ s) (h : f =ᶠ[𝓝 x₀] g) : EqOn f g s := by
  suffices s ⊆ {x | f =ᶠ[𝓝 x] g} from fun x hx ↦ (this hx).self_of_nhds
  refine hsc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨x₀, hx₀, h⟩ ?_
  rintro x ⟨hxc, hxs⟩
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hs x hxs
  obtain ⟨y, hyr, hy⟩ := mem_closure_iff_nhds.1 hxc _ (ball_mem_nhds x hr)
  filter_upwards [ball_mem_nhds x hr] with z hz
  -- apply the one-variable identity theorem on the complex line through `y` and `z`
  let l (t : ℂ) : E := y + t • (z - y)
  have hl : Differentiable ℂ l := by fun_prop
  have hD : IsOpen (l ⁻¹' ball x r) := isOpen_ball.preimage hl.continuous
  have hDc : Convex ℝ (l ⁻¹' ball x r) :=
    ((convex_ball x r).translate_preimage_right y).linear_preimage
      ((LinearMap.toSpanSingleton ℂ E (z - y)).restrictScalars ℝ)
  have hm : MapsTo l (l ⁻¹' ball x r) s := fun t ht ↦ hrs ht
  have hfl := (hf.comp hl.differentiableOn hm).analyticOnNhd hD
  have h1 := hfl.eqOn_of_preconnected_of_eventuallyEq
    ((hg.comp hl.differentiableOn hm).analyticOnNhd hD) hDc.isPreconnected (z₀ := 0)
    (by simpa [l] using hyr) ((hl.continuous.tendsto' 0 y (by simp [l])).eventually hy)
    (show (1 : ℂ) ∈ _ by simpa [l] using hz)
  simpa [l] using h1

/--
**Hartogs extension theorem.** Let $n \ge 2$, let $U \subseteq \mathbb{C}^n$ be open and
connected, and let $K \subseteq U$ be compact with $U \setminus K$ connected. Then for every
function $f : \mathbb{C}^n \to \mathbb{C}$ that is holomorphic on $U \setminus K$ there is a
function $F : \mathbb{C}^n \to \mathbb{C}$ that is holomorphic on $U$ and agrees with $f$ on
$U \setminus K$. Here $\mathbb{C}^n$ carries the Euclidean norm.

Proves `Wanted` entry `hartogs_extension`.

Proof: The compactly supported Cauchy–Green equation in one coordinate, combined with a smooth
cutoff and one-variable identity continuation.

Source: Hartogs extension phenomenon, F. Hartogs, Math. Ann.
62 (1906); see Hörmander, An Introduction to Complex Analysis in Several Variables; Lean is ℂⁿ
n ≥ 2 finite-dimensional form via EuclideanSpace ℂ (Fin n) with U open connected K compact U\K
connected.
-/
theorem hartogs_extension
    {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK_compact : IsCompact K) (hKU : K ⊆ U)
    (hUK_conn : IsConnected (U \ K))
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (U \ K)) :
    ∃ F : EuclideanSpace ℂ (Fin n) → ℂ, DifferentiableOn ℂ F U ∧ Set.EqOn F f (U \ K) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨f, by simpa using hf, fun _ _ ↦ rfl⟩
  have hW : IsOpen (U \ K) := hU_open.sdiff hK_compact.isClosed
  have hfd {x} (hx : x ∈ U \ K) : DifferentiableAt ℂ f x := hf.differentiableAt (hW.mem_nhds hx)
  have hfC {x} (hx : x ∈ U \ K) : ContDiffAt ℝ 1 f x :=
    (contDiffAt_one_iff.2 ⟨fderiv ℂ f, U \ K, hW.mem_nhds hx,
      continuousOn_fderiv_of_differentiableOn hW hf,
      fun y hy ↦ (hfd hy).hasFDerivAt⟩).restrict_scalars ℝ
  -- a smooth cutoff `φ` with compact support in `U` that is `1` near `K`
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK_compact hU_open hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (EuclideanSpace ℂ (Fin n))) (n := ⊤) hK_compact.isClosed hKL
  let φ (x : EuclideanSpace ℂ (Fin n)) : ℂ := χ x
  have hφ : ContDiff ℝ 2 φ :=
    contDiff_infty.1 (Complex.ofRealCLM.contDiff.comp χ.contMDiff.contDiff) 2
  have hφ1 {x} (hx : x ∈ K) : φ =ᶠ[𝓝 x] 1 :=
    (hχ1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy ↦ by simp [φ, hy]
  have hφ0 x (hx : x ∉ L) : φ x = 0 := by simp [φ, hχ0 x hx]
  have hφc : HasCompactSupport φ := .intro hL hφ0
  have hφU : tsupport φ ⊆ U :=
    (closure_minimal (Function.support_subset_iff'.2 hφ0) hL.isClosed).trans hLU
  have hKφ : K ⊆ tsupport φ := fun x hx ↦
    subset_tsupport φ (by simp [(hφ1 hx).self_of_nhds])
  -- the products `b w` of `f` with the `∂̄`-derivatives of `φ` are `C¹` with compact support
  let b (w x : EuclideanSpace ℂ (Fin n)) : ℂ := f x * dbar w (fderiv ℝ φ x)
  have hb0 w {x} (hx : x ∉ U \ K) : b w =ᶠ[𝓝 x] 0 := by
    have h : fderiv ℝ φ =ᶠ[𝓝 x] 0 := by
      by_cases hxK : x ∈ K
      · simpa using (hφ1 hxK).fderiv (𝕜 := ℝ)
      · exact notMem_tsupport_iff_eventuallyEq.1 fun h ↦
          hx ⟨hφU (tsupport_fderiv_subset ℝ h), hxK⟩
    exact h.mono fun y hy ↦ by simp [b, hy]
  have hβ w : ContDiff ℝ 1 fun x ↦ dbar w (fderiv ℝ φ x) :=
    ((dbar w).restrictScalars ℝ).contDiff.comp (hφ.fderiv_right (by norm_num))
  have hb w : ContDiff ℝ 1 (b w) := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx : x ∈ U \ K
    · exact (hfC hx).mul (hβ w).contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (hb0 w hx)
  have hbc w : HasCompactSupport (b w) :=
    ((hφc.fderiv ℝ).comp_left (map_zero (dbar w))).mul_left
  have hcompat (v w x) : dbar w (fderiv ℝ (b v) x) = dbar v (fderiv ℝ (b w) x) := by
    by_cases hx : x ∈ U \ K
    · rw [dbar_fderiv_mul (hfd hx) ((hβ v).differentiable one_ne_zero x),
        dbar_fderiv_mul (hfd hx) ((hβ w).differentiable one_ne_zero x), dbar_comm hφ]
    · simp [(hb0 _ hx).fderiv_eq]
  -- solve `∂̄u = f ∂̄φ` by the Cauchy–Green transform in the first coordinate
  let v : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hv : v ≠ 0 := by simp [v]
  let u := lineTransform v (b v)
  have hu x : DifferentiableAt ℝ u x :=
    (hasFDerivAt_lineTransform hv (hbc v) (hb v) x).differentiableAt
  have hub w x : dbar w (fderiv ℝ u x) = b w x :=
    dbar_fderiv_lineTransform hv hbc hb (hcompat v) w x
  let F (x : EuclideanSpace ℂ (Fin n)) : ℂ := f x * (1 - φ x) + u x
  have hF : DifferentiableOn ℂ F U := fun x hx ↦ by
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hxK : x ∈ K
    · have h : F =ᶠ[𝓝 x] u := (hφ1 hxK).mono fun y hy ↦ by simp [F, hy]
      exact (differentiableAt_of_dbar_eq_zero (hu x) fun w ↦
        (hub w x).trans (hb0 w fun h ↦ h.2 hxK).self_of_nhds).congr_of_eventuallyEq h
    · have h1 : DifferentiableAt ℝ (fun y ↦ 1 - φ y) x :=
        (hφ.differentiable two_ne_zero x).const_sub 1
      have h2 : DifferentiableAt ℝ (fun y ↦ f y * (1 - φ y)) x :=
        ((hfd ⟨hx, hxK⟩).restrictScalars ℝ).mul h1
      refine differentiableAt_of_dbar_eq_zero (h2.add (hu x)) fun w ↦ ?_
      rw [fderiv_fun_add h2 (hu x), map_add, hub, dbar_fderiv_mul (hfd ⟨hx, hxK⟩) h1,
        fderiv_const_sub, map_neg]
      simp [b]
  -- `φ` and `u` vanish where the second coordinate has larger real part than at any point of the
  -- support of `φ`
  let i : Fin n := ⟨1, by omega⟩
  obtain ⟨p, hp, hmax⟩ := hφc.isCompact.exists_isMaxOn (f := fun x ↦ (x i).re) (hKne.mono hKφ)
    (by fun_prop)
  have hφp {y} (hy : (p i).re < (y i).re) : y ∉ tsupport φ := fun h ↦ (hmax h).not_gt hy
  have hFf {y} (hy : (p i).re < (y i).re) : F y = f y := by
    have hu0 : u y = 0 := by
      refine (lineTransform_eq_integral ..).trans (integral_eq_zero_of_ae (.of_forall fun t ↦ ?_))
      have h : y - t • v ∉ tsupport φ := hφp (by simpa [v, i] using hy)
      simp [b, fderiv_of_notMem_tsupport ℝ h]
    simp [F, hu0, image_eq_zero_of_notMem_tsupport (hφp hy)]
  -- this half space meets `U \ K`, so the identity theorem applies
  have hre : IsOpenMap fun x : EuclideanSpace ℂ (Fin n) ↦ (x i).re :=
    Complex.isOpenMap_re.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).isOpenMap fun c ↦
      ⟨EuclideanSpace.single i c, by simp⟩)
  obtain ⟨_, hy, y, hyU, rfl⟩ := ((frequently_gt_nhds (p i).re).and_eventually
    ((hre U hU_open).mem_nhds ⟨p, hφU hp, rfl⟩)).exists
  refine ⟨F, hF, eqOn_of_eventuallyEq hW hUK_conn.isPreconnected (hF.mono sdiff_subset) hf
    ⟨hyU, fun h ↦ hφp hy (hKφ h)⟩ ?_⟩
  filter_upwards [(isOpen_lt (g := fun y ↦ (y i).re) continuous_const (by fun_prop)).mem_nhds hy]
    with z hz using hFf hz

end MathlibExt.Analysis.Complex.HartogsWanted
