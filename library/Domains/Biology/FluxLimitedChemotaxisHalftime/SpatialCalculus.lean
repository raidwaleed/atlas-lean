/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Physlib.Mathematics.Calculus.Divergence
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Physlib.Mathematics.Calculus.Gradient

/-!
# Spatial calculus for the chemotaxis tests

In the Euclidean plane the coordinate trace gives the divergence and the divergence
of a gradient gives the Laplacian for twice continuously differentiable functions.
On each spatial slice, compact support of the weight allows the diffusion and flux
terms to be transferred to the weight without a boundary term.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

variable {f g : E → ℝ} {V : E → E} {D : Set E}

/-- The divergence of a planar field is the coordinate trace of its Fréchet derivative,
including at points of nondifferentiability where the derivative is defined to be zero. -/
public lemma plane_divergence (V : E → E) (x : E) :
    divergence ℝ V x = ∑ i : Fin 2, (fderiv ℝ V x (EuclideanSpace.single i 1)) i := by
  rw [divergence_eq_sum_fderiv' (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  simp [OrthonormalBasis.coe_toBasis_repr_apply]

/-- The coordinate trace is continuous for a continuously differentiable planar field. -/
public lemma continuous_divergence (h : ContDiff ℝ 1 V) : Continuous (divergence ℝ V) := by
  simp_rw [funext (plane_divergence V)]
  exact continuous_finsetSum _ fun i _ ↦ (EuclideanSpace.proj i).continuous.comp
    ((h.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- The gradient of a twice continuously differentiable scalar field on the plane is
continuously differentiable, by `ContDiff.fderiv_right` and the inverse Riesz map. -/
public lemma plane_gradient (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (by norm_num))

/-- For a twice continuously differentiable scalar field on the plane the trace of the
derivative of its gradient is its Laplacian. -/
public lemma plane_div_gradient (hf : ContDiff ℝ 2 f) (x : E) :
    divergence ℝ (gradient f) x = Δ f x := by
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : fderiv ℝ (gradient f) x = L.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (L.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
  rw [plane_divergence, hg,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ContinuousLinearMap.comp_apply]
  have hcoord (w : E) : w i = inner ℝ w (EuclideanSpace.single i 1) := by
    simp [EuclideanSpace.inner_single_right]
  rw [hcoord]
  exact InnerProductSpace.toDual_symm_apply

/-- The Laplacian of a twice continuously differentiable planar scalar field is continuous. -/
public lemma continuous_plane_laplacian (hf : ContDiff ℝ 2 f) : Continuous (Δ f) :=
  (funext (plane_div_gradient hf)) ▸ continuous_divergence (plane_gradient hf)

/-- Product rule for the divergence of a scalar times a vector field on the plane
at a point where both are differentiable. -/
public lemma plane_div_smul {x : E} (hf : DifferentiableAt ℝ f x)
    (hV : DifferentiableAt ℝ V x) :
    divergence ℝ (fun y ↦ f y • V y) x =
      f x * divergence ℝ V x + inner ℝ (gradient f x) (V x) := by
  simp [divergence, fderiv_fun_smul hf hV, inner_gradient_left]

/-- Twice continuous differentiability from two scalar derivative formulas and
continuity of the second derivative, by `contDiff_succ_iff_deriv`. -/
public lemma scalar_contDiff_two {H H' H'' : ℝ → ℝ}
    (hH : ∀ s, HasDerivAt H (H' s) s) (hH' : ∀ s, HasDerivAt H' (H'' s) s)
    (hH'' : Continuous H'') : ContDiff ℝ 2 H := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hH s).differentiableAt, by simp, ?_⟩
  rw [show deriv H = H' from funext fun s ↦ (hH s).deriv, contDiff_one_iff_deriv]
  exact ⟨fun s ↦ (hH' s).differentiableAt,
    (show deriv H' = H'' from funext fun s ↦ (hH' s).deriv).symm ▸ hH''⟩

/-- Laplacian chain rule when a planar function and its scalar composition are
twice continuously differentiable and both scalar derivatives are known on the range. -/
public lemma plane_laplacian_comp (hf : ContDiff ℝ 2 f) {H H' H'' : ℝ → ℝ}
    (hh : ContDiff ℝ 2 (fun y ↦ H (f y)))
    (hH : ∀ y, HasDerivAt H (H' (f y)) (f y))
    (hH' : ∀ y, HasDerivAt H' (H'' (f y)) (f y)) (x : E) :
    Δ (fun y ↦ H (f y)) x = H' (f x) * Δ f x + H'' (f x) * ‖gradient f x‖ ^ 2 := by
  have hd := hf.differentiable (by norm_num)
  have hc : gradient (fun y ↦ H (f y)) = fun y ↦ H' (f y) • gradient f y :=
    funext fun y ↦ (HasDerivAt.comp_hasGradientAt (hd y).hasGradientAt (hH y)).gradient
  have hp := HasDerivAt.comp_hasGradientAt (hd x).hasGradientAt (hH' x)
  rw [← plane_div_gradient (f := fun y ↦ H (f y)) hh, hc,
    plane_div_smul hp.differentiableAt ((plane_gradient hf).differentiable one_ne_zero x),
    plane_div_gradient hf, hp.gradient, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- For a continuously differentiable vector field vanishing off a compact planar
set, the integral of its divergence over that set is zero. The coordinate integrals
use `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` with constant multiplier. -/
public theorem integral_plane_divergence (hD : IsCompact D) (hV : ContDiff ℝ 1 V)
    (hs : ∀ x ∉ D, V x = 0) : (∫ x in D, divergence ℝ V x) = 0 := by
  have hout (x : E) (hx : x ∉ D) : fderiv ℝ V x = 0 := by
    have he : V =ᶠ[𝓝 x] fun _ ↦ 0 :=
      mem_of_superset (hD.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ hs y hy
    rw [he.fderiv_eq, fderiv_const_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    simp [plane_divergence, hout x hx])]
  let w (i : Fin 2) (x : E) : ℝ := V x i
  let b (i : Fin 2) : E := EuclideanSpace.single i 1
  have hw (i) : ContDiff ℝ 1 (w i) := (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i).contDiff.comp hV
  have hd (i) (x : E) : fderiv ℝ (w i) x (b i) = (fderiv ℝ V x (b i)) i := by
    have h := ((EuclideanSpace.proj i).hasFDerivAt.comp x
      (hV.differentiable one_ne_zero x).hasFDerivAt).fderiv
    exact DFunLike.congr_fun h (b i)
  have hi (i) : Integrable (fun x ↦ fderiv ℝ (w i) x (b i)) := by
    refine (((hw i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.intro hD ?_)
    intro x hx
    simp [hd, hout x hx]
  have hz (i) : (∫ x, fderiv ℝ (w i) x (b i)) = 0 := by
    have hwi : Integrable (w i) :=
      (hw i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro hD
        fun x hx ↦ by simp [w, hs x hx])
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ ↦ (1 : ℝ)) (g := w i) (v := b i)
      (by simp) (by simpa using hi i) (by simpa using hwi)
      (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ (hw i).differentiable one_ne_zero x)
    simpa using h
  simp_rw [plane_divergence, ← show ∀ i x, fderiv ℝ (w i) x (EuclideanSpace.single i 1) =
    (fderiv ℝ V x (EuclideanSpace.single i 1)) i from hd]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  exact Finset.sum_eq_zero fun i _ ↦ hz i

/-- For planar `C²` functions `f` and `g` and a `C¹` field `V`, integrate
`g (Δf - div V)` over a compact set outside which `g` vanishes. The result is the
integral of `f Δg + ⟪∇g, V⟫` over the same set. -/
public theorem integral_transfer (hD : IsCompact D) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hV : ContDiff ℝ 1 V) (hs : ∀ x ∉ D, g x = 0) :
    (∫ x in D, g x * (Δ f x - divergence ℝ V x)) =
      ∫ x in D, f x * Δ g x + inner ℝ (gradient g x) (V x) := by
  let F x := g x • gradient f x - f x • gradient g x - g x • V x
  have f1 := hf.of_le (m := 1) (by norm_num)
  have g1 := hg.of_le (m := 1) (by norm_num)
  have hF : ContDiff ℝ 1 F := ((g1.smul (plane_gradient hf)).sub
    (f1.smul (plane_gradient hg))).sub (g1.smul hV)
  have hFs (x) (hx : x ∉ D) : F x = 0 := by
    have he : g =ᶠ[𝓝 x] fun _ ↦ 0 :=
      mem_of_superset (hD.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ hs y hy
    simp [F, hs x hx, he.gradient_eq]
  have eq x : divergence ℝ F x = g x * (Δ f x - divergence ℝ V x) -
      (f x * Δ g x + inner ℝ (gradient g x) (V x)) := by
    have df := f1.differentiable one_ne_zero x
    have dg := g1.differentiable one_ne_zero x
    have dV := hV.differentiable one_ne_zero x
    have df' := (plane_gradient hf).differentiable one_ne_zero x
    have dg' := (plane_gradient hg).differentiable one_ne_zero x
    unfold F
    erw [divergence_sub ((dg.smul df').sub (df.smul dg')) (dg.smul dV),
      divergence_sub (dg.smul df') (df.smul dg'), plane_div_smul dg df',
      plane_div_smul df dg', plane_div_smul dg dV, plane_div_gradient hf, plane_div_gradient hg,
      real_inner_comm (gradient f x) (gradient g x)]
    ring
  have h := integral_plane_divergence hD hF hFs
  simp_rw [eq] at h
  erw [integral_sub ((hg.continuous.mul ((continuous_plane_laplacian hf).sub
    (continuous_divergence hV))).continuousOn.integrableOn_compact hD)
    (((hf.continuous.mul (continuous_plane_laplacian hg)).add
      ((plane_gradient hg).continuous.inner hV.continuous)).continuousOn.integrableOn_compact hD),
    sub_eq_zero] at h
  exact h

end FluxLimitedChemotaxis
