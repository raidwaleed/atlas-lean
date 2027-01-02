/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.BoundaryDifferentialForms
import MathlibExt.Geometry.BoundaryFormC1Calculus
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # Coordinate wedges and boundary tangent spaces

The exterior-power basis gives the coordinate expansion without a regularity assumption.
At a boundary point the trace theorem puts each chart's normal kernel inside the preferred
one. Both kernels have codimension one, so the inclusion is an equality.
-/

noncomputable section

namespace WantedExt.Geometry.BoundaryDifferentialFormsWanted

open Set IsManifold
open scoped Manifold ContDiff

variable {n k : ℕ}

open exteriorPower in
private theorem expand_in_wedges (A : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    A v = ∑ i : Fin k ↪o Fin n,
      A (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (i r)) * coordinateWedge i v := by
  have hsum := congrArg (alternatingMapLinearEquiv A.toAlternatingMap)
    (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.exteriorPower k).sum_repr (ιMulti ℝ k v))
  rw [map_sum, alternatingMapLinearEquiv_apply_ιMulti] at hsum
  refine hsum.symm.trans ?_
  rw [← (powersetCard.ofFinEmbEquiv (I := Fin n) (n := k)).symm.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, basis_repr_apply, ιMultiDual_apply_ιMulti,
    basis_apply, ιMulti_family, alternatingMapLinearEquiv_apply_ιMulti]
  unfold coordinateWedge
  rw [← Matrix.det_transpose]
  refine congrArg (fun x : ℝ ↦ _ * x) (congrArg Matrix.det ?_)
  ext r c
  simp [Module.Basis.coord_apply]

variable [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]

private abbrev chartNormal (e : Chart n M) (p : M) : TangentSpace (𝓡∂ n) p →ₗ[ℝ] ℝ :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) 0).comp
    (mfderiv (𝓡∂ n) (𝓡 n) (e.extend (𝓡∂ n)) p)).toLinearMap

variable {p : M} {e : Chart n M}

private theorem finrank_chartNormal_ker (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M) (hp : p ∈ e.source) :
    Module.finrank ℝ (chartNormal e p).ker = n - 1 := by
  have hchart := (isInvertible_mfderiv_extend (maximalAtlas_subset_of_le (by simp) he) hp).bijective
  have hsurj : Function.Surjective (chartNormal e p) := by
    intro a
    obtain ⟨v, hv⟩ := hchart.2 (EuclideanSpace.single 0 a)
    refine ⟨v, (congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x 0) hv).trans ?_⟩
    simp
  have hrank := (chartNormal e p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrank
  change 1 + _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) at hrank
  rw [finrank_euclideanSpace_fin] at hrank
  omega

private theorem chartNormal_ker_le_boundaryTangent [IsManifold (𝓡∂ n) ∞ M]
    (hb : (𝓡∂ n).IsBoundaryPoint p)
    (he : e ∈ maximalAtlas (𝓡∂ n) ∞ M) (hp : p ∈ e.source) :
    (chartNormal e p).ker ≤ boundaryTangent (n := n) p := by
  intro v hv
  -- The trace theorem for a single vector provides tangency, independently of the form.
  obtain ⟨ht, _⟩ := (boundaryFormC1Calculus n M).trace_coordinates 1 (fun _ ↦ 0) ⟨p, hb⟩ e he hp
    (fun _ ↦ mfderiv (𝓡∂ n) (𝓡 n) (e.extend (𝓡∂ n)) p v) (fun _ ↦ hv)
  have hvec := ht 0
  rw [mfderivWithin_congr_set (e.extend_target_eventuallyEqSet (I := 𝓡∂ n) hp)] at hvec
  rwa [← ContinuousLinearMap.comp_apply, mfderivWithin_extend_symm_comp_mfderiv_extend'
    (maximalAtlas_subset_of_le (by simp) he) hp] at hvec

/-- **Forms on a manifold with smooth boundary: coordinate expansion and boundary tangent space.**
On a smooth manifold of dimension $n$ with smooth boundary, in every chart and at every point the
local representative of a $k$-form $\alpha$ is $\sum_I a_I\,du_I$ over increasing multi-indices $I$,
with $a_I$ its value on the basis vectors $e_I$; at a boundary point the tangent space to the
boundary has dimension $n - 1$ and, in every smooth chart, consists of the vectors whose image has
normal coordinate $0$.

Mathlib's half-space has normal coordinate $0$; permuting coordinates gives Sjamaar's
last-coordinate convention. Here the dimension $n$ is positive.

Sources: R. Sjamaar, *Manifolds and Differential Forms*, revised 2017,
https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf: Theorem 7.14, Example 7.15 and
Definition 7.16 (forms as alternating maps on tangent spaces, depending smoothly on the point, and
their coordinate expansion), and §9.1 (the half-space, boundary points and the tangent space to the
boundary). The coordinate expansion is stated here for every form, without the source's smoothness;
the vanishing of a wedge containing the normal differential on boundary vectors is derived here. -/
public theorem boundaryFormCalculus (n : ℕ) [NeZero n] (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] :
    BoundaryFormCalculus n M where
  expansion _ α e z v := expand_in_wedges (chartForm α e z) v
  boundary_tangent p hb := by
    have hdim : Module.finrank ℝ (boundaryTangent (n := n) p) = n - 1 :=
      finrank_chartNormal_ker (chart_mem_maximalAtlas p) (mem_chart_source _ p)
    refine ⟨hdim, fun e he hp v ↦ ?_⟩
    have heq := Submodule.eq_of_le_of_finrank_eq (chartNormal_ker_le_boundaryTangent hb he hp)
      ((finrank_chartNormal_ker he hp).trans hdim.symm)
    exact heq.symm ▸ Iff.rfl
  normal_wedge _ i hi w hw := by
    obtain ⟨r, hr⟩ := hi
    exact Matrix.det_eq_zero_of_row_eq_zero (A := Matrix.of fun a c ↦ w c (i a)) r
      (fun c ↦ by simpa [hr] using hw c)

end WantedExt.Geometry.BoundaryDifferentialFormsWanted
