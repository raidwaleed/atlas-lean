/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.ParamBorsukUlam
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# Min-max values for functions with a circle symmetry

Let `U` be a real and `W` a complex inner product space of finite dimension, and let the circle act
on `U × W` by multiplication on `W`. For functions on `U × W` that the action preserves we use
families parametrized by the product of the unit ball of `U` and the unit sphere of `ℂᵏ⁺¹`, which
commute with the action and are fixed on the boundary of the ball.
-/

@[expose] public section

open Metric Set Filter Module
open scoped Topology

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/- The parameter space of the families: unit ball of `U` times unit sphere of `ℂᵏ⁺¹`. -/
noncomputable def paramSet (U : Type*) [NormedAddCommGroup U] (k : ℕ) :
    Set (U × EuclideanSpace ℂ (Fin (k + 1))) :=
  closedBall 0 1 ×ˢ sphere 0 1

/- An admissible family: continuous on the parameter space, commuting with multiplication by unit
complex numbers, and equal to `(v, s) ↦ (H v, 0)` for `‖v‖ = 1`. -/
structure IsAdmissible (H : ℝ) (k : ℕ) (g : U × EuclideanSpace ℂ (Fin (k + 1)) → U × W) :
    Prop where
  /- The family is continuous on its parameter set. -/
  continuousOn : ContinuousOn g (paramSet U k)
  /- Multiplying the complex parameter by a unit scalar multiplies only the second component of
  the image by that scalar. -/
  equivariant : ∀ q ∈ paramSet U k, ∀ z : ℂ, ‖z‖ = 1 →
    g (q.1, z • q.2) = ((g q).1, z • (g q).2)
  /- On the real unit sphere the family returns the real parameter scaled by `H`, with complex
  component zero. -/
  boundary : ∀ q ∈ paramSet U k, ‖q.1‖ = 1 → g q = (H • q.1, 0)

/- **Intersection.** For `H > 0`, every admissible family meets `{0} × N` when the complex
codimension of `N` in `W` is at most `k`. -/
theorem IsAdmissible.exists_mem {H : ℝ} (hH : 0 < H) {k : ℕ}
    {g : U × EuclideanSpace ℂ (Fin (k + 1)) → U × W} (hg : IsAdmissible H k g)
    (N : Submodule ℂ W) (hN : finrank ℂ W ≤ finrank ℂ N + k) :
    ∃ q ∈ paramSet U k, (g q).1 = 0 ∧ (g q).2 ∈ N := by
  let : InnerProductSpace ℝ Nᗮ := InnerProductSpace.complexToReal
  let n := 2 * k + 1
  have hd : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1))) = n + 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    unfold n
    omega
  have hm : finrank ℝ Nᗮ ≤ n := by
    rw [finrank_real_of_complex]
    have := N.finrank_add_finrank_orthogonal
    unfold n
    omega
  let e := (stdOrthonormalBasis ℝ U).repr
  let a := ((stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin (k + 1)))).reindex
    (finCongr hd)).repr.symm
  let b := (stdOrthonormalBasis ℝ Nᗮ).repr
  let P := Nᗮ.orthogonalProjectionOnto
  let q := fun x : EuclideanSpace ℝ (Fin (finrank ℝ U)) × EuclideanSpace ℝ (Fin (n + 1)) =>
    (e.symm x.1, a x.2)
  have hq : Set.MapsTo q (closedBall 0 1 ×ˢ sphere 0 1) (paramSet U k) := by
    intro x hx
    simpa [q, paramSet, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm] using hx
  have hc := hg.continuousOn.comp (show Continuous q by unfold q; fun_prop).continuousOn hq
  have he (v s) (hv : v ∈ closedBall 0 1) (hs : s ∈ sphere 0 1) :
      g (q (v, -s)) = ((g (q (v, s))).1, -(g (q (v, s))).2) := by
    simpa [q] using hg.equivariant (q (v, s)) (hq ⟨hv, hs⟩) (-1) (by simp)
  have hb (v s) (hv : v ∈ sphere 0 1) (hs : s ∈ sphere 0 1) :
      g (q (v, s)) = (H • e.symm v, 0) := by
    exact hg.boundary _ (hq ⟨sphere_subset_closedBall hv, hs⟩)
      (by simpa [q] using mem_sphere_zero_iff_norm.mp hv)
  obtain ⟨v, hv, s, hs, h₁, h₂⟩ := exists_zero_of_even_odd hm
    (fun x => H⁻¹ • e (g (q x)).1) (fun x => b (P (g (q x)).2))
    ((e.continuous.comp_continuousOn hc.fst).const_smul H⁻¹)
    (b.continuous.comp_continuousOn (P.continuous.comp_continuousOn hc.snd))
    (fun v hv s hs => by rw [he v s hv hs])
    (fun v hv s hs => by simp [he v s hv hs])
    (fun v hv s hs => by simp [hb v s hv hs, inv_smul_smul₀ hH.ne'])
    (fun v hv s hs => by simp [hb v s hv hs])
  refine ⟨q (v, s), hq ⟨hv, hs⟩, ?_, ?_⟩
  · simpa [hH.ne'] using h₁
  · have hp : P (g (q (v, s))).2 = 0 := b.map_eq_zero_iff.mp h₂
    simpa using (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hp)

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
