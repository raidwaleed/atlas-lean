/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleMinMaxBasic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Invariant direction fields on a parameter space with a circle action

Let the circle act on a compact set of parameters by multiplication on the second component. On the
part where a coordinate is bounded away from zero the action has a slice, on which this coordinate
is positive. If the slice has Hausdorff dimension less than `n`, then an invariant map to `ℝⁿ` can
be moved off zero by a small invariant perturbation.
-/

@[expose] public section

open Metric Set Filter Module
open scoped Topology ContDiff ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {K : ℕ}

/- The coordinate `j` divided by its modulus. Where the coordinate is not zero this is its phase, a
complex number of absolute value one. -/
noncomputable def phase (j : Fin K) (q : U × EuclideanSpace ℂ (Fin K)) : ℂ := q.2 j / ‖q.2 j‖

omit [NormedAddCommGroup U] [InnerProductSpace ℝ U] in
/- The phase of a nonzero complex coordinate has norm one. -/
theorem norm_phase {j : Fin K} {q : U × EuclideanSpace ℂ (Fin K)} (hq : q.2 j ≠ 0) :
    ‖phase j q‖ = 1 := by
  simp [phase, hq]

omit [NormedAddCommGroup U] [InnerProductSpace ℝ U] in
/- Multiplying all complex coordinates by a unit scalar multiplies each phase by that scalar. -/
theorem phase_phaseMul {j : Fin K} (q : U × EuclideanSpace ℂ (Fin K)) {z : ℂ} (hz : ‖z‖ = 1) :
    phase j (phaseMul z q) = z * phase j q := by
  simp [phase, phaseMul, hz, mul_div_assoc]

omit [NormedAddCommGroup U] [InnerProductSpace ℝ U] in
/- Two successive actions on the complex factor act by the product of the scalars. -/
theorem phaseMul_phaseMul (z z' : ℂ) (y : U × W) :
    phaseMul z (phaseMul z' y) = phaseMul (z * z') y := by
  simp [phaseMul, smul_smul]

omit [NormedAddCommGroup U] [InnerProductSpace ℝ U] in
/- The scalar one acts as the identity on the product. -/
theorem phaseMul_one (y : U × W) : phaseMul 1 y = y := by
  simp [phaseMul]

/- The complex conjugate of a unit scalar is its left inverse. -/
theorem conj_mul_self_of_norm {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

/- The complex conjugate of a unit scalar is its right inverse. -/
theorem mul_conj_self_of_norm {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [mul_comm, conj_mul_self_of_norm hz]

omit [InnerProductSpace ℝ U] in
/- The phase of a coordinate is continuous on any set where that coordinate never vanishes. -/
theorem continuousOn_phase (j : Fin K) {S : Set (U × EuclideanSpace ℂ (Fin K))}
    (hS : ∀ q ∈ S, q.2 j ≠ 0) : ContinuousOn (phase (U := U) j) S := by
  have h1 : Continuous fun q : U × EuclideanSpace ℂ (Fin K) ↦ q.2 j := by fun_prop
  refine h1.continuousOn.div (Complex.continuous_ofReal.comp h1.norm).continuousOn fun q hq ↦ ?_
  simpa using hS q hq

omit [InnerProductSpace ℝ U] in
/- Acting on a continuous pair by a continuous complex scalar gives a continuous pair on the same
set. -/
theorem ContinuousOn.phaseMul {X : Type*} [TopologicalSpace X] {S : Set X} {a : X → ℂ}
    {g : X → U × W} (ha : ContinuousOn a S) (hg : ContinuousOn g S) :
    ContinuousOn (fun q ↦ phaseMul (a q) (g q)) S :=
  hg.fst.prodMk (ha.smul hg.snd)

/- **Invariant directions.** Let `P` be a compact invariant set of parameters such that the points
of `P` with a real coordinate `j` form a set of Hausdorff dimension less than `n`. For an invariant
map `Φ` to `ℝⁿ`, continuous on the part of `P` where the coordinate `j` has modulus at least `c₀`,
there is on this part an invariant continuous field of unit vectors `ν` with `⟪Φ, ν⟫ ≥ -η`. -/
theorem exists_unit_direction [FiniteDimensional ℝ U] {P : Set (U × EuclideanSpace ℂ (Fin K))}
    (hP : IsCompact P) (hPinv : ∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → phaseMul z q ∈ P) {n : ℕ} {j : Fin K}
    (hdim : dimH (P ∩ {q | (q.2 j).im = 0}) < n) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {Φ : U × EuclideanSpace ℂ (Fin K) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContinuousOn Φ (P ∩ {q | c₀ ≤ ‖q.2 j‖}))
    (hΦinv : ∀ q ∈ P ∩ {q | c₀ ≤ ‖q.2 j‖}, ∀ z : ℂ, ‖z‖ = 1 → Φ (phaseMul z q) = Φ q) {η : ℝ}
    (hη : 0 < η) :
    ∃ ν : U × EuclideanSpace ℂ (Fin K) → EuclideanSpace ℝ (Fin n),
      ContinuousOn ν (P ∩ {q | c₀ ≤ ‖q.2 j‖}) ∧
      (∀ q ∈ P ∩ {q | c₀ ≤ ‖q.2 j‖}, ∀ z : ℂ, ‖z‖ = 1 → ν (phaseMul z q) = ν q) ∧
      (∀ q ∈ P ∩ {q | c₀ ≤ ‖q.2 j‖}, ‖ν q‖ = 1) ∧
      ∀ q ∈ P ∩ {q | c₀ ≤ ‖q.2 j‖}, -η ≤ inner ℝ (Φ q) (ν q) := by
  set S := P ∩ {q : U × EuclideanSpace ℂ (Fin K) | c₀ ≤ ‖q.2 j‖} with hS
  set D := S ∩ {q : U × EuclideanSpace ℂ (Fin K) | (q.2 j).im = 0} with hD
  have hcoord : Continuous fun q : U × EuclideanSpace ℂ (Fin K) ↦ q.2 j := by fun_prop
  have hSc : IsClosed S := hP.isClosed.inter (isClosed_le continuous_const hcoord.norm)
  have hDc : IsClosed D :=
    hSc.inter (isClosed_eq (Complex.continuous_im.comp hcoord) continuous_const)
  have hS0 : ∀ q ∈ S, q.2 j ≠ 0 := fun q hq ↦ norm_pos_iff.1 (hc₀.trans_le hq.2)
  -- the point of the slice on an orbit
  set σ : U × EuclideanSpace ℂ (Fin K) → U × EuclideanSpace ℂ (Fin K) :=
    fun q ↦ phaseMul (conj (phase j q)) q with hσ
  have hz : ∀ q ∈ S, ‖conj (phase j q)‖ = 1 := fun q hq ↦ by
    rw [RCLike.norm_conj, norm_phase (hS0 q hq)]
  have hσS : ∀ q ∈ S, σ q ∈ S := fun q hq ↦ by
    refine ⟨hPinv q hq.1 _ (hz q hq), ?_⟩
    have h1 : ‖(σ q).2 j‖ = ‖q.2 j‖ := by
      simp only [hσ, phaseMul, PiLp.smul_apply, norm_smul, hz q hq, one_mul]
    change c₀ ≤ ‖(σ q).2 j‖
    rw [h1]
    exact hq.2
  have hσD : ∀ q ∈ S, σ q ∈ D := fun q hq ↦ by
    refine ⟨hσS q hq, ?_⟩
    have h1 : (σ q).2 j = ((‖q.2 j‖ : ℝ) : ℂ) := by
      have h0 : (‖q.2 j‖ : ℂ) ≠ 0 := by simpa using hS0 q hq
      simp only [hσ, phaseMul, PiLp.smul_apply, smul_eq_mul, phase, map_div₀, Complex.conj_ofReal]
      rw [div_mul_eq_mul_div, div_eq_iff h0, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    change ((σ q).2 j).im = 0
    rw [h1, Complex.ofReal_im]
  have hσc : ContinuousOn σ S :=
    ContinuousOn.phaseMul (Complex.continuous_conj.comp_continuousOn (continuousOn_phase j hS0))
      continuousOn_id
  have hσinv : ∀ q ∈ S, ∀ z : ℂ, ‖z‖ = 1 → σ (phaseMul z q) = σ q := fun q hq z hz' ↦ by
    simp only [hσ]
    rw [phase_phaseMul q hz', phaseMul_phaseMul, map_mul, mul_right_comm, conj_mul_self_of_norm hz',
      one_mul]
  -- a smooth map close to `Φ` on the slice
  obtain ⟨Φe, hΦe⟩ := ContinuousMap.exists_restrict_eq hDc
    ⟨D.domRestrict Φ, (hΦ.mono inter_subset_left).domRestrict⟩
  have hΦe' : ∀ q ∈ D, Φe q = Φ q := fun q hq ↦ congrArg (fun F ↦ F ⟨q, hq⟩) hΦe
  obtain ⟨g, hg1, hg2, -⟩ := Φe.continuous.exists_contDiff_approx 1 (ε := fun _ ↦ η / 2)
    continuous_const fun _ ↦ half_pos hη
  have hdimg : dimH (g '' D) < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    refine lt_of_le_of_lt (hg1.differentiable (by simp)).differentiableOn.dimH_image_le
      (lt_of_le_of_lt (dimH_mono ?_) hdim)
    exact fun q hq ↦ ⟨hq.1.1, hq.2⟩
  obtain ⟨T, hT, hT'⟩ := (dense_compl_of_dimH_lt_finrank hdimg).exists_mem_open isOpen_ball
    ⟨0, mem_ball_self (half_pos hη)⟩
  set Ψ : U × EuclideanSpace ℂ (Fin K) → EuclideanSpace ℝ (Fin n) := fun q ↦ g (σ q) - T with hΨ
  have hΨ0 : ∀ q ∈ S, Ψ q ≠ 0 := fun q hq h ↦ hT ⟨σ q, hσD q hq, sub_eq_zero.1 h⟩
  have hΨc : ContinuousOn Ψ S :=
    (hg1.continuous.comp_continuousOn hσc).sub continuousOn_const
  have hΨΦ : ∀ q ∈ S, ‖Φ q - Ψ q‖ ≤ η := fun q hq ↦ by
    have h1 : Φe (σ q) = Φ q := by
      rw [hΦe' _ (hσD q hq)]
      exact hΦinv q hq _ (hz q hq)
    have h2 := hg2 (σ q)
    rw [h1, dist_comm, dist_eq_norm] at h2
    have h3 : ‖T‖ < η / 2 := by simpa using hT'
    calc ‖Φ q - Ψ q‖ = ‖(Φ q - g (σ q)) + T‖ := by simp only [hΨ]; congr 1; abel
      _ ≤ ‖Φ q - g (σ q)‖ + ‖T‖ := norm_add_le _ _
      _ ≤ η := by linarith
  refine ⟨fun q ↦ (‖Ψ q‖)⁻¹ • Ψ q, ?_, fun q hq z hz' ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · exact (hΨc.norm.inv₀ fun q hq ↦ norm_ne_zero_iff.2 (hΨ0 q hq)).smul hΨc
  · simp only [hΨ, hσinv q hq z hz']
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hΨ0 q hq))]
  · have hn : ‖Ψ q‖ ≠ 0 := norm_ne_zero_iff.2 (hΨ0 q hq)
    have h1 : inner ℝ (Φ q) ((‖Ψ q‖)⁻¹ • Ψ q) =
        inner ℝ (Φ q - Ψ q) ((‖Ψ q‖)⁻¹ • Ψ q) + ‖Ψ q‖ := by
      rw [inner_sub_left, real_inner_smul_right (Ψ q) (Ψ q), real_inner_self_eq_norm_sq]
      field_simp
      ring
    have h2 := abs_real_inner_le_norm (Φ q - Ψ q) ((‖Ψ q‖)⁻¹ • Ψ q)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn, mul_one] at h2
    rw [h1]
    linarith [(abs_le.1 h2).1, hΨΦ q hq, norm_nonneg (Ψ q)]

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
