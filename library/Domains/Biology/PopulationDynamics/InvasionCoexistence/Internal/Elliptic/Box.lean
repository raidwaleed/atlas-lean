/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Semigroup
public import MathlibExt.Probability.Diffusion.Smoothing

/-!
# Interior boxes in density coordinates

A compact subset of the interior fits in a single sup-norm ball with a larger
concentric ball still in the interior. Thus we can work in the original variables:
only on the larger ball do we need positive definiteness of the scaled covariance.
-/

@[expose] public noncomputable section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic

open MeasureTheory ProbabilityTheory Filter Set Topology Metric Matrix Real
open scoped NNReal ENNReal Matrix.Norms.Operator
open MathlibExt.Probability.Diffusion.Frozen

variable {n : ℕ} {d : EcologicalCoefficients n 1}

local notation "V" => Fin n → ℝ
local notation "X" => State n 1
local notation "M" => Matrix (Fin n) (Fin n) ℝ

def vec (z : X) : V := coords z.1

def point (v : V) : X := (fun i => (v i).toNNReal, 0)

theorem point_vec (z : X) : point (vec z) = z := by
  ext i <;> simp [point, vec, coords]

theorem continuous_vec : Continuous (vec (n := n)) := continuous_coords.comp continuous_fst

theorem clip_lip : LipschitzWith 1 (fun v : V => fun i => (v i).toNNReal) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact (Real.lipschitzWith_toNNReal.dist_le_mul (u i) (v i)).trans (by
    simpa using dist_le_pi_dist u v i)

theorem continuous_point : Continuous (point (n := n)) :=
  clip_lip.continuous.prodMk continuous_const

def cov (d : EcologicalCoefficients n 1) (z : X) : M := fun i j =>
  (z.1 i : ℝ) * (z.1 j : ℝ) * d.g i z * d.g j z * (d.Γ.transpose * d.Γ) i j

theorem continuous_cov (hd : Regular d) : Continuous (cov d) := by
  have hg := hd.continuous_noise
  apply continuous_matrix
  intro i j
  unfold cov
  fun_prop

theorem cov_pos (h : d.Nondegenerate) {z : X} (hz : ∀ i, 0 < vec z i) :
    (cov d z).PosDef := by
  have hm := Matrix.PosDef.diagonal hz
  have hp := (h z).conjTranspose_mul_mul_same hm.mulVec_injective
  rw [hm.isHermitian.eq] at hp
  convert hp using 1
  ext i j
  rw [Matrix.mul_diagonal]
  erw [Matrix.diagonal_mul]
  unfold cov vec coords
  ring

/- A compact set of positive populations admits nested boxes. -/
theorem boxes [Nonempty (Fin n)] {C : Set (X)} (hc : IsCompact C) (hi : C ⊆ inner n 1) :
    ∃ (v : V) (R R' : ℝ), 0 < R ∧ R < R' ∧ (∀ z ∈ C, vec z ∈ closedBall v R) ∧
      ∀ w ∈ closedBall v R', ∀ i, 0 < w i := by
  obtain ⟨δ, hδ, h⟩ := exists_floor hc hi
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuousOn continuous_vec.continuousOn
  let R := |B| + 1
  have hr : 0 < R := by unfold R; positivity
  let v : V := fun _ => R + δ
  refine ⟨v, R, R + δ / 2, hr, by linarith, ?_, ?_⟩
  · intro z hz
    rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
    intro i
    have e : vec z i ≤ B := (le_abs_self _).trans ((norm_le_pi_norm (vec z) i).trans (hb z hz))
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    dsimp [v, R]
    constructor <;> linarith [show δ ≤ vec z i from h z hz i, le_abs_self B]
  · intro w hw i
    rw [mem_closedBall, dist_eq_norm] at hw
    have e : |w i - (R + δ)| ≤ R + δ / 2 := (norm_le_pi_norm (w - v) i).trans hw
    linarith [(abs_le.mp e).1]

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic
