/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Elliptic.Box

@[expose] public noncomputable section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic

open MeasureTheory ProbabilityTheory Filter Set Topology Metric Matrix Real
open scoped NNReal ENNReal Matrix.Norms.Operator
open MathlibExt.Probability.Diffusion.Frozen

variable {n : ℕ} {d : EcologicalCoefficients n 1}

local notation "V" => Fin n → ℝ
local notation "X" => State n 1
local notation "M" => Matrix (Fin n) (Fin n) ℝ

/- The entries are polynomials in the densities and the per-capita amplitudes.
   Work with the operator norm used in the Gaussian bounds. -/
private theorem cov_lip (hd : Regular d) {S : Set (V)} (hk : IsCompact S) :
    ∃ L, LipschitzOnWith L (cov d ∘ point) S := by
  let g := fun (v : V) (i : Fin n) => d.g i (point v)
  have hi (i : Fin n) : ∃ L, LipschitzOnWith L (fun v => g v i) S :=
    ((hd.noise i 0).comp clip_lip.locallyLipschitz).locallyLipschitzOn
      |>.exists_lipschitzOnWith_of_compact hk
  choose L hL using hi
  have hg : LipschitzOnWith (∑ i, L i) g S := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    exact ((hL i).dist_le_mul u hu v hv).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr
      (Finset.single_le_sum (f := L) (fun _ _ => bot_le) (Finset.mem_univ i))) dist_nonneg)
  have hv : LipschitzWith 1 (vec ∘ point (n := n)) := by
    exact LipschitzWith.of_dist_le_mul fun u w => clip_lip.dist_le_mul u w
  let B := fun (p : (V) × (V)) (i j : Fin n) =>
    p.1 i * p.1 j * p.2 i * p.2 j * (d.Γ.transpose * d.Γ) i j
  let E := (Matrix.ofLinearEquiv ℝ : (Fin n → Fin n → ℝ) ≃ₗ[ℝ] M).toLinearMap.toContinuousLinearMap
  have hB : ContDiff ℝ 1 B := by unfold B; fun_prop
  have he := (E.contDiff.comp hB).locallyLipschitz
  have hq := (hv.lipschitzOnWith (s := S)).prodMk hg
  obtain ⟨L', hL'⟩ := he.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hk.image_of_continuousOn hq.continuousOn)
  let q := fun u => ((vec ∘ point) u, g u)
  have e : cov d ∘ point = (E ∘ B) ∘ q := by rfl
  rw [e]
  exact ⟨_, hL'.comp hq (mapsTo_image q S)⟩

private theorem retract (v : V) {R : ℝ} (hR : 0 ≤ R) :
    ∃ q : (V) → (V), LipschitzWith 1 q ∧
      (∀ z, q z ∈ closedBall v R) ∧ EqOn q id (closedBall v R) := by
  let q := fun (z : V) (i : Fin n) => min (v i + R) (max (v i - R) (z i))
  have hq : LipschitzWith 1 q := by
    refine LipschitzWith.of_dist_le_mul fun u w => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have h : |u i - w i| ≤ ‖u - w‖ := norm_le_pi_norm (u - w) i
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp)
      ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) h)))
  refine ⟨q, hq, ?_, ?_⟩
  · intro z
    rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR]
    intro i
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    have a : v i - R ≤ q z i := le_min (by linarith) (le_max_left _ _)
    have b : q z i ≤ v i + R := min_le_left _ _
    constructor <;> linarith
  · intro z hz
    rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR] at hz
    funext i
    obtain ⟨hi, hi'⟩ := abs_le.mp (show |z i - v i| ≤ R from hz i)
    exact (congrArg (min (v i + R)) (max_eq_right (by linarith : v i - R ≤ z i))).trans
      (min_eq_right (by linarith))

/- For nondegenerate noise the covariance on a box of positive densities extends to a Lipschitz
   field on the whole space, with values in one compact set of positive definite matrices. -/
theorem extend (hd : Regular d) (h : d.Nondegenerate) {v : V} {R : ℝ} (hR : 0 ≤ R)
    (hp : ∀ z ∈ closedBall v R, ∀ i, 0 < z i) :
    ∃ (a : (V) → M) (S : Set (M)) (L : ℝ),
      IsCompact S ∧ (∀ A ∈ S, A.PosDef) ∧ (∀ w, a w ∈ S) ∧ 0 ≤ L ∧
      (∀ w y, ‖a w - a y‖ ≤ L * ‖w - y‖) ∧
      ∀ z : X, vec z ∈ closedBall v R → a (vec z) = cov d z := by
  obtain ⟨q, hq, hmem, he⟩ := retract v hR
  have hk := isCompact_closedBall v R
  obtain ⟨L, hl⟩ := cov_lip hd hk
  refine ⟨cov d ∘ point ∘ q, (cov d ∘ point) '' closedBall v R, L,
    hk.image_of_continuousOn hl.continuousOn, ?_, fun z => mem_image_of_mem _ (hmem z),
    L.coe_nonneg, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    apply cov_pos h (z := point w)
    intro i
    simpa [vec, coords, point] using hp w hw i
  · intro w y
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hl.dist_le_mul _ (hmem w) _ (hmem y)).trans (mul_le_mul_of_nonneg_left
      (hq.dist_le_mul w y |>.trans_eq (by simp)) L.coe_nonneg)
  · intro z hz
    simp only [Function.comp_apply, he hz, id_eq, point_vec]

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic
