/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.Mixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A disk test on each side of the joining time

Leave one unit between the support estimate and the testing boundary.
This makes the disk weight strictly positive wherever the adjoint weight
can be nonzero. The disk is independent of the lower age.
-/

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

local notation "a₀" => FluxLimitedChemotaxis.halfAge
local notation "P₀" => FluxLimitedChemotaxis.mixed
local notation "A₀" => FluxLimitedChemotaxis.ageIntegral

/-- Radius used in the two comparisons, independent of the regularization. -/
@[expose] public noncomputable def testRadius (v T : ℝ) : ℝ :=
  max T (FluxLimitedChemotaxis.mixingRadius v) + 1

/-- The testing radius exceeds the terminal time. -/
public lemma lt_testRadius (v T : ℝ) : T < testRadius v T :=
  (le_max_left _ _).trans_lt (lt_add_one _)

variable {v γ θ T δ a b : ℝ} {f : E → ℝ}

private lemma weight_zero (hv : 0 < v) (hv' : v ≤ 1) (hγ : 0 < γ) (hd : 0 < δ)
    (θ : ℝ) (f : E → ℝ) {s : ℝ} (hs : 0 ≤ s) {x : E}
    (hx : x ∉ Metric.closedBall (0 : E) (max T (FluxLimitedChemotaxis.mixingRadius v))) :
    weight v γ θ T δ f s x = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le, max_lt_iff] at hx
  rw [weight, Pi.add_apply, FluxLimitedChemotaxis.ageIntegral_zero hv hd _ _ hx.2.le,
    transport_zero hv hv' hγ θ hs hx.1.le, add_zero]

private lemma rate_bound (hv : 0 < v) (hv' : v ≤ 1) (hθ : 0 ≤ θ) (hd : 0 < δ)
    (hf : Continuous f) (hb : ∀ y, f y ∈ Icc (0 : ℝ) (2 * θ))
    (hsupp : ∀ y ∉ Metric.closedBall (0 : E) 1, f y = 0) (γ : ℝ) {s : ℝ} (hs : s ≤ T) (x : E) :
    -(3 * θ) ≤ weightRate v γ θ T δ f s x := by
  have hi := transportRate_lower hv hv' hθ γ T s x
  have hh := (FluxLimitedChemotaxis.mixed_bounds hv (hd.trans_le (endAge_mem hv δ hs).1)
    hf hb hsupp x).2
  unfold weightRate
  split <;> linarith

/-- For speed in `(0,1]`, positive `γ` and lower age, nonnegative `θ`, and a
twice continuously differentiable terminal density in `[0,2θ]` supported in
the closed unit disk, consider a time piece in `[0,T]` whose interior avoids
the join. On the testing disk there is a common bound at least `2θ` for the
weight test conditions and the interior spatial gradient. -/
public theorem weight_test (hv : 0 < v) (hv' : v ≤ 1) (hγ : 0 < γ) (hθ : 0 ≤ θ)
    (hd : 0 < δ) (hf : ContDiff ℝ 2 f) (hb : ∀ y, f y ∈ Icc (0 : ℝ) (2 * θ))
    (hsupp : ∀ y ∉ Metric.closedBall (0 : E) 1, f y = 0) (ha : 0 ≤ a) (ht : b ≤ T)
    (hj : ∀ s ∈ Ioo a b, T - s ≠ a₀ v) :
    let d := testRadius v T
    let D := Metric.closedBall (0 : E) d
    ∃ M : ℝ, 2 * θ ≤ M ∧
      FluxLimitedChemotaxis.TestWeight D a b M (FluxLimitedChemotaxis.diskWeight d)
        (weight v γ θ T δ f) (weightRate v γ θ T δ f) ∧
      ∀ s ∈ Ioo a b, ∀ x ∈ D, ‖gradient (weight v γ θ T δ f s) x‖ ≤ M := by
  intro d D
  let K := Metric.closedBall (0 : E) (max T (FluxLimitedChemotaxis.mixingRadius v))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hD : IsCompact D := isCompact_closedBall _ _
  have hsub : K ⊆ Metric.ball (0 : E) d := Metric.closedBall_subset_ball (lt_add_one _)
  obtain ⟨c, hc, hmin⟩ := hK.exists_forall_le'
    (FluxLimitedChemotaxis.diskWeight_smooth d).continuous.continuousOn
      (fun _ hx ↦ FluxLimitedChemotaxis.diskWeight_pos (hsub hx))
  obtain ⟨A, hA⟩ := FluxLimitedChemotaxis.ageIntegral_gradient_bound hv hf hd (δ + a₀ v) hD
  obtain ⟨B, hB⟩ := transport_gradient_bound hv γ θ T hD
  let M := max (max (3 * θ) (3 * θ * T)) (max (3 * θ * T / c) (A + B))
  have hm : 3 * θ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hm' : 3 * θ * T ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hc' : 3 * θ * T ≤ M * c :=
    (div_le_iff₀ hc).mp ((le_max_left _ _).trans (le_max_right _ _))
  have h₀ : 0 ≤ M := by linarith
  have htime : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha ht
  refine ⟨M, by linarith, ⟨fun x ↦ (weight_time hv hd hf γ θ T x).mono htime,
    fun s _ ↦ weight_space hv hd hf γ θ T s, ?_, ?_,
    fun s hs ↦ weight_deriv hv hd hf γ θ (hs.2.trans_le ht) (hj s hs), ?_, ?_⟩, ?_⟩
  · intro s hs x hx
    exact weight_zero hv hv' hγ hd θ f (htime hs).1
      (fun h ↦ hx (Metric.ball_subset_closedBall (hsub h)))
  · intro s hs x _
    obtain ⟨hn, hu⟩ := weight_bounds hv hv' hγ hθ hd hf.continuous hb hsupp (htime hs) x
    refine ⟨hn, hu.trans hm', ?_⟩
    by_cases hx : x ∈ K
    · exact hu.trans (hc'.trans (mul_le_mul_of_nonneg_left (hmin x hx) h₀))
    rw [weight_zero hv hv' hγ hd θ f (htime hs).1 hx]
    exact mul_nonneg h₀ (FluxLimitedChemotaxis.diskWeight_nonneg _ _)
  · intro s hs x _
    exact (neg_le_neg hm).trans
      (rate_bound hv hv' hθ hd hf.continuous hb hsupp γ (hs.2.le.trans ht) x)
  · intro s hs
    have hp := hd.trans_le (endAge_mem hv δ (hs.2.le.trans ht)).1
    unfold weightRate
    split_ifs
    · exact (FluxLimitedChemotaxis.mixed_continuous hv hf hp).neg.add
        (transportRate_continuous hv _ _ _ _)
    exact continuous_const.add (transportRate_continuous hv _ _ _ _)
  intro s hs x hx
  rw [weight_gradient hv hd hf]
  exact (norm_add_le _ _).trans ((add_le_add
    (hA _ (endAge_mem hv δ (hs.2.le.trans ht)) x hx) (hB s x hx)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
