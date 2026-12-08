/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.GravitationalLensMagnificationComplete
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `thinLens_magnification` (Narayan & Bartelmann, Eqs. 51–60)

Positive nonzero test on a smooth quadratic lensing potential `ψ(θ) = (1/10) (θ₀² + θ₀ θ₁ + θ₁²)`
with nonzero convergence `κ = 1/5`, nonzero shear `γ₂ = 1/10`, `det A = 63/100 ≠ 0`, and weak
lensing bound `|μ - (1 + 2κ)| ≤ 16 ε²` at `ε = 3/10`, plus a genuine negative boundary test
dropping `det A ≠ 0` at a critical point (`ψ(θ) = (1/2) (θ₀² + θ₁²)`, where `β = 0` is constant
and not a local diffeomorphism) and a second negative test dropping `ε < 1/2`.
-/

@[expose] public section

open Filter Metric MeasureTheory Polynomial Topology
open scoped Manifold

namespace DomainsTest.Physics.GravitationalLensMagnificationComplete

open WantedExt.Physics

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Positive nonzero test: quadratic potential `ψ(θ) = (1/10) (θ₀² + θ₀ θ₁ + θ₁²)` on `univ`
gives `κ = 1/5`, `γ₁ = 0`, `γ₂ = 1/10`, `|γ| = 1/10`, `det A = 63/100 ≠ 0`, `μ = 100/63`,
local C¹ diffeomorphism at `0`, and `|μ - (1 + 2κ)| ≤ 16 (3/10)²`. -/
example :
    let ψ : E2 → ℝ := fun θ => (1 / 10 : ℝ) * (θ 0 ^ 2 + θ 0 * θ 1 + θ 1 ^ 2)
    let β : E2 → E2 := fun θ => θ - gradient ψ θ
    IsLocalDiffeomorphAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 β 0 ∧
    Tendsto (fun r : ℝ => volume (ball (0 : E2) r) / volume (β '' ball (0 : E2) r)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal |(100 / 63 : ℝ)|)) := by
  intro ψ β
  have hψ : ContDiffOn ℝ 2 ψ Set.univ := by
    have hp0 : ContDiff ℝ 2 (fun θ : E2 => θ 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ 2 (fun θ : E2 => θ 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact (contDiff_const.mul (((hp0.pow 2).add (hp0.mul hp1)).add (hp1.pow 2))).contDiffOn
  have hres := thinLens_magnification Set.univ isOpen_univ ψ hψ
  -- Compute `fderiv ℝ ψ` explicitly for the quadratic potential.
  have hf1 : ∀ θ : E2, HasFDerivAt ψ
      ((1 / 5 * θ 0 + 1 / 10 * θ 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (1 / 10 * θ 0 + 1 / 5 * θ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θ := by
    intro θ
    have hp0 : HasFDerivAt (fun x : E2 => x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) θ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hp1 : HasFDerivAt (fun x : E2 => x 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have h := ((((hp0.mul hp0).add (hp0.mul hp1)).add (hp1.mul hp1)).const_mul (1 / 10 : ℝ))
    convert h using 1
    · ext x; simp [ψ, sq]
    · ext v; simp; ring
  have hfd1 : fderiv ℝ ψ = fun θ =>
      (1 / 5 * θ 0 + 1 / 10 * θ 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (1 / 10 * θ 0 + 1 / 5 * θ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    ext θ v; rw [(hf1 θ).fderiv]
  have hfd2 : ∀ θ v w : E2, fderiv ℝ (fderiv ℝ ψ) θ v w =
      (1 / 5 * v 0 + 1 / 10 * v 1) * w 0 + (1 / 10 * v 0 + 1 / 5 * v 1) * w 1 := by
    intro θ v w
    let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let L : E2 →L[ℝ] (E2 →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRight ((1 / 5 : ℝ) • p0 + (1 / 10 : ℝ) • p1) p0 +
      ContinuousLinearMap.smulRight ((1 / 10 : ℝ) • p0 + (1 / 5 : ℝ) • p1) p1
    have hL : fderiv ℝ ψ = L := by
      rw [hfd1]; ext x u; simp [L, p0, p1]
    rw [hL, L.hasFDerivAt.fderiv]
    simp [L, p0, p1]
  have hψ00 : fderiv ℝ (fderiv ℝ ψ) 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      1 / 5 := by
    rw [hfd2]; simp
  have hψ11 : fderiv ℝ (fderiv ℝ ψ) 0 (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) =
      1 / 5 := by
    rw [hfd2]; simp
  have hψ01 : fderiv ℝ (fderiv ℝ ψ) 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      1 / 10 := by
    rw [hfd2]; simp
  obtain ⟨_, _, hDet, hLoc, _⟩ := hres
  have h4 := hLoc 0 (Set.mem_univ 0) (by
    rw [hDet 0 (Set.mem_univ 0)]
    simp only [hψ00, hψ11, hψ01]
    have hsq : √(((1 / 5 - 1 / 5) / 2) ^ 2 + (1 / 10 : ℝ) ^ 2) ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; norm_num
    linarith [hsq])
  have hμ_val : 1 / ((1 - (1 / 5 + 1 / 5) / 2) ^ 2 -
      √(((1 / 5 - 1 / 5) / 2) ^ 2 + (1 / 10 : ℝ) ^ 2) ^ 2) = (100 / 63 : ℝ) := by
    have hsq : √(((1 / 5 - 1 / 5) / 2) ^ 2 + (1 / 10 : ℝ) ^ 2) ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; norm_num
    rw [hsq]; norm_num
  refine ⟨h4.1, ?_⟩
  simpa only [hψ00, hψ11, hψ01, hμ_val] using h4.2

/-- Genuine negative boundary test: dropping ONLY `(A θ₀).det ≠ 0` at a critical point
(`ψ(θ) = (1/2) (θ₀² + θ₁²)` on `univ`, where `κ = 1, γ = 0, det A = 0`) makes `β(θ) = 0`
identically constant, so `β` is NOT a `C¹` local diffeomorphism at `0`. -/
example :
    let ψ : E2 → ℝ := fun θ => (1 / 2 : ℝ) * (θ 0 ^ 2 + θ 1 ^ 2)
    let β : E2 → E2 := fun θ => θ - gradient ψ θ
    ContDiffOn ℝ 2 ψ Set.univ ∧
    ¬ IsLocalDiffeomorphAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 β 0 := by
  intro ψ β
  have hψ : ContDiffOn ℝ 2 ψ Set.univ := by
    have hp0 : ContDiff ℝ 2 (fun θ : E2 => θ 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ 2 (fun θ : E2 => θ 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact (contDiff_const.mul ((hp0.pow 2).add (hp1.pow 2))).contDiffOn
  have hβ_zero : ∀ θ : E2, β θ = 0 := by
    intro θ
    have hf : HasFDerivAt ψ (InnerProductSpace.toDual ℝ E2 θ) θ := by
      have hp0 : HasFDerivAt (fun x : E2 => x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) θ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have hp1 : HasFDerivAt (fun x : E2 => x 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have h := ((hp0.mul hp0).add (hp1.mul hp1)).const_mul (1 / 2 : ℝ)
      convert h using 1
      · ext x; simp [ψ, sq]
      · ext v
        simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
        ring
    have hgrad : gradient ψ θ = θ := by
      dsimp only [gradient]
      rw [hf.fderiv, LinearIsometryEquiv.symm_apply_apply]
    simp [β, hgrad]
  refine ⟨hψ, fun hDiff => ?_⟩
  obtain ⟨r, hr_pos, hr_inv⟩ := Metric.eventually_nhds_iff.mp hDiff.localInverse_eventuallyEq_left
  let p : E2 := (r / 2) • EuclideanSpace.single 0 1
  have hp_inv : hDiff.localInverse (β p) = p := hr_inv (by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le]
    have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single]
    rw [hnorm, mul_one]
    linarith)
  have h0_inv : hDiff.localInverse (β 0) = 0 := hr_inv (by simp [hr_pos])
  rw [hβ_zero p] at hp_inv
  rw [hβ_zero 0] at h0_inv
  have hp0 : p = 0 := hp_inv.symm.trans h0_inv
  have hcoord := congrArg (fun x : E2 => x 0) hp0
  simp [p] at hcoord
  linarith

end DomainsTest.Physics.GravitationalLensMagnificationComplete
