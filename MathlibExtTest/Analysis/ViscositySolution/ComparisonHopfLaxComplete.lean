/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ViscositySolution.ComparisonHopfLaxComplete
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for `MathlibExt.Analysis.ViscositySolution.ComparisonHopfLaxComplete`

Positive nonzero test on `E = ℝ` with quadratic superlinear Hamiltonian `H(p) = (1 / 2) * (p 1) ^ 2`
and bounded 1-Lipschitz initial datum `g(x) = max (-1) (min 1 x)`, verifying that the Hopf–Lax
function `u` is a viscosity solution of `u_t + (1 / 2) (u_x)^2 = 0` on `ℝ × (0, ∞)`, satisfies
`u(1, 1) = 1 / 2 ≠ 0`, and converges to `g(1) = 1` as `(x', t) → (1, 0⁺)`; plus a genuine negative
boundary test dropping ONLY superlinearity (`H = 0`), where `u(x, t) = -1` on `ℝ × (0, ∞)` and
fails to converge to `g(1) = 1`.
-/

open Filter Topology Set
open MathlibExt.Analysis.ViscositySolution
open MathlibExt.Analysis.ViscositySolutionWanted

namespace MathlibExtTest.Analysis.ViscositySolution.ComparisonHopfLaxComplete

private lemma norm_clm_real (p : ℝ →L[ℝ] ℝ) : ‖p‖ = |p 1| := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound p (abs_nonneg _) fun x => ?_
    have hx : p x = x * p 1 := by
      have := p.map_smul x (1 : ℝ)
      simpa [smul_eq_mul, mul_one] using this
    rw [hx, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
  · have h := p.le_opNorm (1 : ℝ)
    simpa [Real.norm_eq_abs] using h

private lemma lipschitz_clamp : LipschitzWith 1 (fun x : ℝ => max (-1 : ℝ) (min 1 x)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : |min (1 : ℝ) x - min 1 y| ≤ |x - y| := by
    rw [abs_le]
    rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy <;>
      simp [hx, hy] <;>
      constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y), abs_nonneg (x - y)]
  have h2 : ∀ a b : ℝ, |max (-1 : ℝ) a - max (-1 : ℝ) b| ≤ |a - b| := fun a b => by
    rw [abs_le]
    rcases le_total (-1 : ℝ) a with ha | ha <;> rcases le_total (-1 : ℝ) b with hb | hb <;>
      simp [ha, hb] <;>
      constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b), abs_nonneg (a - b)]
  exact (h2 (min 1 x) (min 1 y)).trans h1

private lemma bounded_clamp : ∀ x : ℝ, |max (-1 : ℝ) (min 1 x)| ≤ 1 := fun x => by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Positive nonzero test: for `H(p) = (1 / 2) * (p 1) ^ 2` and `g(x) = max (-1) (min 1 x)` on
`E = ℝ`, `hopfLax_isViscositySolution` yields a viscosity solution `u` on `ℝ × (0, ∞)` with
exact nonzero value `u(1, 1) = 1 / 2` and initial trace `u(x', t) → 1 = g(1)`. -/
example :
    let H : (ℝ →L[ℝ] ℝ) → ℝ := fun p => (1 / 2 : ℝ) * (p 1) ^ 2
    let g : ℝ → ℝ := fun x => max (-1 : ℝ) (min 1 x)
    let L : ℝ → ℝ := fun v => ⨆ p : ℝ →L[ℝ] ℝ, (p v - H p)
    let u : ℝ × ℝ → ℝ := fun q => ⨅ y : ℝ, (q.2 * L (q.2⁻¹ • (q.1 - y)) + g y)
    IsViscositySolution (fun _ _ p => p (0, 1) + H (p.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)))
        (univ ×ˢ Ioi 0) u ∧
      u (1, 1) = 1 / 2 ∧
      Tendsto u (𝓝[univ ×ˢ Ioi 0] (1, 0)) (𝓝 1) := by
  intro H g L u
  have hconv : ConvexOn ℝ univ H := by
    refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab => ?_⟩
    simp only [H, add_apply, smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (p₁ 1 - p₂ 1), mul_nonneg ha hb]
  have hsuper : Tendsto (fun p : ℝ →L[ℝ] ℝ => H p / ‖p‖) (cocompact (ℝ →L[ℝ] ℝ)) atTop := by
    rw [tendsto_atTop]
    intro R
    rw [Filter.Eventually, Filter.mem_cocompact']
    refine ⟨Metric.closedBall (0 : ℝ →L[ℝ] ℝ) (max (2 * R) 1), isCompact_closedBall _ _, ?_⟩
    intro p hp
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hp
    have hnorm : ‖p‖ ≤ max (2 * R) 1 := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < ‖p‖ := lt_of_lt_of_le (by positivity) hlt.le
      have heq : H p / ‖p‖ = (1 / 2 : ℝ) * ‖p‖ := by
        dsimp only [H]
        rw [norm_clm_real p, ← sq_abs (p 1)]
        have habs : |p 1| ≠ 0 := by rw [← norm_clm_real]; exact hpos.ne'
        field_simp [habs]
      rw [heq] at hp
      linarith [le_max_left (2 * R) 1]
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
  obtain ⟨hvisc, hinit⟩ := hopfLax_isViscositySolution H hconv hsuper g
    ⟨1, lipschitz_clamp⟩ ⟨1, bounded_clamp⟩
  -- Compute L v = (1 / 2) * v ^ 2
  have hL_eq : ∀ v : ℝ, L v = (1 / 2 : ℝ) * v ^ 2 := fun v => by
    apply le_antisymm
    · refine ciSup_le fun p => ?_
      have hpv : p v = v * p 1 := by
        have := p.map_smul v (1 : ℝ)
        simpa [smul_eq_mul, mul_one] using this
      dsimp only [H]
      rw [hpv]
      nlinarith [sq_nonneg (p 1 - v)]
    · have hbdd : BddAbove (range fun p : ℝ →L[ℝ] ℝ => p v - H p) := by
        refine ⟨(1 / 2 : ℝ) * v ^ 2, ?_⟩
        rintro _ ⟨p, rfl⟩
        have hpv : p v = v * p 1 := by
          have := p.map_smul v (1 : ℝ)
          simpa [smul_eq_mul, mul_one] using this
        dsimp only [H]
        rw [hpv]
        nlinarith [sq_nonneg (p 1 - v)]
      have hle := le_ciSup hbdd (v • ContinuousLinearMap.id ℝ ℝ)
      simp only [H, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at hle
      linarith
  -- Compute u (1, 1) = 1 / 2 (minimized at y = 0)
  have hu11 : u (1, 1) = 1 / 2 := by
    apply le_antisymm
    · have hbdd : BddBelow (range fun y : ℝ =>
          (1 : ℝ) * L ((1 : ℝ)⁻¹ • (1 - y)) + g y) := by
        refine ⟨-1, ?_⟩
        rintro _ ⟨y, rfl⟩
        dsimp only
        rw [hL_eq]
        have hg : -1 ≤ g y := (abs_le.mp (bounded_clamp y)).1
        nlinarith [sq_nonneg ((1 : ℝ)⁻¹ • (1 - y))]
      have hle := ciInf_le hbdd (0 : ℝ)
      have hval : (1 : ℝ) * L ((1 : ℝ)⁻¹ • (1 - (0 : ℝ))) + g 0 = 1 / 2 := by
        rw [hL_eq]
        have hg0 : g 0 = 0 := by simp [g]
        simp only [inv_one, one_smul, sub_zero, one_mul, hg0, add_zero]
        norm_num
      exact hle.trans_eq hval
    · refine le_ciInf fun y => ?_
      rw [hL_eq]
      simp only [inv_one, one_smul, one_mul]
      dsimp only [g]
      rcases le_total 1 y with hy1 | hy1
      · rw [min_eq_left hy1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        nlinarith [sq_nonneg (1 - y)]
      · rw [min_eq_right hy1]
        rcases le_total (-1 : ℝ) y with hy2 | hy2
        · rw [max_eq_right hy2]
          nlinarith [sq_nonneg y]
        · rw [max_eq_left hy2]
          nlinarith
  have hg1 : g 1 = 1 := by simp [g]
  have hinit1 := hinit 1
  rw [hg1] at hinit1
  exact ⟨hvisc, hu11, hinit1⟩

/-- Genuine negative boundary test: dropping ONLY superlinearity by setting `H = 0` (convex on
`univ`, with the same bounded 1-Lipschitz `g(x) = max (-1) (min 1 x)`): for every `v ≠ 0`,
`p ↦ p v` is unbounded above so the real-valued `sSup` collapses to `L v = 0`, giving
`u(x, t) = -1` for all `(x, t) ∈ ℝ × (0, ∞)`, which fails to converge to `g(1) = 1`. -/
example :
    let H : (ℝ →L[ℝ] ℝ) → ℝ := fun _ => 0
    let g : ℝ → ℝ := fun x => max (-1 : ℝ) (min 1 x)
    let L : ℝ → ℝ := fun v => ⨆ p : ℝ →L[ℝ] ℝ, (p v - H p)
    let u : ℝ × ℝ → ℝ := fun q => ⨅ y : ℝ, (q.2 * L (q.2⁻¹ • (q.1 - y)) + g y)
    ConvexOn ℝ univ H ∧
      ¬ Tendsto u (𝓝[univ ×ˢ Ioi 0] (1, 0)) (𝓝 (g 1)) := by
  intro H g L u
  have hconv : ConvexOn ℝ univ H := convexOn_const 0 convex_univ
  refine ⟨hconv, ?_⟩
  have hL_zero : ∀ v : ℝ, L v = 0 := fun v => by
    by_cases hv : v = 0
    · subst hv; simp [L, H]
    · apply Real.sSup_of_not_bddAbove
      rintro ⟨B, hB⟩
      have hmem : ((B + 1) / v) * v ∈ range fun p : ℝ →L[ℝ] ℝ => p v - H p := by
        refine ⟨((B + 1) / v) • ContinuousLinearMap.id ℝ ℝ, ?_⟩
        simp [H, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      have hle := hB hmem
      rw [div_mul_cancel₀ _ hv] at hle
      linarith
  have hu_const : ∀ q : ℝ × ℝ, u q = -1 := fun q => by
    apply le_antisymm
    · have hbdd : BddBelow (range fun y : ℝ => q.2 * L (q.2⁻¹ • (q.1 - y)) + g y) := by
        refine ⟨-1, ?_⟩
        rintro _ ⟨y, rfl⟩
        dsimp only
        rw [hL_zero, mul_zero, zero_add]
        exact (abs_le.mp (bounded_clamp y)).1
      have hle := ciInf_le hbdd (-1 : ℝ)
      rw [hL_zero, mul_zero, zero_add] at hle
      have hgm1 : g (-1) = -1 := by simp [g]
      rwa [hgm1] at hle
    · refine le_ciInf fun y => ?_
      rw [hL_zero, mul_zero, zero_add]
      exact (abs_le.mp (bounded_clamp y)).1
  intro htend
  have hconst_tend : Tendsto u (𝓝[univ ×ˢ Ioi (0 : ℝ)] (1, 0)) (𝓝 (-1 : ℝ)) := by
    have hfun : u = fun _ => (-1 : ℝ) := funext hu_const
    rw [hfun]
    exact tendsto_const_nhds
  have : NeBot (𝓝[univ ×ˢ Ioi (0 : ℝ)] ((1 : ℝ), (0 : ℝ))) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact Filter.prod_neBot.mpr ⟨inferInstance, nhdsWithin_Ioi_neBot (le_refl 0)⟩
  have heq : g 1 = -1 := tendsto_nhds_unique htend hconst_tend
  have hg1 : g 1 = 1 := by simp [g]
  linarith

end MathlibExtTest.Analysis.ViscositySolution.ComparisonHopfLaxComplete
