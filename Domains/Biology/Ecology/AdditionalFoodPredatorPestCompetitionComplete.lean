/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetition
import MathlibExt.Analysis.Calculus.GreensTheorem
import MathlibExt.Dynamics.PoincareBendixson
import MathlibExt.Topology.Geometric.JordanCurve
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global dynamics of the additional-food predator–pest model with competition

Proves the three global dynamical theorems of Parshad, Wickramasooriya, Antwi-Fordjour and
Banerjee (Internat. J. Bifur. Chaos 33 (2023) 2350034, arXiv:2208.00153v1, Section 5.1,
Theorems 5.6 and 5.7):

* `eq_of_periodic`: Dulac's criterion with multiplier `1 / (x y)` rules out non-constant periodic
  orbits in `(0, ∞)²` when `c > 1 / (2 ξ (1 + α ξ))` (via `jordan_curve_separation` and
  `MetaMathlibExt.greens_theorem`).
* `tendsto_interiorEquilibrium`: global attraction of a unique interior equilibrium `E` when
  `c > c₃*` and `c > 1 / (2 ξ (1 + α ξ))` (via `poincare_bendixson`, `eq_of_periodic`, backward
  invariance ruling out `(0, y*) ∈ ω(z)`, and a local Liénard Lyapunov function proving Lyapunov
  stability of `E`).
* `tendsto_pestFree`: global attraction of the pest-free state `(0, y*)` when `γ > 1 + α ξ` and
  `c < c₁*` (via `poincare_bendixson`, a second-derivative obstruction at `min x` ruling out
  periodic orbits, and `isLocallyExponentiallyStable_pestFree`).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.AdditionalFoodPredatorPestCompetitionWanted

open Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetition (Params)
open MathlibExt.Analysis.ODE (IsForwardSolution)
open Filter Topology Set MeasureTheory

/-! ## Section 1: Regularity, `C¹` global extension, and ODE uniqueness -/

section Regularity

private lemma one_add_mul_pos (p : Params) : 0 < 1 + p.α * p.ξ := by
  have := mul_nonneg p.α_nonneg p.ξ_nonneg
  linarith

/-- Smooth `C¹` positive extension of `x ↦ 1 + α ξ + x` from `[0, ∞)` to all of `ℝ`. -/
private noncomputable def extDenom (p : Params) (x : ℝ) : ℝ :=
  let D := 1 + p.α * p.ξ
  if 0 ≤ x then D + x else D / 2 + (D / 2) * Real.exp (2 * x / D)

private lemma extDenom_eq_of_nonneg (p : Params) {x : ℝ} (hx : 0 ≤ x) :
    extDenom p x = 1 + p.α * p.ξ + x := by
  simp [extDenom, hx]

private lemma extDenom_pos (p : Params) (x : ℝ) : 0 < extDenom p x := by
  have hD : 0 < 1 + p.α * p.ξ := one_add_mul_pos p
  unfold extDenom
  dsimp only
  split_ifs with hx
  · linarith
  · positivity

private lemma hasDerivAt_extDenom (p : Params) (x : ℝ) :
    HasDerivAt (extDenom p)
      (if 0 ≤ x then (1 : ℝ) else Real.exp (2 * x / (1 + p.α * p.ξ))) x := by
  set D : ℝ := 1 + p.α * p.ξ
  have hD : 0 < D := one_add_mul_pos p
  have hright : ∀ u : ℝ, HasDerivAt (fun t => D + t) 1 u := fun u =>
    (hasDerivAt_id u).const_add D
  have hleft : ∀ u : ℝ, HasDerivAt (fun t => D / 2 + (D / 2) * Real.exp (2 * t / D))
      (Real.exp (2 * u / D)) u := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t / D) (2 / D) u := by
      have := ((hasDerivAt_id u).const_mul (2 : ℝ)).div_const D
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (2 * t / D))
        (Real.exp (2 * u / D) * (2 / D)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (2 * u / D)).comp u h1
    have h3 := (h2.const_mul (D / 2)).const_add (D / 2)
    refine h3.congr_deriv ?_
    field_simp [hD.ne']
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_right (not_le.mpr hx)]
    have hev : extDenom p =ᶠ[𝓝 x] fun t => D / 2 + (D / 2) * Real.exp (2 * t / D) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      simp [extDenom, D, not_le.mpr ht]
    exact (hleft x).congr_of_eventuallyEq hev
  · rw [ite_eq_left le_rfl]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hR : Tendsto (fun t : ℝ => t⁻¹ • (extDenom p (0 + t) - extDenom p 0)) (𝓝[>] 0) (𝓝 1) := by
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp (hright 0)
      refine (h1.mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [extDenom, D, ht.le]
    have hL : Tendsto (fun t : ℝ => t⁻¹ • (extDenom p (0 + t) - extDenom p 0)) (𝓝[<] 0) (𝓝 1) := by
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp (hleft 0)
      simp only [mul_zero, zero_div, Real.exp_zero] at h1
      refine (h1.mono_left (nhdsLT_le_nhdsNE 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      simp [extDenom, D, not_le.mpr ht]
    rw [← nhdsLT_sup_nhdsGT]
    exact Tendsto.sup hL hR
  · rw [ite_eq_left hx.le]
    have hev : extDenom p =ᶠ[𝓝 x] fun t => D + t := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      simp [extDenom, D, ht.le]
    exact (hright x).congr_of_eventuallyEq hev

private lemma contDiff_extDenom (p : Params) : ContDiff ℝ 1 (extDenom p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_extDenom p x).differentiableAt, ?_⟩
  have hderiv : deriv (extDenom p) =
      fun x => if 0 ≤ x then (1 : ℝ) else Real.exp (2 * x / (1 + p.α * p.ξ)) :=
    funext fun x => (hasDerivAt_extDenom p x).deriv
  rw [hderiv]
  have heq : (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else Real.exp (2 * x / (1 + p.α * p.ξ))) =
      fun x : ℝ => Real.exp (2 * min x 0 / (1 + p.α * p.ξ)) := by
    funext x
    split_ifs with hx
    · rw [min_eq_right hx]; simp
    · rw [min_eq_left (le_of_not_ge hx)]
  rw [heq]
  fun_prop

/-- Global `C¹` vector field on `ℝ × ℝ` agreeing with `p.field` on `{x ≥ 0}`. -/
private noncomputable def extField (p : Params) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (1 - z.1 / p.γ) - z.1 * z.2 / extDenom p z.1,
    z.2 * (p.β * (z.1 + p.ξ) / extDenom p z.1 - p.δ - p.c * p.ξ * z.2))

private lemma extField_eq_field (p : Params) {z : ℝ × ℝ} (hx : 0 ≤ z.1) :
    extField p z = p.field z := by
  ext
  · rw [p.field_fst]
    simp [extField, extDenom_eq_of_nonneg p hx]
  · rw [p.field_snd]
    simp [extField, extDenom_eq_of_nonneg p hx,
      Domains.Biology.Ecology.AdditionalFoodPredatorPest.Params.predatorRate]

private lemma contDiff_extField (p : Params) : ContDiff ℝ 1 (extField p) := by
  have hd : ContDiff ℝ 1 (fun z : ℝ × ℝ => extDenom p z.1) :=
    (contDiff_extDenom p).comp contDiff_fst
  have hd_ne : ∀ z : ℝ × ℝ, extDenom p z.1 ≠ 0 := fun z => (extDenom_pos p z.1).ne'
  refine ContDiff.prodMk ?_ ?_
  · exact (contDiff_fst.mul (contDiff_const.sub (contDiff_fst.div_const p.γ))).sub
      ((contDiff_fst.mul contDiff_snd).div hd hd_ne)
  · exact contDiff_snd.mul
      ((((contDiff_const.mul (contDiff_fst.add contDiff_const)).div hd hd_ne).sub
        contDiff_const).sub (contDiff_const.mul contDiff_snd))

/-- Local Lipschitz bound for `extField p` on any closed ball. -/
private lemma exists_lipschitzOnWith_extField (p : Params) (R : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (extField p) (Metric.closedBall (0 : ℝ × ℝ) R) := by
  have hcd := contDiff_extField p
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ × ℝ) R) := isCompact_closedBall _ _
  have hcont : ContinuousOn (fderiv ℝ (extField p)) (Metric.closedBall (0 : ℝ × ℝ) R) :=
    (hcd.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨⟨max M 0, le_max_right _ _⟩, ?_⟩
  refine (convex_closedBall (0 : ℝ × ℝ) R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun z _ => (hcd.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt) fun z hz => ?_
  have h1 : ‖fderiv ℝ (extField p) z‖ ≤ M := hM z hz
  exact_mod_cast h1.trans (le_max_left M 0)

/-- Global ODE uniqueness for solutions of `extField p` on any interval `[a, b]`. -/
private lemma extField_eq_on_Icc (p : Params) {z₁ z₂ : ℝ → ℝ × ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hz₁ : ∀ t ∈ Icc a b, HasDerivAt z₁ (extField p (z₁ t)) t)
    (hz₂ : ∀ t ∈ Icc a b, HasDerivAt z₂ (extField p (z₂ t)) t)
    (h0 : z₁ a = z₂ a) : ∀ t ∈ Icc a b, z₁ t = z₂ t := by
  have hcont₁ : ContinuousOn z₁ (Icc a b) := fun t ht => (hz₁ t ht).continuousAt.continuousWithinAt
  have hcont₂ : ContinuousOn z₂ (Icc a b) := fun t ht => (hz₂ t ht).continuousAt.continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc.image_of_continuousOn hcont₁).isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc.image_of_continuousOn hcont₂).isBounded.subset_closedBall 0
  set R : ℝ := max R₁ R₂
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_extField p R
  have hmem₁ : ∀ t ∈ Icc a b, z₁ t ∈ Metric.closedBall (0 : ℝ × ℝ) R := fun t ht =>
    Metric.closedBall_subset_closedBall (le_max_left R₁ R₂) (hR₁ ⟨t, ht, rfl⟩)
  have hmem₂ : ∀ t ∈ Icc a b, z₂ t ∈ Metric.closedBall (0 : ℝ × ℝ) R := fun t ht =>
    Metric.closedBall_subset_closedBall (le_max_right R₁ R₂) (hR₂ ⟨t, ht, rfl⟩)
  intro t ht
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => extField p)
    (s := fun _ => Metric.closedBall 0 R) (K := K) (fun _ _ => hK)
    hcont₁ (fun s hs => (hz₁ s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (fun s hs => hmem₁ s ⟨hs.1, hs.2.le⟩)
    hcont₂ (fun s hs => (hz₂ s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (fun s hs => hmem₂ s ⟨hs.1, hs.2.le⟩) h0 ht

/-- Global ODE uniqueness for full-line solutions of `extField p`. -/
private lemma extField_eq_of_eq_at (p : Params) {z₁ z₂ : ℝ → ℝ × ℝ}
    (hz₁ : ∀ t, HasDerivAt z₁ (extField p (z₁ t)) t)
    (hz₂ : ∀ t, HasDerivAt z₂ (extField p (z₂ t)) t)
    {t₀ : ℝ} (h0 : z₁ t₀ = z₂ t₀) : ∀ t, z₁ t = z₂ t := by
  intro t
  rcases le_or_gt t₀ t with hle | hgt
  · exact extField_eq_on_Icc p hle (fun s _ => hz₁ s) (fun s _ => hz₂ s) h0 t ⟨hle, le_rfl⟩
  · have hcont₁ : Continuous z₁ := continuous_iff_continuousAt.mpr fun s => (hz₁ s).continuousAt
    have hcont₂ : Continuous z₂ := continuous_iff_continuousAt.mpr fun s => (hz₂ s).continuousAt
    obtain ⟨R₁, hR₁⟩ :=
      (isCompact_Icc (a := t) (b := t₀)).image hcont₁ |>.isBounded.subset_closedBall 0
    obtain ⟨R₂, hR₂⟩ :=
      (isCompact_Icc (a := t) (b := t₀)).image hcont₂ |>.isBounded.subset_closedBall 0
    set R : ℝ := max R₁ R₂
    obtain ⟨K, hK⟩ := exists_lipschitzOnWith_extField p R
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => extField p)
      (s := fun _ => Metric.closedBall 0 R) (K := K) (fun _ _ => hK)
      hcont₁.continuousOn (fun s _ => (hz₁ s).hasDerivWithinAt)
      (fun s hs => Metric.closedBall_subset_closedBall (le_max_left R₁ R₂)
        (hR₁ ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩))
      hcont₂.continuousOn (fun s _ => (hz₂ s).hasDerivWithinAt)
      (fun s hs => Metric.closedBall_subset_closedBall (le_max_right R₁ R₂)
        (hR₂ ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩))
      h0 ⟨le_rfl, hgt.le⟩

end Regularity

/-! ## Section 2: Dulac's criterion (`eq_of_periodic`) -/

section Dulac

/-- Minimal positive period of a non-constant periodic solution of `extField p`. -/
private lemma exists_minimal_period (p : Params) {z : ℝ → ℝ × ℝ}
    (hz : ∀ t, HasDerivAt z (extField p (z t)) t)
    {T : ℝ} (hT : 0 < T) (hper : ∀ t, z (t + T) = z t)
    (hne : ∃ t, z t ≠ z 0) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ (∀ t, z (t + T₀) = z t) ∧ InjOn z (Ico 0 T₀) ∧
      ∀ t, extField p (z t) ≠ 0 := by
  have hFne : ∀ t, extField p (z t) ≠ 0 := by
    intro t₀ h0
    have hconst : ∀ t, z t = z t₀ :=
      extField_eq_of_eq_at p hz (fun t => by rw [h0]; exact hasDerivAt_const t (z t₀)) rfl
    obtain ⟨t₁, ht₁⟩ := hne
    exact ht₁ ((hconst t₁).trans (hconst 0).symm)
  -- Local injectivity around `0`: `z t ≠ z 0` for `0 < t < δ`
  have hloc_ne : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, z t ≠ z 0 := by
    have hd0 : HasDerivAt z (extField p (z 0)) 0 := hz 0
    have hnorm : 0 < ‖extField p (z 0)‖ := norm_pos_iff.mpr (hFne 0)
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd0
    have hev := hd0.norm.eventually (lt_mem_nhds (half_lt_self hnorm))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ, hδ, fun t ht hzt => ?_⟩
    have h1 := hball (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2) ht.1.ne'
    simp only [zero_add, hzt, sub_self, smul_zero, norm_zero] at h1
    linarith
  obtain ⟨δ, hδ, hno⟩ := hloc_ne
  set P : Set ℝ := {s : ℝ | 0 < s ∧ z s = z 0}
  have hP_ne : P.Nonempty := ⟨T, hT, by simpa using hper 0⟩
  have hP_bdd : BddBelow P := ⟨δ, fun s hs => by
    by_contra hlt
    push Not at hlt
    exact hno s ⟨hs.1, hlt⟩ hs.2⟩
  set T₀ : ℝ := sInf P
  have hT₀_ge : δ ≤ T₀ := le_csInf hP_ne fun s hs => by
    by_contra hlt; push Not at hlt; exact hno s ⟨hs.1, hlt⟩ hs.2
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le hδ hT₀_ge
  have hcont : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have hzT₀ : z T₀ = z 0 := by
    have hmem : T₀ ∈ closure P := csInf_mem_closure hP_ne hP_bdd
    have hcl : IsClosed {s : ℝ | z s = z 0} := isClosed_eq hcont continuous_const
    have hsub : P ⊆ {s : ℝ | z s = z 0} := fun _ hs => hs.2
    exact hcl.closure_subset_iff.mpr hsub hmem
  have hper₀ : ∀ t, z (t + T₀) = z t := by
    refine extField_eq_of_eq_at p (t₀ := 0) (fun t => ?_) hz (by simpa using hzT₀)
    exact (hz (t + T₀)).comp_add_const t T₀
  have hinj : InjOn z (Ico 0 T₀) := by
    intro a ha b hb hab
    by_contra hne_ab
    wlog hlt : a < b generalizing a b
    · exact this hb ha hab.symm (Ne.symm hne_ab) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne_ab))
    have hshift : ∀ t, z (t + (b - a)) = z t := by
      refine extField_eq_of_eq_at p (t₀ := a) (fun t => ?_) hz (by
        rw [add_sub_cancel, hab.symm])
      exact (hz (t + (b - a))).comp_add_const t (b - a)
    have hba_mem : b - a ∈ P := ⟨sub_pos.mpr hlt, by simpa using hshift 0⟩
    have hle : T₀ ≤ b - a := csInf_le hP_bdd hba_mem
    linarith [ha.1, hb.2]
  exact ⟨T₀, hT₀_pos, hper₀, hinj, hFne⟩

/-- Tubular-neighborhood orientation lemma: for a `C¹` simple closed curve `z` on `[0, T₀]`
bounding a Jordan interior `D`, either `z` or its reversal `t ↦ z (T₀ - t)` has its left normal
pointing strictly into `D` at every `t ∈ (0, T₀)`. -/
private lemma exists_oriented_param {z : ℝ → ℝ × ℝ} {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hcd : ContDiff ℝ 1 z) (hper : ∀ t, z (t + T₀) = z t) (hinj : InjOn z (Ico 0 T₀))
    (hdne : ∀ t, deriv z t ≠ 0)
    {D V : Set (ℝ × ℝ)} (hD_open : IsOpen D) (hV_open : IsOpen V)
    (hdisj : Disjoint D V) (hcov : D ∪ V = (z '' Icc 0 T₀)ᶜ)
    (hfrD : frontier D = z '' Icc 0 T₀) (hfrV : frontier V = z '' Icc 0 T₀) :
    ∃ γ : ℝ → ℝ × ℝ, ContDiff ℝ 1 γ ∧ γ 0 = γ T₀ ∧ InjOn γ (Ico 0 T₀) ∧
      γ '' Icc 0 T₀ = z '' Icc 0 T₀ ∧
      (γ = z ∨ γ = fun t => z (T₀ - t)) ∧
      (∀ t ∈ Ioo 0 T₀, deriv γ t ≠ 0 ∧
        ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
          γ t + ε • (-(deriv γ t).2, (deriv γ t).1) ∈ D) := by
  let nvec : ℝ → ℝ × ℝ := fun t => (-(deriv z t).2, (deriv z t).1)
  have hcont_dz : Continuous (deriv z) := hcd.continuous_deriv le_rfl
  have hcont_n : Continuous nvec :=
    (continuous_snd.comp hcont_dz).neg.prodMk (continuous_fst.comp hcont_dz)
  have hcont_z : Continuous z := hcd.continuous
  -- Local dichotomy at each `t₀ ∈ (0, T₀)`: one side lies in `D` and the opposite side lies in `V`
  let Apos : Set ℝ :=
    {t ∈ Ioo 0 T₀ | ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → z t + ε • nvec t ∈ D}
  let Aneg : Set ℝ :=
    {t ∈ Ioo 0 T₀ | ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → z t - ε • nvec t ∈ D}
  let Bpos_V : Set ℝ :=
    {t ∈ Ioo 0 T₀ | ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → z t + ε • nvec t ∈ V}
  let Bneg_V : Set ℝ :=
    {t ∈ Ioo 0 T₀ | ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → z t - ε • nvec t ∈ V}
  have hlocal : ∀ t₀ ∈ Ioo 0 T₀,
      (∃ η > 0, Ioo (t₀ - η) (t₀ + η) ⊆ Apos ∧ Ioo (t₀ - η) (t₀ + η) ⊆ Bneg_V) ∨
      (∃ η > 0, Ioo (t₀ - η) (t₀ + η) ⊆ Aneg ∧ Ioo (t₀ - η) (t₀ + η) ⊆ Bpos_V) := by
    intro t₀ ht₀
    set v : ℝ × ℝ := deriv z t₀
    set n : ℝ × ℝ := nvec t₀
    have hv_ne : v ≠ 0 := hdne t₀
    have hv_sq : 0 < v.1 ^ 2 + v.2 ^ 2 := by
      have hor : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
        by_contra h; push Not at h; exact hv_ne (Prod.ext h.1 h.2)
      rcases hor with h | h
      · positivity
      · positivity
    -- Tubular map `Φ (s, r) = z s + r • n`
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p => z p.1 + p.2 • n
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) v) +
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) n)
    have hL_equiv : ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L := by
      have hinjL : Function.Injective L.toLinearMap := by
        intro p q hpq
        have h1 : (p.1 - q.1) * v.1 - (p.2 - q.2) * v.2 = 0 := by
          have := congr_arg Prod.fst hpq
          simp only [L, ContinuousLinearMap.coe_coe, add_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', Prod.fst_add, Prod.smul_fst, smul_eq_mul, n, nvec]
            at this
          linarith
        have h2 : (p.1 - q.1) * v.2 + (p.2 - q.2) * v.1 = 0 := by
          have := congr_arg Prod.snd hpq
          simp only [L, ContinuousLinearMap.coe_coe, add_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', Prod.snd_add, Prod.smul_snd, smul_eq_mul, n, nvec]
            at this
          linarith
        have hp1 : (p.1 - q.1) * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
          linear_combination v.1 * h1 + v.2 * h2
        have hp2 : (p.2 - q.2) * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
          linear_combination -v.2 * h1 + v.1 * h2
        exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hp1).resolve_right hv_sq.ne'))
          (sub_eq_zero.mp ((mul_eq_zero.mp hp2).resolve_right hv_sq.ne'))
      let eLin := LinearEquiv.ofInjectiveEndo L.toLinearMap hinjL
      exact ⟨eLin.toContinuousLinearEquiv, by ext <;> rfl⟩
    obtain ⟨e, he⟩ := hL_equiv
    have hΦ_cd : ContDiff ℝ 1 Φ := (hcd.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
    have hΦ_strict : HasStrictFDerivAt Φ (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t₀, 0) := by
      have h2 : HasFDerivAt Φ L (t₀, (0 : ℝ)) := by
        have hz_d : HasFDerivAt (fun p : ℝ × ℝ => z p.1)
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) v) (t₀, (0 : ℝ)) := by
          have hcomp := (hcd.differentiable one_ne_zero t₀).hasDerivAt.hasFDerivAt.comp
            (t₀, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := (t₀, (0 : ℝ))))
          have hlin : ContinuousLinearMap.toSpanSingleton ℝ (deriv z t₀) ∘L
              ContinuousLinearMap.fst ℝ ℝ ℝ =
              ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) v := by
            ext <;> simp [v]
          simpa [Function.comp_def, hlin] using hcomp
        have hr_d : HasFDerivAt (fun p : ℝ × ℝ => p.2 • n)
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) n) (t₀, (0 : ℝ)) :=
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (t₀, (0 : ℝ)))).smul_const n
        exact hz_d.add hr_d
      rw [he]
      exact hΦ_cd.contDiffAt.hasStrictFDerivAt h2 one_ne_zero
    let hloc := hΦ_strict.toOpenPartialHomeomorph Φ
    have hmem_src : (t₀, (0 : ℝ)) ∈ hloc.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
    have hopen_src : IsOpen hloc.source := hloc.open_source
    -- Shrink box `B = Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ Ioo (-ρ) ρ ⊆ hloc.source` avoiding rest of curve
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hopen_src (t₀, 0) hmem_src
    set ρ₂ : ℝ := min ρ₁ (min t₀ (T₀ - t₀))
    have hρ₂_pos : 0 < ρ₂ := lt_min hρ₁_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
    have hK_closed : IsClosed (z '' (Icc 0 T₀ \ Ioo (t₀ - ρ₂ / 2) (t₀ + ρ₂ / 2))) :=
      (isCompact_Icc.diff isOpen_Ioo).image hcont_z |>.isClosed
    have hzt₀_not : z t₀ ∉ z '' (Icc 0 T₀ \ Ioo (t₀ - ρ₂ / 2) (t₀ + ρ₂ / 2)) := by
      rintro ⟨u, hu, heq⟩
      rcases lt_or_eq_of_le hu.1.2 with hlt | huT
      · have := hinj ⟨hu.1.1, hlt⟩ ⟨ht₀.1.le, ht₀.2⟩ heq
        subst this
        exact hu.2 ⟨by linarith, by linarith⟩
      · rw [huT] at heq
        have h0 : z 0 = z t₀ := by rw [← hper 0, zero_add]; exact heq
        have := hinj ⟨le_rfl, hT₀⟩ ⟨ht₀.1.le, ht₀.2⟩ h0
        linarith [ht₀.1]
    have hopen_pre : IsOpen (Φ ⁻¹' (z '' (Icc 0 T₀ \ Ioo (t₀ - ρ₂ / 2) (t₀ + ρ₂ / 2)))ᶜ) :=
      hK_closed.isOpen_compl.preimage hΦ_cd.continuous
    obtain ⟨ρ₃, hρ₃_pos, hρ₃_sub⟩ := Metric.isOpen_iff.mp hopen_pre (t₀, 0)
      (by simpa [Φ] using hzt₀_not)
    set ρ : ℝ := min (ρ₂ / 2) (ρ₃ / 2)
    have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
    have hbox_sub : Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ Ioo (-ρ) ρ ⊆ hloc.source := by
      intro p hp
      apply hρ₁_sub
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      have h1 : |p.1 - t₀| < ρ := abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have h2 : |p.2| < ρ := abs_lt.mpr ⟨hp.2.1, hp.2.2⟩
      have hρ_le : ρ ≤ ρ₁ := by
        linarith [min_le_left (ρ₂ / 2) (ρ₃ / 2), min_le_left ρ₁ (min t₀ (T₀ - t₀))]
      exact max_lt (lt_of_lt_of_le h1 hρ_le) (lt_of_lt_of_le h2 hρ_le)
    have hbox_avoid : ∀ p ∈ Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ Ioo (-ρ) ρ,
        Φ p ∉ z '' (Icc 0 T₀ \ Ioo (t₀ - ρ₂ / 2) (t₀ + ρ₂ / 2)) := by
      intro p hp
      apply hρ₃_sub
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      have h1 : |p.1 - t₀| < ρ := abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have h2 : |p.2| < ρ := abs_lt.mpr ⟨hp.2.1, hp.2.2⟩
      exact max_lt (lt_of_lt_of_le h1 (by linarith [min_le_right (ρ₂ / 2) (ρ₃ / 2)]))
        (lt_of_lt_of_le h2 (by linarith [min_le_right (ρ₂ / 2) (ρ₃ / 2)]))
    -- Image of `Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ Ioo 0 ρ` misses `z '' Icc 0 T₀`
    have hmiss : ∀ p ∈ Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ Ioo (-ρ) ρ, p.2 ≠ 0 →
        Φ p ∉ z '' Icc 0 T₀ := by
      intro p hp hp2 ⟨u, hu, heq⟩
      by_cases hu_in : u ∈ Ioo (t₀ - ρ₂ / 2) (t₀ + ρ₂ / 2)
      · have hu_src : (u, (0 : ℝ)) ∈ hloc.source := by
          apply hρ₁_sub
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_zero]
          have h1 : |u - t₀| < ρ₂ / 2 := abs_lt.mpr ⟨by linarith [hu_in.1], by linarith [hu_in.2]⟩
          exact max_lt (lt_of_lt_of_le h1 (by linarith [min_le_left ρ₁ (min t₀ (T₀ - t₀))])) hρ₁_pos
        have hEq : hloc p = hloc (u, 0) := by
          change Φ p = Φ (u, 0)
          simpa [Φ] using heq.symm
        have hpq := hloc.injOn (hbox_sub hp) hu_src hEq
        exact hp2 (congr_arg Prod.snd hpq)
      · exact hbox_avoid p hp ⟨u, ⟨hu, hu_in⟩, heq⟩
    -- Connected half-boxes `Hpos` and `Hneg`
    let Bpos : Set (ℝ × ℝ) := Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ Ioo 0 ρ
    let Bneg : Set (ℝ × ℝ) := Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ Ioo (-ρ) 0
    have hHpos_conn : IsConnected (Φ '' Bpos) :=
      ((isConnected_Ioo (by linarith)).prod (isConnected_Ioo hρ_pos)).image Φ
        hΦ_cd.continuous.continuousOn
    have hHneg_conn : IsConnected (Φ '' Bneg) :=
      ((isConnected_Ioo (by linarith)).prod (isConnected_Ioo (by linarith))).image Φ
        hΦ_cd.continuous.continuousOn
    have hHpos_sub : Φ '' Bpos ⊆ D ∪ V := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hcov]
      exact hmiss p ⟨hp.1, ⟨by linarith [hp.2.1], hp.2.2⟩⟩ hp.2.1.ne'
    have hHneg_sub : Φ '' Bneg ⊆ D ∪ V := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hcov]
      exact hmiss p ⟨hp.1, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩ hp.2.2.ne
    have hHpos_or : Φ '' Bpos ⊆ D ∨ Φ '' Bpos ⊆ V :=
      hHpos_conn.isPreconnected.subset_or_subset hD_open hV_open hdisj hHpos_sub
    have hHneg_or : Φ '' Bneg ⊆ D ∨ Φ '' Bneg ⊆ V :=
      hHneg_conn.isPreconnected.subset_or_subset hD_open hV_open hdisj hHneg_sub
    have hBpos_ne : (Φ '' Bpos).Nonempty :=
      ⟨Φ (t₀, ρ / 2), ⟨(t₀, ρ / 2),
        ⟨⟨by linarith, by linarith⟩, ⟨by positivity, by linarith⟩⟩, rfl⟩⟩
    have hBneg_ne : (Φ '' Bneg).Nonempty :=
      ⟨Φ (t₀, -(ρ / 2)), ⟨(t₀, -(ρ / 2)),
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩⟩
    -- `W₀ = Φ '' (Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ Ioo (-ρ) ρ)` is an open nhd of `z t₀`
    let Bbox : Set (ℝ × ℝ) := Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ Ioo (-ρ) ρ
    have hW₀_open : IsOpen (Φ '' Bbox) := by
      have h1 : hloc '' Bbox = Φ '' Bbox := rfl
      rw [← h1]
      exact hloc.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hbox_sub
    have hzt₀_W₀ : z t₀ ∈ Φ '' Bbox :=
      ⟨(t₀, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hρ_pos⟩⟩, by simp [Φ]⟩
    -- Since `z t₀ ∈ frontier D ∩ frontier V`, one of `Φ '' Bpos`, `Φ '' Bneg` lies in `D`
    have hD_hits : Φ '' Bpos ⊆ D ∨ Φ '' Bneg ⊆ D := by
      have hcl : z t₀ ∈ closure D := by
        have : z t₀ ∈ frontier D := by rw [hfrD]; exact ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, rfl⟩
        exact this.1
      obtain ⟨w, hwW, hwD⟩ := mem_closure_iff.mp hcl (Φ '' Bbox) hW₀_open hzt₀_W₀
      obtain ⟨p, hp, rfl⟩ := hwW
      have hp2 : p.2 ≠ 0 := by
        intro h0
        have hw_fr : Φ p ∈ frontier D := by
          rw [hfrD]
          refine ⟨p.1, ⟨?_, ?_⟩, by simp [Φ, h0]⟩
          · linarith [hp.1.1, min_le_left (ρ₂ / 2) (ρ₃ / 2), min_le_right ρ₁ (min t₀ (T₀ - t₀)),
              min_le_left t₀ (T₀ - t₀)]
          · linarith [hp.1.2, min_le_left (ρ₂ / 2) (ρ₃ / 2), min_le_right ρ₁ (min t₀ (T₀ - t₀)),
              min_le_right t₀ (T₀ - t₀)]
        have : Φ p ∉ D := fun h => hD_open.interior_eq ▸ hw_fr.2 |>.elim (by exact h)
        exact this hwD
      rcases lt_or_gt_of_ne hp2 with hlt | hgt
      · right
        refine hHneg_or.resolve_right fun hV =>
          Set.disjoint_left.mp hdisj hwD (hV ⟨p, ⟨hp.1, ⟨hp.2.1, hlt⟩⟩, rfl⟩)
      · left
        refine hHpos_or.resolve_right fun hV =>
          Set.disjoint_left.mp hdisj hwD (hV ⟨p, ⟨hp.1, ⟨hgt, hp.2.2⟩⟩, rfl⟩)
    have hV_hits : Φ '' Bpos ⊆ V ∨ Φ '' Bneg ⊆ V := by
      have hcl : z t₀ ∈ closure V := by
        have : z t₀ ∈ frontier V := by rw [hfrV]; exact ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, rfl⟩
        exact this.1
      obtain ⟨w, hwW, hwV⟩ := mem_closure_iff.mp hcl (Φ '' Bbox) hW₀_open hzt₀_W₀
      obtain ⟨p, hp, rfl⟩ := hwW
      have hp2 : p.2 ≠ 0 := by
        intro h0
        have hw_fr : Φ p ∈ frontier V := by
          rw [hfrV]
          refine ⟨p.1, ⟨?_, ?_⟩, by simp [Φ, h0]⟩
          · linarith [hp.1.1, min_le_left (ρ₂ / 2) (ρ₃ / 2), min_le_right ρ₁ (min t₀ (T₀ - t₀)),
              min_le_left t₀ (T₀ - t₀)]
          · linarith [hp.1.2, min_le_left (ρ₂ / 2) (ρ₃ / 2), min_le_right ρ₁ (min t₀ (T₀ - t₀)),
              min_le_right t₀ (T₀ - t₀)]
        have : Φ p ∉ V := fun h => hV_open.interior_eq ▸ hw_fr.2 |>.elim (by exact h)
        exact this hwV
      rcases lt_or_gt_of_ne hp2 with hlt | hgt
      · right
        refine hHneg_or.resolve_left fun hD =>
          Set.disjoint_left.mp hdisj (hD ⟨p, ⟨hp.1, ⟨hp.2.1, hlt⟩⟩, rfl⟩) hwV
      · left
        refine hHpos_or.resolve_left fun hD =>
          Set.disjoint_left.mp hdisj (hD ⟨p, ⟨hp.1, ⟨hgt, hp.2.2⟩⟩, rfl⟩) hwV
    -- Use `HasStrictFDerivAt` of `hloc.symm` at `z t₀` to transfer to `nvec s` near `t₀`
    have hsymm_strict : HasStrictFDerivAt hloc.symm (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (z t₀) := by
      have h1 := hΦ_strict.to_localInverse
      have h2 : Φ (t₀, 0) = z t₀ := by simp [Φ]
      rw [h2] at h1
      exact h1
    have he_n : e.symm n = (0, 1) := by
      apply e.injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      have : (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 1) = L (0, 1) := by rw [he]
      simpa [L] using this.symm
    have hdir_gen : ∀ (S : Set (ℝ × ℝ)) (σ : ℝ), (σ = 1 ∨ σ = -1) →
        (∀ p ∈ Bbox, 0 < σ * p.2 → Φ p ∈ S) →
        ∃ η > 0, Ioo (t₀ - η) (t₀ + η) ⊆
          {t ∈ Ioo 0 T₀ | ∃ δ : ℝ, 0 < δ ∧
            ∀ ε : ℝ, 0 < ε → ε < δ → z t + (σ * ε) • nvec t ∈ S} := by
      intro S σ hσ hside
      have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      set κ : ℝ := 1 / (4 * (‖n‖ + 1))
      have hκ_pos : 0 < κ := by positivity
      have hlip := hsymm_strict.isLittleO.bound hκ_pos
      rw [Metric.eventually_nhds_iff] at hlip
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := hlip
      have hcont_en : Continuous (fun s => (e.symm (nvec s)).2) :=
        continuous_snd.comp (e.symm.continuous.comp hcont_n)
      have hev_en : ∀ᶠ s in 𝓝 t₀, 1 / 2 ≤ (e.symm (nvec s)).2 ∧ ‖nvec s‖ ≤ ‖n‖ + 1 := by
        have hval : (1 / 2 : ℝ) < (e.symm (nvec t₀)).2 := by
          change (1 / 2 : ℝ) < (e.symm n).2; rw [he_n]; norm_num
        refine (hcont_en.continuousAt.eventually (le_mem_nhds hval)).and ?_
        exact (hcont_n.norm.continuousAt.eventually (ge_mem_nhds (by linarith : ‖n‖ < ‖n‖ + 1)))
      have hev_z : ∀ᶠ s in 𝓝 t₀, dist (z s) (z t₀) < r₁ / 2 :=
        hcont_z.continuousAt.eventually (Metric.ball_mem_nhds (z t₀) (half_pos hr₁_pos))
      have hW₀_nhd : Φ '' Bbox ∈ 𝓝 (z t₀) := hW₀_open.mem_nhds hzt₀_W₀
      obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hW₀_nhd
      have hev_z2 : ∀ᶠ s in 𝓝 t₀, dist (z s) (z t₀) < r₂ / 2 :=
        hcont_z.continuousAt.eventually (Metric.ball_mem_nhds (z t₀) (half_pos hr₂_pos))
      have hev_all := hev_en.and (hev_z.and hev_z2)
      obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.eventually_nhds_iff.mp hev_all
      set η : ℝ := min η₁ (min ρ (min t₀ (T₀ - t₀)))
      have hη_pos : 0 < η := lt_min hη₁_pos (lt_min hρ_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2)))
      refine ⟨η, hη_pos, fun s hs => ?_⟩
      have hs_Ioo : s ∈ Ioo 0 T₀ :=
        ⟨by linarith [hs.1, min_le_right η₁ (min ρ (min t₀ (T₀ - t₀))),
            min_le_right ρ (min t₀ (T₀ - t₀)), min_le_left t₀ (T₀ - t₀)],
         by linarith [hs.2, min_le_right η₁ (min ρ (min t₀ (T₀ - t₀))),
            min_le_right ρ (min t₀ (T₀ - t₀)), min_le_right t₀ (T₀ - t₀)]⟩
      have hs_ball : dist s t₀ < η₁ := by
        rw [Real.dist_eq]
        exact (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans_le (min_le_left _ _)
      obtain ⟨⟨hen_ge, hn_le⟩, hz1, hz2⟩ := hη₁ hs_ball
      have hs_box : (s, (0 : ℝ)) ∈ Bbox :=
        ⟨⟨by linarith [hs.1, min_le_right η₁ (min ρ (min t₀ (T₀ - t₀))),
            min_le_left ρ (min t₀ (T₀ - t₀))],
          by linarith [hs.2, min_le_right η₁ (min ρ (min t₀ (T₀ - t₀))),
            min_le_left ρ (min t₀ (T₀ - t₀))]⟩,
         ⟨by linarith, hρ_pos⟩⟩
      set δ : ℝ := min (r₁ / (2 * (‖n‖ + 1))) (r₂ / (2 * (‖n‖ + 1)))
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      refine ⟨hs_Ioo, δ, hδ_pos, fun ε hε0 hεδ => ?_⟩
      set y : ℝ × ℝ := z s + (σ * ε) • nvec s
      have hdist_ys : dist y (z s) < min (r₁ / 2) (r₂ / 2) := by
        rw [dist_eq_norm]
        have hsub : y - z s = (σ * ε) • nvec s := by simp [y]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hε0]
        have h1 : ε * ‖nvec s‖ < r₁ / 2 := by
          have hε1 : ε < r₁ / (2 * (‖n‖ + 1)) := lt_of_lt_of_le hεδ (min_le_left _ _)
          calc ε * ‖nvec s‖ ≤ ε * (‖n‖ + 1) := mul_le_mul_of_nonneg_left hn_le hε0.le
            _ < (r₁ / (2 * (‖n‖ + 1))) * (‖n‖ + 1) :=
                mul_lt_mul_of_pos_right hε1 (by positivity)
            _ = r₁ / 2 := by field_simp [show ‖n‖ + 1 ≠ 0 by positivity]
        have h2 : ε * ‖nvec s‖ < r₂ / 2 := by
          have hε2 : ε < r₂ / (2 * (‖n‖ + 1)) := lt_of_lt_of_le hεδ (min_le_right _ _)
          calc ε * ‖nvec s‖ ≤ ε * (‖n‖ + 1) := mul_le_mul_of_nonneg_left hn_le hε0.le
            _ < (r₂ / (2 * (‖n‖ + 1))) * (‖n‖ + 1) :=
                mul_lt_mul_of_pos_right hε2 (by positivity)
            _ = r₂ / 2 := by field_simp [show ‖n‖ + 1 ≠ 0 by positivity]
        exact lt_min h1 h2
      have hy_W₀ : y ∈ Φ '' Bbox := by
        apply hr₂_sub
        rw [Metric.mem_ball]
        exact (dist_triangle y (z s) (z t₀)).trans_lt
          (by linarith [lt_of_lt_of_le hdist_ys (min_le_right _ _)])
      obtain ⟨p, hpB, hp_eq⟩ := hy_W₀
      have hpy : hloc.symm y = p := by
        rw [← hp_eq]
        exact hloc.left_inv (hbox_sub hpB)
      have hzs_eq : hloc.symm (z s) = (s, 0) := by
        have : Φ (s, 0) = z s := by simp [Φ]
        rw [← this]
        exact hloc.left_inv (hbox_sub hs_box)
      have hpair_ball : dist (y, z s) (z t₀, z t₀) < r₁ := by
        rw [Prod.dist_eq]
        exact max_lt ((dist_triangle y (z s) (z t₀)).trans_lt
          (by linarith [lt_of_lt_of_le hdist_ys (min_le_left _ _)])) (by linarith)
      have hrem := hr₁ hpair_ball
      rw [hpy, hzs_eq] at hrem
      have hsub_y : y - z s = (σ * ε) • nvec s := by simp [y]
      rw [hsub_y, map_smul] at hrem
      have hnorm_snd : |p.2 - σ * ε * (e.symm (nvec s)).2| ≤ κ * ‖(σ * ε) • nvec s‖ := by
        have h1 := norm_snd_le (p - (s, (0 : ℝ)) - (σ * ε) • e.symm (nvec s))
        simpa [Real.norm_eq_abs, mul_assoc] using h1.trans hrem
      have hkap : κ * ‖(σ * ε) • nvec s‖ ≤ ε / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hε0]
        calc κ * (ε * ‖nvec s‖) ≤ κ * (ε * (‖n‖ + 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_le hε0.le) hκ_pos.le
          _ = ε / 4 := by dsimp only [κ]; field_simp [show ‖n‖ + 1 ≠ 0 by positivity]
      have hσp2 : 0 < σ * p.2 := by
        have habs := abs_le.mp (hnorm_snd.trans hkap)
        rcases hσ with rfl | rfl
        · linarith [mul_le_mul_of_nonneg_left hen_ge hε0.le]
        · linarith [mul_le_mul_of_nonneg_left hen_ge hε0.le]
      rw [← hp_eq]
      exact hside p hpB hσp2
    rcases hD_hits with hposD | hnegD
    · have hnegV : Φ '' Bneg ⊆ V := hV_hits.resolve_left fun hposV => by
        obtain ⟨w, hw⟩ := hBpos_ne
        exact Set.disjoint_left.mp hdisj (hposD hw) (hposV hw)
      left
      obtain ⟨η₁, hη₁, hsub₁⟩ := hdir_gen D 1 (Or.inl rfl) fun p hp hp2 =>
        hposD ⟨p, ⟨hp.1, ⟨by linarith, hp.2.2⟩⟩, rfl⟩
      obtain ⟨η₂, hη₂, hsub₂⟩ := hdir_gen V (-1) (Or.inr rfl) fun p hp hp2 =>
        hnegV ⟨p, ⟨hp.1, ⟨hp.2.1, by linarith⟩⟩, rfl⟩
      refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs => ?_, fun s hs => ?_⟩
      · have hs' : s ∈ Ioo (t₀ - η₁) (t₀ + η₁) :=
          ⟨by linarith [hs.1, min_le_left η₁ η₂], by linarith [hs.2, min_le_left η₁ η₂]⟩
        obtain ⟨hs1, δ, hδ, hmem⟩ := hsub₁ hs'
        exact ⟨hs1, δ, hδ, fun ε hε0 hεδ => by simpa using hmem ε hε0 hεδ⟩
      · have hs' : s ∈ Ioo (t₀ - η₂) (t₀ + η₂) :=
          ⟨by linarith [hs.1, min_le_right η₁ η₂], by linarith [hs.2, min_le_right η₁ η₂]⟩
        obtain ⟨hs1, δ, hδ, hmem⟩ := hsub₂ hs'
        exact ⟨hs1, δ, hδ, fun ε hε0 hεδ => by
          simpa [neg_smul, sub_eq_add_neg] using hmem ε hε0 hεδ⟩
    · have hposV : Φ '' Bpos ⊆ V := hV_hits.resolve_right fun hnegV => by
        obtain ⟨w, hw⟩ := hBneg_ne
        exact Set.disjoint_left.mp hdisj (hnegD hw) (hnegV hw)
      right
      obtain ⟨η₁, hη₁, hsub₁⟩ := hdir_gen D (-1) (Or.inr rfl) fun p hp hp2 =>
        hnegD ⟨p, ⟨hp.1, ⟨hp.2.1, by linarith⟩⟩, rfl⟩
      obtain ⟨η₂, hη₂, hsub₂⟩ := hdir_gen V 1 (Or.inl rfl) fun p hp hp2 =>
        hposV ⟨p, ⟨hp.1, ⟨by linarith, hp.2.2⟩⟩, rfl⟩
      refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs => ?_, fun s hs => ?_⟩
      · have hs' : s ∈ Ioo (t₀ - η₁) (t₀ + η₁) :=
          ⟨by linarith [hs.1, min_le_left η₁ η₂], by linarith [hs.2, min_le_left η₁ η₂]⟩
        obtain ⟨hs1, δ, hδ, hmem⟩ := hsub₁ hs'
        exact ⟨hs1, δ, hδ, fun ε hε0 hεδ => by
          simpa [neg_smul, sub_eq_add_neg] using hmem ε hε0 hεδ⟩
      · have hs' : s ∈ Ioo (t₀ - η₂) (t₀ + η₂) :=
          ⟨by linarith [hs.1, min_le_right η₁ η₂], by linarith [hs.2, min_le_right η₁ η₂]⟩
        obtain ⟨hs1, δ, hδ, hmem⟩ := hsub₂ hs'
        exact ⟨hs1, δ, hδ, fun ε hε0 hεδ => by simpa using hmem ε hε0 hεδ⟩
  -- `Apos` and `Aneg` are open, disjoint, and cover the connected interval `Ioo 0 T₀`
  have hdisj_pos_V : Disjoint Apos Bpos_V := by
    rw [Set.disjoint_left]
    intro t ⟨_, δ₁, hδ₁, h1⟩ ⟨_, δ₂, hδ₂, h2⟩
    set ε : ℝ := min δ₁ δ₂ / 2
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < δ₁ := by
      have : min δ₁ δ₂ ≤ δ₁ := min_le_left δ₁ δ₂
      dsimp only [ε]; linarith
    have hε2 : ε < δ₂ := by
      have : min δ₁ δ₂ ≤ δ₂ := min_le_right δ₁ δ₂
      dsimp only [ε]; linarith
    exact Set.disjoint_left.mp hdisj (h1 ε hε0 hε1) (h2 ε hε0 hε2)
  have hdisj_neg_V : Disjoint Aneg Bneg_V := by
    rw [Set.disjoint_left]
    intro t ⟨_, δ₁, hδ₁, h1⟩ ⟨_, δ₂, hδ₂, h2⟩
    set ε : ℝ := min δ₁ δ₂ / 2
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < δ₁ := by
      have : min δ₁ δ₂ ≤ δ₁ := min_le_left δ₁ δ₂
      dsimp only [ε]; linarith
    have hε2 : ε < δ₂ := by
      have : min δ₁ δ₂ ≤ δ₂ := min_le_right δ₁ δ₂
      dsimp only [ε]; linarith
    exact Set.disjoint_left.mp hdisj (h1 ε hε0 hε1) (h2 ε hε0 hε2)
  have hApos_open : IsOpen Apos := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    rcases hlocal t₀ ht₀.1 with ⟨η, hη, hsub, _⟩ | ⟨η, hη, _, hsubV⟩
    · exact Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) hsub
    · exact absurd (hsubV ⟨by linarith, by linarith⟩) (Set.disjoint_left.mp hdisj_pos_V ht₀)
  have hAneg_open : IsOpen Aneg := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    rcases hlocal t₀ ht₀.1 with ⟨η, hη, _, hsubV⟩ | ⟨η, hη, hsub, _⟩
    · exact absurd (hsubV ⟨by linarith, by linarith⟩) (Set.disjoint_left.mp hdisj_neg_V ht₀)
    · exact Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) hsub
  have hA_disj : Disjoint Apos Aneg := by
    rw [Set.disjoint_left]
    intro t htP htN
    rcases hlocal t htP.1 with ⟨η, hη, _, hsubV⟩ | ⟨η, hη, _, hsubV⟩
    · exact Set.disjoint_left.mp hdisj_neg_V htN (hsubV ⟨by linarith, by linarith⟩)
    · exact Set.disjoint_left.mp hdisj_pos_V htP (hsubV ⟨by linarith, by linarith⟩)
  have hA_cov : Ioo 0 T₀ ⊆ Apos ∪ Aneg := by
    intro t ht
    rcases hlocal t ht with ⟨η, hη, hsub, _⟩ | ⟨η, hη, hsub, _⟩
    · exact Or.inl (hsub ⟨by linarith, by linarith⟩)
    · exact Or.inr (hsub ⟨by linarith, by linarith⟩)
  have hIoo_or : Ioo 0 T₀ ⊆ Apos ∨ Ioo 0 T₀ ⊆ Aneg :=
    (isConnected_Ioo hT₀).isPreconnected.subset_or_subset hApos_open hAneg_open hA_disj hA_cov
  rcases hIoo_or with hAllPos | hAllNeg
  · refine ⟨z, hcd, by simpa using (hper 0).symm, hinj, rfl,
      Or.inl rfl, fun t ht => ⟨hdne t, (hAllPos ht).2⟩⟩
  · let γ : ℝ → ℝ × ℝ := fun t => z (T₀ - t)
    have hγ_cd : ContDiff ℝ 1 γ := hcd.comp (contDiff_const.sub contDiff_id)
    have hγ_deriv : ∀ t, deriv γ t = -deriv z (T₀ - t) := fun t => by
      have h1 : HasDerivAt γ (-deriv z (T₀ - t)) t := by
        have h := (hcd.differentiable one_ne_zero (T₀ - t)).hasDerivAt.scomp t
          ((hasDerivAt_id t).const_sub T₀)
        simpa [Function.comp_def, γ] using h
      exact h1.deriv
    have hγ_closed : γ 0 = γ T₀ := by
      simp only [γ, sub_zero, sub_self]
      simpa using hper 0
    have hγ_inj : InjOn γ (Ico 0 T₀) := by
      intro a ha b hb hab
      dsimp only [γ] at hab
      rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
      · rcases eq_or_lt_of_le hb.1 with rfl | hb_pos
        · rfl
        · have h0 : z 0 = z (T₀ - b) := by
            have hT : z T₀ = z 0 := by simpa using hper 0
            rw [sub_zero, hT] at hab; exact hab
          have := hinj ⟨le_rfl, hT₀⟩ ⟨by linarith [hb.2], by linarith⟩ h0
          linarith [hb.2]
      · rcases eq_or_lt_of_le hb.1 with rfl | hb_pos
        · have h0 : z (T₀ - a) = z 0 := by
            have hT : z T₀ = z 0 := by simpa using hper 0
            rw [sub_zero, hT] at hab; exact hab
          have := hinj ⟨by linarith [ha.2], by linarith⟩ ⟨le_rfl, hT₀⟩ h0
          linarith [ha.2]
        · have := hinj ⟨by linarith [ha.2], by linarith⟩ ⟨by linarith [hb.2], by linarith⟩ hab
          linarith
    have hγ_img : γ '' Icc 0 T₀ = z '' Icc 0 T₀ := by
      ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨T₀ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨T₀ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [γ]⟩
    refine ⟨γ, hγ_cd, hγ_closed, hγ_inj, hγ_img, Or.inr rfl, fun t ht => ?_⟩
    have ht' : T₀ - t ∈ Ioo 0 T₀ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨by rw [hγ_deriv t]; exact neg_ne_zero.mpr (hdne (T₀ - t)), ?_⟩
    obtain ⟨δ, hδ, hmem⟩ := (hAllNeg ht').2
    refine ⟨δ, hδ, fun ε hε0 hεδ => ?_⟩
    have h1 := hmem ε hε0 hεδ
    have hnorm_eq : (-(deriv γ t).2, (deriv γ t).1) = -nvec (T₀ - t) := by
      rw [hγ_deriv t]
      ext <;> simp [nvec]
    rw [hnorm_eq]
    simpa [γ, smul_neg, sub_eq_add_neg] using h1

/-- **No periodic orbits in the open quadrant under strong competition.** Let `ξ > 0` and
`c > 1 / (2 ξ (1 + α ξ))`. Every solution of the additional-food model with competition that is
defined for all real times, stays in the open quadrant `x, y > 0` and is periodic with some
period `T > 0` is constant.

The source's version: for `c > 1 / (2 ξ (1 + α ξ))` there are no limit cycles, under the
standing hypotheses `δ / (β - δ α) < ξ < 1 / (1 - α)`, for `α > 0`; the proof is Dulac's criterion
with the factor `1 / (x y)`, whose divergence is `-1/(γ y) + 1/(1 + α ξ + x)² - c ξ / x < 0`.

Source: Parshad, Wickramasooriya, Antwi-Fordjour and Banerjee, Internat. J. Bifur. Chaos 33 (2023)
2350034, numbering of arXiv:2208.00153v1 (the version read): Section 5.1, the divergence computation
in the proof of Theorem 5.6. -/
public theorem eq_of_periodic (p : Params) (hξ : 0 < p.ξ)
    (hc : 1 / (2 * p.ξ * (1 + p.α * p.ξ)) < p.c) (z : ℝ → ℝ × ℝ)
    (hz : ∀ t, HasDerivAt z (p.field (z t)) t) (hpos : ∀ t, 0 < (z t).1 ∧ 0 < (z t).2)
    {T : ℝ} (hT : 0 < T) (hper : ∀ t, z (t + T) = z t) : ∀ t, z t = z 0 := by
  by_contra hnot
  push Not at hnot
  have hz_ext : ∀ t, HasDerivAt z (extField p (z t)) t := fun t => by
    rw [extField_eq_field p (hpos t).1.le]; exact hz t
  obtain ⟨T₀, hT₀, hper₀, hinj, hFne⟩ := exists_minimal_period p hz_ext hT hper hnot
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz_ext t).continuousAt
  have hz_cd : ContDiff ℝ 1 z := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hz_ext t).differentiableAt, ?_⟩
    have hd : deriv z = fun t => extField p (z t) := funext fun t => (hz_ext t).deriv
    rw [hd]
    exact (contDiff_extField p).continuous.comp hz_cont
  have hdne : ∀ t, deriv z t ≠ 0 := fun t => by rw [(hz_ext t).deriv]; exact hFne t
  -- Parametrize the Jordan curve on `Metric.sphere (0 : ℂ) 1` and apply `jordan_curve_separation`
  let eC : ℝ × ℝ → ℂ := fun w => (w.1 : ℂ) + (w.2 : ℂ) * Complex.I
  let eCinv : ℂ → ℝ × ℝ := fun w => (w.re, w.im)
  have heC_left : Function.LeftInverse eCinv eC := fun w => by ext <;> simp [eC, eCinv]
  have heC_right : Function.RightInverse eCinv eC := fun w => by
    apply Complex.ext <;> simp [eC, eCinv]
  have heC_cont : Continuous eC := by fun_prop
  have heCinv_cont : Continuous eCinv := Complex.continuous_re.prodMk Complex.continuous_im
  let hHomeo : (ℝ × ℝ) ≃ₜ ℂ :=
    { toFun := eC, invFun := eCinv, left_inv := heC_left, right_inv := heC_right,
      continuous_toFun := heC_cont, continuous_invFun := heCinv_cont }
  -- Map `S¹ → ℂ` via `ζ ↦ eC (z (T₀ * (toIcoMod (2π) 0 (arg ζ)) / (2π)))`
  let fS : Metric.sphere (0 : ℂ) 1 → ℂ := fun ζ =>
    eC (z (T₀ * (toIcoMod Real.two_pi_pos 0 (Complex.arg (ζ : ℂ))) / (2 * Real.pi)))
  have hfS_cont : Continuous fS := by
    have hcomp_eq : ∀ θ : ℝ,
        fS ⟨Complex.exp ((θ : ℂ) * Complex.I), by
          rw [Metric.mem_sphere, dist_zero_right, Complex.norm_exp_ofReal_mul_I]⟩ =
        eC (z (T₀ * θ / (2 * Real.pi))) := by
      intro θ
      dsimp only [fS]
      congr 1
      have harg : Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) =
          toIocMod Real.two_pi_pos (-Real.pi) θ := Complex.arg_exp_mul_I θ
      have hk1 := toIocMod_sub_self Real.two_pi_pos (-Real.pi) θ
      have hk2 := toIcoMod_sub_self Real.two_pi_pos 0
        (toIocMod Real.two_pi_pos (-Real.pi) θ)
      set k : ℤ :=
        -toIocDiv Real.two_pi_pos (-Real.pi) θ -
          toIcoDiv Real.two_pi_pos 0 (toIocMod Real.two_pi_pos (-Real.pi) θ)
      have hmod : toIcoMod Real.two_pi_pos 0 (Complex.arg (Complex.exp ((θ : ℂ) * Complex.I))) =
          θ + (k : ℝ) * (2 * Real.pi) := by
        rw [harg]
        simp only [zsmul_eq_mul, Int.cast_neg] at hk1 hk2
        have hk_cast : (k : ℝ) = -(toIocDiv Real.two_pi_pos (-Real.pi) θ : ℝ) -
            (toIcoDiv Real.two_pi_pos 0 (toIocMod Real.two_pi_pos (-Real.pi) θ) : ℝ) := by
          dsimp only [k]; push_cast; ring
        rw [hk_cast]; linarith
      rw [hmod]
      have hdiv : T₀ * (θ + (k : ℝ) * (2 * Real.pi)) / (2 * Real.pi) =
          T₀ * θ / (2 * Real.pi) + (k : ℝ) * T₀ := by
        field_simp [Real.pi_ne_zero]
      rw [hdiv]
      exact Function.Periodic.int_mul hper₀ k _
    rw [continuous_iff_continuousAt]
    intro ζ
    have hζ_norm : ‖(ζ : ℂ)‖ = 1 := by simp
    have hζ_ne : (ζ : ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at hζ_norm; norm_num at hζ_norm
    by_cases hneg : (ζ : ℂ) = -1
    · have hneg_slit : -(ζ : ℂ) ∈ Complex.slitPlane := by rw [hneg]; simp [Complex.slitPlane]
      have harg_cont : ContinuousAt (fun w : Metric.sphere (0 : ℂ) 1 =>
          eC (z (T₀ * (Complex.arg (-(w : ℂ)) + Real.pi) / (2 * Real.pi)))) ζ := by
        have h1 : ContinuousAt (fun w : Metric.sphere (0 : ℂ) 1 => Complex.arg (-(w : ℂ))) ζ :=
          ContinuousAt.comp (g := Complex.arg)
            (f := fun w : Metric.sphere (0 : ℂ) 1 => -(w : ℂ))
            (Complex.continuousAt_arg hneg_slit)
            (continuous_subtype_val.neg.continuousAt)
        exact heC_cont.continuousAt.comp (hz_cont.continuousAt.comp
          (((continuousAt_const.mul (h1.add continuousAt_const)).div_const (2 * Real.pi))))
      refine harg_cont.congr ?_
      filter_upwards with w
      have hw_norm : ‖(w : ℂ)‖ = 1 := by simp
      have hw_eq : (w : ℂ) =
          Complex.exp (((Complex.arg (-(w : ℂ)) + Real.pi : ℝ) : ℂ) * Complex.I) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (-(w : ℂ))
        rw [norm_neg, hw_norm, Complex.ofReal_one, one_mul] at h1
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, h1]
        ring
      have h2 := hcomp_eq (Complex.arg (-(w : ℂ)) + Real.pi)
      have hw_sub : (⟨Complex.exp (((Complex.arg (-(w : ℂ)) + Real.pi : ℝ) : ℂ) * Complex.I),
          by rw [Metric.mem_sphere, dist_zero_right, Complex.norm_exp_ofReal_mul_I]⟩ :
            Metric.sphere (0 : ℂ) 1) = w := Subtype.ext hw_eq.symm
      rw [hw_sub] at h2
      exact h2.symm
    · have hζ_slit : (ζ : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_contra h
        push Not at h
        have him : (ζ : ℂ).im = 0 := h.2
        have hre : (ζ : ℂ).re ≤ 0 := h.1
        have hsq : (ζ : ℂ).re ^ 2 = 1 := by
          have := Complex.normSq_eq_norm_sq (ζ : ℂ)
          rw [hζ_norm, one_pow, Complex.normSq_apply, him] at this
          nlinarith
        have hre_neg : (ζ : ℂ).re = -1 := by nlinarith
        exact hneg (Complex.ext (by simpa using hre_neg) (by simpa using him))
      have harg_cont : ContinuousAt (fun w : Metric.sphere (0 : ℂ) 1 =>
          eC (z (T₀ * Complex.arg (w : ℂ) / (2 * Real.pi)))) ζ := by
        have h1 : ContinuousAt (fun w : Metric.sphere (0 : ℂ) 1 => Complex.arg (w : ℂ)) ζ :=
          (Complex.continuousAt_arg hζ_slit).comp continuous_subtype_val.continuousAt
        exact heC_cont.continuousAt.comp (hz_cont.continuousAt.comp
          ((continuousAt_const.mul h1).div_const (2 * Real.pi)))
      refine harg_cont.congr ?_
      filter_upwards with w
      have hw_norm : ‖(w : ℂ)‖ = 1 := by simp
      have hw_eq : (w : ℂ) = Complex.exp ((Complex.arg (w : ℂ) : ℂ) * Complex.I) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (w : ℂ)
        rw [hw_norm, Complex.ofReal_one, one_mul] at h1
        exact h1.symm
      have h2 := hcomp_eq (Complex.arg (w : ℂ))
      have hw_sub : (⟨Complex.exp ((Complex.arg (w : ℂ) : ℂ) * Complex.I),
          by rw [Metric.mem_sphere, dist_zero_right, Complex.norm_exp_ofReal_mul_I]⟩ :
            Metric.sphere (0 : ℂ) 1) = w := Subtype.ext hw_eq.symm
      rw [hw_sub] at h2
      exact h2.symm
  have hfS_inj : Function.Injective fS := by
    intro ζ₁ ζ₂ hEq
    have h1 := hHomeo.injective hEq
    set θ₁ : ℝ := toIcoMod Real.two_pi_pos 0 (Complex.arg (ζ₁ : ℂ))
    set θ₂ : ℝ := toIcoMod Real.two_pi_pos 0 (Complex.arg (ζ₂ : ℂ))
    have hθ₁ : θ₁ ∈ Ico 0 (2 * Real.pi) := by
      simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (ζ₁ : ℂ))
    have hθ₂ : θ₂ ∈ Ico 0 (2 * Real.pi) := by
      simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (ζ₂ : ℂ))
    have ht₁ : T₀ * θ₁ / (2 * Real.pi) ∈ Ico 0 T₀ :=
      ⟨div_nonneg (mul_nonneg hT₀.le hθ₁.1) Real.two_pi_pos.le,
        (div_lt_iff₀ Real.two_pi_pos).mpr (by nlinarith [hθ₁.2])⟩
    have ht₂ : T₀ * θ₂ / (2 * Real.pi) ∈ Ico 0 T₀ :=
      ⟨div_nonneg (mul_nonneg hT₀.le hθ₂.1) Real.two_pi_pos.le,
        (div_lt_iff₀ Real.two_pi_pos).mpr (by nlinarith [hθ₂.2])⟩
    have ht_eq := hinj ht₁ ht₂ h1
    have hθ_eq : θ₁ = θ₂ := by
      have := congr_arg (fun r => r * (2 * Real.pi) / T₀) ht_eq
      field_simp [hT₀.ne', Real.pi_ne_zero] at this
      linarith
    apply Subtype.ext
    have hnorm₁ : ‖(ζ₁ : ℂ)‖ = 1 := by simp
    have hnorm₂ : ‖(ζ₂ : ℂ)‖ = 1 := by simp
    have hexp₁ : (ζ₁ : ℂ) = Complex.exp ((θ₁ : ℂ) * Complex.I) := by
      have hk := toIcoMod_sub_self Real.two_pi_pos 0 (Complex.arg (ζ₁ : ℂ))
      simp only [zsmul_eq_mul, Int.cast_neg] at hk
      set k : ℤ := -toIcoDiv Real.two_pi_pos 0 (Complex.arg (ζ₁ : ℂ))
      have hk_cast : (k : ℝ) = -(toIcoDiv Real.two_pi_pos 0 (Complex.arg (ζ₁ : ℂ)) : ℝ) := by
        dsimp only [k]; push_cast; ring
      have harg : (θ₁ : ℂ) * Complex.I =
          (Complex.arg (ζ₁ : ℂ) : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) := by
        have : θ₁ = Complex.arg (ζ₁ : ℂ) + (k : ℝ) * (2 * Real.pi) := by
          dsimp only [θ₁]; rw [hk_cast]; linarith
        rw [this]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have := Complex.norm_mul_exp_arg_mul_I (ζ₁ : ℂ)
      rw [hnorm₁, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have hexp₂ : (ζ₂ : ℂ) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
      have hk := toIcoMod_sub_self Real.two_pi_pos 0 (Complex.arg (ζ₂ : ℂ))
      simp only [zsmul_eq_mul, Int.cast_neg] at hk
      set k : ℤ := -toIcoDiv Real.two_pi_pos 0 (Complex.arg (ζ₂ : ℂ))
      have hk_cast : (k : ℝ) = -(toIcoDiv Real.two_pi_pos 0 (Complex.arg (ζ₂ : ℂ)) : ℝ) := by
        dsimp only [k]; push_cast; ring
      have harg : (θ₂ : ℂ) * Complex.I =
          (Complex.arg (ζ₂ : ℂ) : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) := by
        have : θ₂ = Complex.arg (ζ₂ : ℂ) + (k : ℝ) * (2 * Real.pi) := by
          dsimp only [θ₂]; rw [hk_cast]; linarith
        rw [this]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have := Complex.norm_mul_exp_arg_mul_I (ζ₂ : ℂ)
      rw [hnorm₂, Complex.ofReal_one, one_mul] at this
      exact this.symm
    rw [hexp₁, hexp₂, hθ_eq]
  have hrange_fS : range fS = eC '' (z '' Icc 0 T₀) := by
    ext w
    constructor
    · rintro ⟨ζ, rfl⟩
      set θ : ℝ := toIcoMod Real.two_pi_pos 0 (Complex.arg (ζ : ℂ))
      have hθ : θ ∈ Ico 0 (2 * Real.pi) := by
        simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (ζ : ℂ))
      exact ⟨z (T₀ * θ / (2 * Real.pi)),
        ⟨T₀ * θ / (2 * Real.pi),
          ⟨div_nonneg (mul_nonneg hT₀.le hθ.1) Real.two_pi_pos.le,
            (div_le_iff₀ Real.two_pi_pos).mpr (by nlinarith [hθ.2])⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · refine ⟨⟨1, by simp⟩, ?_⟩
        simp only [fS, Complex.arg_one]
        have h0 : toIcoMod Real.two_pi_pos 0 (0 : ℝ) = 0 :=
          toIcoMod_eq_self Real.two_pi_pos |>.mpr ⟨le_rfl, by linarith [Real.two_pi_pos]⟩
        rw [h0, mul_zero, zero_div]
        exact congr_arg eC (by simpa using (hper₀ 0).symm)
      · set θ : ℝ := 2 * Real.pi * t / T₀
        have hθ : θ ∈ Ico 0 (2 * Real.pi) :=
          ⟨div_nonneg (mul_nonneg Real.two_pi_pos.le ht.1) hT₀.le,
            (div_lt_iff₀ hT₀).mpr (by nlinarith [Real.two_pi_pos])⟩
        let ζ : Metric.sphere (0 : ℂ) 1 :=
          ⟨Complex.exp ((θ : ℂ) * Complex.I), by
            rw [Metric.mem_sphere, dist_zero_right, Complex.norm_exp_ofReal_mul_I]⟩
        refine ⟨ζ, ?_⟩
        dsimp only [fS, ζ]
        congr 1
        have harg : Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) =
            toIocMod Real.two_pi_pos (-Real.pi) θ := Complex.arg_exp_mul_I θ
        have hk1 := toIocMod_sub_self Real.two_pi_pos (-Real.pi) θ
        have hk2 := toIcoMod_sub_self Real.two_pi_pos 0
          (toIocMod Real.two_pi_pos (-Real.pi) θ)
        simp only [zsmul_eq_mul, Int.cast_neg] at hk1 hk2
        set k : ℤ :=
          -toIocDiv Real.two_pi_pos (-Real.pi) θ -
            toIcoDiv Real.two_pi_pos 0 (toIocMod Real.two_pi_pos (-Real.pi) θ)
        have hk_cast : (k : ℝ) = -(toIocDiv Real.two_pi_pos (-Real.pi) θ : ℝ) -
            (toIcoDiv Real.two_pi_pos 0 (toIocMod Real.two_pi_pos (-Real.pi) θ) : ℝ) := by
          dsimp only [k]; push_cast; ring
        have hmod : toIcoMod Real.two_pi_pos 0 (Complex.arg (Complex.exp ((θ : ℂ) * Complex.I))) =
            θ + (k : ℝ) * (2 * Real.pi) := by
          rw [harg, hk_cast]; linarith
        rw [hmod]
        have hdiv : T₀ * (θ + (k : ℝ) * (2 * Real.pi)) / (2 * Real.pi) =
            t + (k : ℝ) * T₀ := by
          dsimp only [θ]; field_simp [hT₀.ne', Real.pi_ne_zero]
        rw [hdiv]
        exact Function.Periodic.int_mul hper₀ k t
  -- Apply `jordan_curve_separation` and pull back to `ℝ × ℝ`
  obtain ⟨UC, VC, hUC_open, hVC_open, hUC_conn, hVC_conn, hUC_bdd, hVC_unbdd,
      hUV_disj, hUV_cov, hfrUC, hfrVC⟩ :=
    MathlibExt.Topology.Geometric.JordanSchoenfliesWanted.jordan_curve_separation
      fS hfS_cont hfS_inj
  let D : Set (ℝ × ℝ) := hHomeo ⁻¹' UC
  let V : Set (ℝ × ℝ) := hHomeo ⁻¹' VC
  have hD_open : IsOpen D := hUC_open.preimage hHomeo.continuous
  have hV_open : IsOpen V := hVC_open.preimage hHomeo.continuous
  have hD_conn : IsConnected D := by
    have : D = hHomeo.symm '' UC := by
      ext w
      simp only [D, Set.mem_preimage, Set.mem_image]
      exact ⟨fun h => ⟨hHomeo w, h, hHomeo.symm_apply_apply w⟩,
        fun ⟨c, hc, hcw⟩ => by rw [← hcw, hHomeo.apply_symm_apply]; exact hc⟩
    rw [this]
    exact hUC_conn.image hHomeo.symm hHomeo.symm.continuous.continuousOn
  have hD_bdd : Bornology.IsBounded D := by
    obtain ⟨R, hR⟩ := hUC_bdd.subset_closedBall (0 : ℂ)
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨R, fun w hw => ?_⟩
    have hc := hR hw
    rw [Metric.mem_closedBall, dist_zero_right] at hc ⊢
    rw [Prod.norm_def]
    have hre : |w.1| ≤ ‖eC w‖ := by simpa [eC] using Complex.abs_re_le_norm (eC w)
    have him : |w.2| ≤ ‖eC w‖ := by simpa [eC] using Complex.abs_im_le_norm (eC w)
    exact max_le (hre.trans hc) (him.trans hc)
  have hDV_disj : Disjoint D V := hUV_disj.preimage hHomeo
  have hDV_cov : D ∪ V = (z '' Icc 0 T₀)ᶜ := by
    ext w
    simp only [D, V, Set.mem_union, Set.mem_preimage, Set.mem_compl_iff]
    have hmem : hHomeo w ∈ UC ∪ VC ↔ hHomeo w ∉ range fS := by rw [hUV_cov]; rfl
    rw [← Set.mem_union, hmem, hrange_fS]
    simp [hHomeo, heC_left.injective.mem_set_image]
  have hfrD : frontier D = z '' Icc 0 T₀ := by
    have h1 := hHomeo.preimage_frontier UC
    rw [hfrUC, hrange_fS] at h1
    rw [← h1]
    ext w
    simp [hHomeo, heC_left.injective.mem_set_image]
  have hfrV : frontier V = z '' Icc 0 T₀ := by
    have h1 := hHomeo.preimage_frontier VC
    rw [hfrVC, hrange_fS] at h1
    rw [← h1]
    ext w
    simp [hHomeo, heC_left.injective.mem_set_image]
  -- Show `D ⊆ Q := {(x, y) | 0 < x ∧ 0 < y}` since `Qᶜ` is connected, unbounded, and avoids `z`
  let Q : Set (ℝ × ℝ) := {w : ℝ × ℝ | 0 < w.1 ∧ 0 < w.2}
  have hQ_open : IsOpen Q :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have hD_sub_Q : D ⊆ Q := by
    have hQc_conn : IsConnected Qᶜ := by
      have hQc_eq : Qᶜ = {w : ℝ × ℝ | w.1 ≤ 0} ∪ {w : ℝ × ℝ | w.2 ≤ 0} := by
        ext w; simp only [Q, mem_compl_iff, mem_ofPred_eq, mem_union, not_and_or, not_lt]
      rw [hQc_eq]
      have h1 : IsPreconnected {w : ℝ × ℝ | w.1 ≤ 0} :=
        (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear 0).isPreconnected
      have h2 : IsPreconnected {w : ℝ × ℝ | w.2 ≤ 0} :=
        (convex_halfSpace_le (LinearMap.snd ℝ ℝ ℝ).isLinear 0).isPreconnected
      exact ⟨⟨((0 : ℝ), (0 : ℝ)), Or.inl (show (0 : ℝ) ≤ 0 from le_rfl)⟩,
        h1.union' ⟨((0 : ℝ), (0 : ℝ)), show (0 : ℝ) ≤ 0 from le_rfl,
          show (0 : ℝ) ≤ 0 from le_rfl⟩ h2⟩
    have hQc_sub : Qᶜ ⊆ D ∪ V := by
      rw [hDV_cov]
      rintro w hw ⟨t, _, rfl⟩
      exact hw (hpos t)
    have hQc_or : Qᶜ ⊆ D ∨ Qᶜ ⊆ V :=
      hQc_conn.isPreconnected.subset_or_subset hD_open hV_open hDV_disj hQc_sub
    have hQc_V : Qᶜ ⊆ V := hQc_or.resolve_left fun hQcD => by
      obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall (0 : ℝ × ℝ)
      have hmem : (-(|R| + 1), (0 : ℝ)) ∈ Qᶜ := by simp [Q]
      have hb := hR (hQcD hmem)
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hb
      have h1 : |-(|R| + 1)| ≤ R := (le_max_left _ _).trans hb
      rw [abs_neg, abs_of_pos (by positivity)] at h1
      linarith [le_abs_self R]
    intro w hwD
    by_contra hwQ
    exact Set.disjoint_left.mp hDV_disj hwD (hQc_V hwQ)
  -- Orient `z` on `[0, T₀]` so its left normal points into `D`
  obtain ⟨γ, hγ_cd, hγ_closed, hγ_inj, hγ_img, hγ_cases, hγ_inward⟩ :=
    exists_oriented_param hT₀ hz_cd hper₀ hinj hdne hD_open hV_open hDV_disj hDV_cov hfrD hfrV
  -- Apply `MetaMathlibExt.greens_theorem` with Dulac multiplier `1 / (x y)`
  let L : ℝ × ℝ → ℝ := fun w => -(p.field w).2 / (w.1 * w.2)
  let M : ℝ × ℝ → ℝ := fun w => (p.field w).1 / (w.1 * w.2)
  have hL_eq : ∀ w ∈ Q, L w = -(p.toParams.predatorRate w.1 - p.c * p.ξ * w.2) / w.1 := by
    intro w hw
    dsimp only [L]
    rw [p.field_snd]
    field_simp [hw.1.ne', hw.2.ne']
  have hM_eq : ∀ w ∈ Q, M w = (1 - w.1 / p.γ) / w.2 - 1 / (1 + p.α * p.ξ + w.1) := by
    intro w hw
    dsimp only [M]
    rw [p.field_fst]
    have hD_pos : 0 < 1 + p.α * p.ξ + w.1 := by linarith [one_add_mul_pos p, hw.1]
    field_simp [hw.1.ne', hw.2.ne', hD_pos.ne']
  have hL_cd : ContDiffOn ℝ 1 L Q := by
    have h1 : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => -(extField p w).2 / (w.1 * w.2)) Q :=
      ((contDiff_snd.comp (contDiff_extField p)).neg.contDiffOn).div
        (contDiff_fst.mul contDiff_snd).contDiffOn fun w hw => mul_ne_zero hw.1.ne' hw.2.ne'
    refine h1.congr fun w hw => ?_
    simp only [L, extField_eq_field p hw.1.le]
  have hM_cd : ContDiffOn ℝ 1 M Q := by
    have h1 : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => (extField p w).1 / (w.1 * w.2)) Q :=
      ((contDiff_fst.comp (contDiff_extField p)).contDiffOn).div
        (contDiff_fst.mul contDiff_snd).contDiffOn fun w hw => mul_ne_zero hw.1.ne' hw.2.ne'
    refine h1.congr fun w hw => ?_
    simp only [M, extField_eq_field p hw.1.le]
  have hγ_Q : ∀ t ∈ Icc 0 T₀, γ t ∈ Q := fun t _ => by
    rcases hγ_cases with rfl | rfl
    · exact hpos t
    · exact hpos (T₀ - t)
  have hgreen := MetaMathlibExt.greens_theorem Q D 0 T₀ γ L M hQ_open hD_sub_Q hD_bdd
    hD_open.measurableSet hL_cd hM_cd hT₀ hγ_cd.continuous.continuousOn hγ_closed hγ_inj
    (fun t ht heq => ht.1.ne' (hγ_inj ⟨ht.1.le, ht.2⟩ ⟨le_rfl, hT₀⟩ heq))
    (hγ_img.trans hfrD.symm) hγ_Q
    ⟨{0, T₀}, by simp, by simp, by
      intro s hs; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [hT₀.le],
      hγ_cd.contDiffOn,
      fun _ _ _ _ _ _ => hγ_cd.contDiffOn,
      fun t ht => hγ_inward t ht.1⟩
  -- Line integral (LHS) is identically 0
  have hLHS : ∫ t in (0 : ℝ)..T₀,
      (L (γ t) * deriv (fun s => (γ s).1) t + M (γ t) * deriv (fun s => (γ s).2) t) = 0 := by
    have hzero : ∀ t, L (γ t) * deriv (fun s => (γ s).1) t +
        M (γ t) * deriv (fun s => (γ s).2) t = 0 := by
      intro t
      have hd1 : deriv (fun s => (γ s).1) t = (deriv γ t).1 :=
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t
          (hγ_cd.differentiable one_ne_zero t).hasDerivAt).deriv
      have hd2 : deriv (fun s => (γ s).2) t = (deriv γ t).2 :=
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t
          (hγ_cd.differentiable one_ne_zero t).hasDerivAt).deriv
      rw [hd1, hd2]
      dsimp only [L, M]
      rcases hγ_cases with rfl | rfl
      · rw [(hz_ext t).deriv, extField_eq_field p (hpos t).1.le]; ring
      · have hdt : deriv (fun s => z (T₀ - s)) t = -deriv z (T₀ - t) := by
          have h1 : HasDerivAt (fun s => z (T₀ - s)) (-deriv z (T₀ - t)) t := by
            have h := (hz_ext (T₀ - t)).scomp t ((hasDerivAt_id t).const_sub T₀)
            simpa [Function.comp_def, (hz_ext (T₀ - t)).deriv] using h
          exact h1.deriv
        rw [hdt, (hz_ext (T₀ - t)).deriv, extField_eq_field p (hpos (T₀ - t)).1.le]
        simp only [Prod.fst_neg, Prod.snd_neg]; ring
    simp [hzero]
  -- Area integral (RHS) is strictly negative
  have hdiv_eq : ∀ w ∈ Q,
      deriv (fun x => M (x, w.2)) w.1 - deriv (fun y => L (w.1, y)) w.2 =
        -1 / (p.γ * w.2) + 1 / (1 + p.α * p.ξ + w.1) ^ 2 - p.c * p.ξ / w.1 := by
    intro w hwQ
    have hwx : 0 < w.1 := hwQ.1
    have hwy : 0 < w.2 := hwQ.2
    have hDpx : 0 < 1 + p.α * p.ξ + w.1 := by linarith [one_add_mul_pos p]
    have hdM : HasDerivAt (fun x => M (x, w.2))
        (-1 / (p.γ * w.2) + 1 / (1 + p.α * p.ξ + w.1) ^ 2) w.1 := by
      have hev : (fun x => M (x, w.2)) =ᶠ[𝓝 w.1]
          fun x => (1 - x / p.γ) / w.2 - 1 / (1 + p.α * p.ξ + x) := by
        filter_upwards [Ioi_mem_nhds hwx] with x hx
        exact hM_eq (x, w.2) ⟨hx, hwy⟩
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have h1 : HasDerivAt (fun x => (1 - x / p.γ) / w.2) (-(1 / p.γ) / w.2) w.1 :=
        (((hasDerivAt_id w.1).div_const p.γ).const_sub 1).div_const w.2
      have h2 : HasDerivAt (fun x => 1 / (1 + p.α * p.ξ + x))
          (-(1 : ℝ) / (1 + p.α * p.ξ + w.1) ^ 2) w.1 := by
        have hlin : HasDerivAt (fun x => 1 + p.α * p.ξ + x) 1 w.1 :=
          (hasDerivAt_id w.1).const_add (1 + p.α * p.ξ)
        have hdiv := (hasDerivAt_const w.1 (1 : ℝ)).div hlin hDpx.ne'
        refine (hdiv.congr_deriv ?_)
        ring
      refine (h1.sub h2).congr_deriv ?_
      field_simp [p.γ_pos.ne', hwy.ne', hDpx.ne']; ring
    have hdL : HasDerivAt (fun y => L (w.1, y)) (p.c * p.ξ / w.1) w.2 := by
      have hev : (fun y => L (w.1, y)) =ᶠ[𝓝 w.2]
          fun y => -(p.toParams.predatorRate w.1 - p.c * p.ξ * y) / w.1 := by
        filter_upwards [Ioi_mem_nhds hwy] with y hy
        exact hL_eq (w.1, y) ⟨hwx, hy⟩
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have h1 : HasDerivAt (fun y => -(p.toParams.predatorRate w.1 - p.c * p.ξ * y) / w.1)
          (-(-(p.c * p.ξ * 1)) / w.1) w.2 :=
        ((((hasDerivAt_id w.2).const_mul (p.c * p.ξ)).const_sub
          (p.toParams.predatorRate w.1)).neg).div_const w.1
      refine h1.congr_deriv ?_; ring
    rw [hdM.deriv, hdL.deriv]
  have hdiv_neg : ∀ w ∈ D,
      deriv (fun x => M (x, w.2)) w.1 - deriv (fun y => L (w.1, y)) w.2 < 0 := by
    intro w hwD
    have hwQ : w ∈ Q := hD_sub_Q hwD
    rw [hdiv_eq w hwQ]
    have hwx : 0 < w.1 := hwQ.1
    have hwy : 0 < w.2 := hwQ.2
    have hDp : 0 < 1 + p.α * p.ξ := one_add_mul_pos p
    have h1 : 1 / (1 + p.α * p.ξ + w.1) ^ 2 < 1 / (2 * (1 + p.α * p.ξ) * w.1) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      nlinarith [sq_nonneg (1 + p.α * p.ξ - w.1)]
    have h2 : 1 / (2 * (1 + p.α * p.ξ) * w.1) < p.c * p.ξ / w.1 := by
      have hc' : 1 / (2 * (1 + p.α * p.ξ)) < p.c * p.ξ := by
        have := (div_lt_iff₀ (by positivity : 0 < 2 * p.ξ * (1 + p.α * p.ξ))).mp hc
        rw [div_lt_iff₀ (by positivity : 0 < 2 * (1 + p.α * p.ξ))]
        linarith
      have := div_lt_div_of_pos_right hc' hwx
      rwa [div_div] at this
    have h3 : 0 < 1 / (p.γ * w.2) := by have := p.γ_pos; positivity
    linarith [show -1 / (p.γ * w.2) = -(1 / (p.γ * w.2)) by ring]
  have hRHS_neg : ∫ w in D,
      (deriv (fun x => M (x, w.2)) w.1 - deriv (fun y => L (w.1, y)) w.2) ∂volume < 0 := by
    have hD_pos : 0 < volume D := hD_open.measure_pos volume hD_conn.nonempty
    have hint : IntegrableOn (fun w : ℝ × ℝ =>
        deriv (fun x => M (x, w.2)) w.1 - deriv (fun y => L (w.1, y)) w.2) D volume := by
      have hclD : closure D ⊆ Q := by
        rw [closure_eq_self_union_frontier, hfrD]
        exact union_subset hD_sub_Q (by rintro _ ⟨t, _, rfl⟩; exact hpos t)
      have hcont : ContinuousOn (fun w : ℝ × ℝ =>
          -1 / (p.γ * w.2) + 1 / (1 + p.α * p.ξ + w.1) ^ 2 - p.c * p.ξ / w.1) (closure D) := by
        refine (((continuousOn_const.div (continuousOn_const.mul continuousOn_snd)
          fun w hw => mul_ne_zero p.γ_pos.ne' (hclD hw).2.ne').add
          (continuousOn_const.div
            ((continuousOn_const.add continuousOn_fst).pow 2)
            fun w hw => pow_ne_zero 2 (by
              have h1 := one_add_mul_pos p; have h2 := (hclD hw).1
              change 1 + p.α * p.ξ + w.1 ≠ 0; linarith))).sub
          (continuousOn_const.div continuousOn_fst fun w hw => (hclD hw).1.ne'))
      have hint0 := (hcont.integrableOn_compact (μ := volume) hD_bdd.isCompact_closure).mono_set
        subset_closure
      refine hint0.congr_fun (fun w hw => (hdiv_eq w (hD_sub_Q hw)).symm) hD_open.measurableSet
    have hpos_neg : 0 < ∫ w in D,
        -(deriv (fun x => M (x, w.2)) w.1 - deriv (fun y => L (w.1, y)) w.2) ∂volume := by
      refine MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ hint.neg |>.mpr ?_
      · exact (ae_restrict_iff' hD_open.measurableSet).mpr
          (Eventually.of_forall fun w hw => by
            change 0 ≤ -(deriv (fun x => M (x, w.2)) w.1 - deriv (fun y => L (w.1, y)) w.2)
            linarith [hdiv_neg w hw])
      · have hsupp : Function.support (-(fun w : ℝ × ℝ =>
            deriv (fun x => M (x, w.2)) w.1 - deriv (fun y => L (w.1, y)) w.2)) ∩ D = D := by
          ext w
          simp only [Set.mem_inter_iff, Function.mem_support, Pi.neg_apply,
            and_iff_right_iff_imp]
          intro hw; linarith [hdiv_neg w hw]
        rw [hsupp]
        exact hD_pos
    rw [MeasureTheory.integral_neg] at hpos_neg
    linarith
  linarith [hgreen, hLHS, hRHS_neg]

end Dulac

/-! ## Section 3: Poincaré–Bendixson wrapper, `y`-lower bound, and saddle exclusion -/

section GlobalDynamics

/-- The ω-limit set `⋂ s, closure (z '' [s, ∞))` of a curve `z : ℝ → ℝ × ℝ`. -/
private def omegaSet (z : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  ⋂ s : ℝ, closure (z '' Ici s)

private lemma mem_omegaSet_iff {z : ℝ → ℝ × ℝ} {w : ℝ × ℝ} :
    w ∈ omegaSet z ↔ ∀ M : ℝ, ∀ ε > 0, ∃ t ≥ M, dist (z t) w < ε := by
  simp only [omegaSet, mem_iInter, Metric.mem_closure_iff]
  constructor
  · intro h M ε hε
    obtain ⟨y, ⟨t, ht, rfl⟩, hdist⟩ := h M ε hε
    exact ⟨t, ht, by simpa [dist_comm] using hdist⟩
  · intro h s ε hε
    obtain ⟨t, ht, hdist⟩ := h s ε hε
    exact ⟨z t, ⟨t, ht, rfl⟩, by simpa [dist_comm] using hdist⟩

/-- At `x = 0`, `p.toParams.predatorRate 0 = p.c * p.ξ * p.pestFreeDensity`. -/
private lemma predatorRate_zero_eq (p : Params) (hξ : 0 < p.ξ) :
    p.toParams.predatorRate 0 = p.c * p.ξ * p.pestFreeDensity := by
  set D : ℝ := 1 + p.α * p.ξ
  have hD : 0 < D := one_add_mul_pos p
  have h1 : p.toParams.predatorRate 0 = p.β * p.ξ / D - p.δ := by
    unfold Domains.Biology.Ecology.AdditionalFoodPredatorPest.Params.predatorRate
    change p.β * (0 + p.ξ) / (D + 0) - p.δ = p.β * p.ξ / D - p.δ
    simp only [zero_add, add_zero]
  have h2 : p.pestFreeDensity = ((p.β - p.δ * p.α) * p.ξ - p.δ) / (p.c * p.ξ * D) := rfl
  rw [h1, h2]
  have hD_def : D = 1 + p.α * p.ξ := rfl
  field_simp [p.c_pos.ne', hξ.ne', hD.ne']
  rw [hD_def]
  ring

/-- Under the standing hypotheses, `predatorRate x ≥ c ξ y*` for all `x ≥ 0`. -/
private lemma predatorRate_ge_pestFree (p : Params) (hα : p.α < 1) (hβ : p.δ * p.α < p.β)
    (hξ₁ : p.δ / (p.β - p.δ * p.α) < p.ξ) (hξ₂ : p.ξ < 1 / (1 - p.α))
    {x : ℝ} (hx : 0 ≤ x) :
    p.c * p.ξ * p.pestFreeDensity ≤ p.toParams.predatorRate x := by
  obtain ⟨hξ, _, hξD, _⟩ := p.standing_consequences hα hβ hξ₁ hξ₂
  have hD : 0 < 1 + p.α * p.ξ := one_add_mul_pos p
  have hDx : 0 < 1 + p.α * p.ξ + x := by linarith
  rw [← predatorRate_zero_eq p hξ]
  change p.β * (0 + p.ξ) / (1 + p.α * p.ξ + 0) - p.δ ≤
    p.β * (x + p.ξ) / (1 + p.α * p.ξ + x) - p.δ
  simp only [zero_add, add_zero]
  have hdiff : p.β * (x + p.ξ) / (1 + p.α * p.ξ + x) - p.β * p.ξ / (1 + p.α * p.ξ) =
      p.β * x * (1 + p.α * p.ξ - p.ξ) / ((1 + p.α * p.ξ + x) * (1 + p.α * p.ξ)) := by
    rw [div_sub_div _ _ hDx.ne' hD.ne']
    ring
  have hnn : 0 ≤ p.β * x * (1 + p.α * p.ξ - p.ξ) / ((1 + p.α * p.ξ + x) * (1 + p.α * p.ξ)) :=
    div_nonneg (mul_nonneg (mul_nonneg p.β_pos.le hx) (by linarith)) (mul_nonneg hDx.le hD.le)
  linarith

/-- Lower barrier for `y`: if `y' ≥ c ξ y (y* - y)` and `y(t₀) ≥ m` with `0 < m ≤ y*`, then
`y(t) ≥ m` for all `t ≥ t₀`. -/
private lemma snd_ge_of_barrier (p : Params) (hα : p.α < 1) (hβ : p.δ * p.α < p.β)
    (hξ₁ : p.δ / (p.β - p.δ * p.α) < p.ξ) (hξ₂ : p.ξ < 1 / (1 - p.α))
    {z : ℝ → ℝ × ℝ} (hz : IsForwardSolution p.field z)
    (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) {t₀ m : ℝ} (ht₀ : 0 ≤ t₀)
    (hm_le : m ≤ p.pestFreeDensity) (hstart : m ≤ (z t₀).2) :
    ∀ t ≥ t₀, m ≤ (z t).2 := by
  obtain ⟨hξ, _, _, _⟩ := p.standing_consequences hα hβ hξ₁ hξ₂
  intro t ht
  by_contra hlt
  push Not at hlt
  set S : Set ℝ := {u ∈ Icc t₀ t | m ≤ (z u).2}
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht⟩, hstart⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hu => hu.1.2⟩
  set s : ℝ := sSup S
  have hs_ge : t₀ ≤ s := le_csSup hS_bdd ⟨⟨le_rfl, ht⟩, hstart⟩
  have hs_le : s ≤ t := csSup_le hS_ne fun _ hu => hu.1.2
  have hcont_y : ContinuousOn (fun u => (z u).2) (Icc t₀ t) := fun u hu =>
    (p.hasDerivAt_snd hz (ht₀.trans hu.1)).continuousAt.continuousWithinAt
  have hys : m ≤ (z s).2 := by
    have hmem : s ∈ closure S := csSup_mem_closure hS_ne hS_bdd
    have hcl : IsClosed S := hcont_y.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    exact (hcl.closure_subset_iff.mpr subset_rfl hmem).2
  have hs_lt : s < t := lt_of_le_of_ne hs_le fun hEq => by rw [hEq] at hys; linarith
  have hlt_on : ∀ u ∈ Ioc s t, (z u).2 < m := fun u hu => by
    by_contra hge; push Not at hge
    have : u ≤ s := le_csSup hS_bdd ⟨⟨hs_ge.trans hu.1.le, hu.2⟩, hge⟩
    linarith [hu.1]
  have hderiv_nonneg : ∀ u ∈ Ioo s t, 0 ≤ deriv (fun v => (z v).2) u := by
    intro u hu
    have hu0 : 0 ≤ u := ht₀.trans (hs_ge.trans hu.1.le)
    rw [(p.hasDerivAt_snd hz hu0).deriv]
    have hx_pos : 0 < (z u).1 := p.fst_pos hz h₀₁ hu0
    have hy_pos : 0 < (z u).2 := p.snd_pos hz h₀₁ h₀₂ hu0
    have hrate := predatorRate_ge_pestFree p hα hβ hξ₁ hξ₂ hx_pos.le
    have hylt : (z u).2 < m := hlt_on u ⟨hu.1, hu.2.le⟩
    have hmul : p.c * p.ξ * (z u).2 ≤ p.c * p.ξ * p.pestFreeDensity :=
      mul_le_mul_of_nonneg_left (hylt.le.trans hm_le) (mul_nonneg p.c_pos.le hξ.le)
    exact mul_nonneg hy_pos.le (by linarith)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc s t)
    (hcont_y.mono (Icc_subset_Icc hs_ge le_rfl))
    (fun u hu => by
      rw [interior_Icc] at hu
      have hd := p.hasDerivAt_snd hz (ht₀.trans (hs_ge.trans hu.1.le))
      exact hd.differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [interior_Icc] at hu; exact hderiv_nonneg u hu)
  have hle : (z s).2 ≤ (z t).2 := hmono ⟨le_rfl, hs_lt.le⟩ ⟨hs_lt.le, le_rfl⟩ hs_lt.le
  linarith

/-- Eventual lower bound: for every `η > 0`, eventually `y* - η ≤ (z t).2`. -/
private lemma eventually_snd_ge_sub (p : Params) (hα : p.α < 1) (hβ : p.δ * p.α < p.β)
    (hξ₁ : p.δ / (p.β - p.δ * p.α) < p.ξ) (hξ₂ : p.ξ < 1 / (1 - p.α))
    {z : ℝ → ℝ × ℝ} (hz : IsForwardSolution p.field z)
    (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) {η : ℝ} (hη : 0 < η) :
    ∃ T₁ ≥ 0, ∀ t ≥ T₁, p.pestFreeDensity - η ≤ (z t).2 := by
  obtain ⟨hξ, hv, _, _⟩ := p.standing_consequences hα hβ hξ₁ hξ₂
  have hy_star_pos : 0 < p.pestFreeDensity := p.pestFreeDensity_pos hξ hv
  set m₀ : ℝ := min (z 0).2 p.pestFreeDensity
  have hm₀_pos : 0 < m₀ := lt_min h₀₂ hy_star_pos
  have hy_ge_m₀ : ∀ t ≥ 0, m₀ ≤ (z t).2 :=
    snd_ge_of_barrier p hα hβ hξ₁ hξ₂ hz h₀₁ h₀₂ le_rfl (min_le_right _ _) (min_le_left _ _)
  by_cases hreach : ∃ T₁ ≥ 0, p.pestFreeDensity - η ≤ (z T₁).2
  · obtain ⟨T₁, hT₁, hge⟩ := hreach
    exact ⟨T₁, hT₁, snd_ge_of_barrier p hα hβ hξ₁ hξ₂ hz h₀₁ h₀₂ hT₁ (by linarith) hge⟩
  · exfalso
    push Not at hreach
    -- If `y(t) < y* - η` for all `t ≥ 0`, then `y'(t) ≥ c ξ m₀ η > 0`, contradicting `y(t) < y*`
    set κ : ℝ := p.c * p.ξ * m₀ * η
    have hκ_pos : 0 < κ := by have := p.c_pos; positivity
    have hderiv_ge : ∀ t ≥ 0, κ ≤ deriv (fun u => (z u).2) t := by
      intro t ht
      rw [(p.hasDerivAt_snd hz ht).deriv]
      have hx_pos : 0 < (z t).1 := p.fst_pos hz h₀₁ ht
      have hrate := predatorRate_ge_pestFree p hα hβ hξ₁ hξ₂ hx_pos.le
      have hyt_lt : (z t).2 < p.pestFreeDensity - η := hreach t ht
      have hyt_ge : m₀ ≤ (z t).2 := hy_ge_m₀ t ht
      have h1 : p.c * p.ξ * η ≤ p.toParams.predatorRate (z t).1 - p.c * p.ξ * (z t).2 := by
        have : p.c * p.ξ * (z t).2 ≤ p.c * p.ξ * (p.pestFreeDensity - η) :=
          mul_le_mul_of_nonneg_left hyt_lt.le (by have := p.c_pos; positivity)
        linarith
      calc κ = m₀ * (p.c * p.ξ * η) := by dsimp only [κ]; ring
        _ ≤ (z t).2 * (p.toParams.predatorRate (z t).1 - p.c * p.ξ * (z t).2) :=
            mul_le_mul hyt_ge h1 (by have := p.c_pos; positivity) (hm₀_pos.le.trans hyt_ge)
    set T_big : ℝ := (p.pestFreeDensity - (z 0).2) / κ + 1
    have hT_big_pos : 0 < T_big := by
      have : (z 0).2 < p.pestFreeDensity - η := hreach 0 le_rfl
      have : 0 < p.pestFreeDensity - (z 0).2 := by linarith
      dsimp only [T_big]; positivity
    have hmono : MonotoneOn (fun t => (z t).2 - κ * t) (Icc 0 T_big) := by
      have hcont_y : ContinuousOn (fun t => (z t).2) (Icc 0 T_big) := fun t ht =>
        (p.hasDerivAt_snd hz ht.1).continuousAt.continuousWithinAt
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T_big) ?_ ?_ ?_
      · exact hcont_y.sub (continuous_const.mul continuous_id).continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact ((p.hasDerivAt_snd hz ht.1.le).sub
          ((hasDerivAt_id t).const_mul κ)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun u => (z u).2 - κ * u) (deriv (fun u => (z u).2) t - κ) t := by
          have h1 := p.hasDerivAt_snd hz ht.1.le
          have h2 : HasDerivAt (fun u => κ * u) κ t := by simpa using (hasDerivAt_id t).const_mul κ
          rw [← h1.deriv] at h1
          exact h1.sub h2
        rw [hd.deriv]; linarith [hderiv_ge t ht.1.le]
    have hle := hmono ⟨le_rfl, hT_big_pos.le⟩ ⟨hT_big_pos.le, le_rfl⟩ hT_big_pos.le
    simp only [mul_zero, sub_zero] at hle
    have hbig : p.pestFreeDensity ≤ (z T_big).2 := by
      have : κ * T_big = p.pestFreeDensity - (z 0).2 + κ := by
        dsimp only [T_big]; field_simp [hκ_pos.ne']
      linarith
    linarith [hreach T_big hT_big_pos.le]

/-- Every point of `omegaSet z` has `y ≥ p.pestFreeDensity` (hence `y > 0`). -/
private lemma pestFreeDensity_le_of_mem_omegaSet (p : Params) (hα : p.α < 1) (hβ : p.δ * p.α < p.β)
    (hξ₁ : p.δ / (p.β - p.δ * p.α) < p.ξ) (hξ₂ : p.ξ < 1 / (1 - p.α))
    {z : ℝ → ℝ × ℝ} (hz : IsForwardSolution p.field z)
    (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) {w : ℝ × ℝ} (hw : w ∈ omegaSet z) :
    p.pestFreeDensity ≤ w.2 := by
  by_contra hlt
  push Not at hlt
  set η : ℝ := (p.pestFreeDensity - w.2) / 3
  have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨T₁, _, hge⟩ := eventually_snd_ge_sub p hα hβ hξ₁ hξ₂ hz h₀₁ h₀₂ hη
  obtain ⟨t, ht, hdist⟩ := mem_omegaSet_iff.mp hw T₁ η hη
  have h1 : |(z t).2 - w.2| < η := lt_of_le_of_lt (le_max_right _ _) (by
    simpa [Prod.dist_eq, Real.dist_eq] using hdist)
  have h2 := hge t ht
  dsimp only [η] at h1 h2
  linarith [(abs_lt.mp h1).2]

/-- A non-constant periodic solution of `extField p` in `[0, ∞)²` stays strictly in `(0, ∞)²`. -/
private lemma periodic_pos_of_nonneg (p : Params) {β : ℝ → ℝ × ℝ} {T : ℝ}
    (hT : 0 < T) (hβ : ∀ t, HasDerivAt β (extField p (β t)) t)
    (hper : ∀ t, β (t + T) = β t) (hnonneg : ∀ t, 0 ≤ (β t).1 ∧ 0 ≤ (β t).2)
    (hFne : extField p (β 0) ≠ 0) :
    ∀ t, 0 < (β t).1 ∧ 0 < (β t).2 := by
  have hFne_all : ∀ t, extField p (β t) ≠ 0 := by
    intro t₀ h0
    have hconst : ∀ t, β t = β t₀ :=
      extField_eq_of_eq_at p hβ (fun t => by rw [h0]; exact hasDerivAt_const t (β t₀)) rfl
    have hβ0 : β 0 = β t₀ := hconst 0
    rw [hβ0] at hFne
    exact hFne h0
  have hβ_cont : Continuous β := continuous_iff_continuousAt.mpr fun t => (hβ t).continuousAt
  have hβ_field : ∀ t, HasDerivAt β (p.field (β t)) t := fun t => by
    rw [← extField_eq_field p (hnonneg t).1]; exact hβ t
  -- First component is strictly positive everywhere
  have hfst : ∀ t, 0 < (β t).1 := by
    intro t
    refine lt_of_le_of_ne (hnonneg t).1 fun h0 => ?_
    -- If `(β t).1 = 0`, then `(β s).1 = 0` for all `s` (by `fst_pos` via periodicity)
    have hall0 : ∀ s, (β s).1 = 0 := by
      intro s
      by_contra hs_ne
      have hs_pos : 0 < (β s).1 := lt_of_le_of_ne (hnonneg s).1 (Ne.symm hs_ne)
      -- Choose `k : ℕ` so `s ≤ t + k * T`; shift solution starting at `s`
      set k : ℕ := Nat.ceil (max (s - t) 0 / T) + 1
      have hkt : s ≤ t + (k : ℝ) * T := by
        have h1 : max (s - t) 0 / T ≤ (Nat.ceil (max (s - t) 0 / T) : ℝ) := Nat.le_ceil _
        have h2 : max (s - t) 0 ≤ (Nat.ceil (max (s - t) 0 / T) : ℝ) * T :=
          (div_le_iff₀ hT).mp h1
        have h3 : (k : ℝ) = (Nat.ceil (max (s - t) 0 / T) : ℝ) + 1 := by
          dsimp only [k]; push_cast; ring
        have : s - t ≤ max (s - t) 0 := le_max_left _ _
        nlinarith
      let βs : ℝ → ℝ × ℝ := fun u => β (u + s)
      have hβs : IsForwardSolution p.field βs := fun u _ => by
        simpa [βs] using (hβ_field (u + s)).comp_add_const u s
      have hpos_end := p.fst_pos hβs (by simpa [βs] using hs_pos) (sub_nonneg.mpr hkt)
      have hend : (βs (t + (k : ℝ) * T - s)).1 = (β t).1 := by
        simp only [βs, sub_add_cancel]
        rw [show t + (k : ℝ) * T = t + ((k : ℤ) : ℝ) * T by push_cast; ring,
          Function.Periodic.int_mul hper k t]
      rw [hend, ← h0] at hpos_end
      exact lt_irrefl 0 hpos_end
    -- On `{x = 0}`, maximize `(β s).2` on `[0, T]` to get a zero of `extField p`
    obtain ⟨tm, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
      (continuous_snd.comp hβ_cont).continuousOn
    have hglob : IsMaxOn (fun u => (β u).2) univ tm := by
      intro u _
      set u' : ℝ := toIcoMod hT 0 u
      have hu' : u' ∈ Icc 0 T := by
        have h := toIcoMod_mem_Ico hT 0 u
        exact ⟨h.1, by simpa using h.2.le⟩
      have hk := toIcoMod_sub_self hT 0 u
      simp only [zsmul_eq_mul, Int.cast_neg] at hk
      have hβ_eq : β u' = β u := by
        have : u' = u + ((-toIcoDiv hT 0 u : ℤ) : ℝ) * T := by
          dsimp only [u']; push_cast; linarith
        rw [this, Function.Periodic.int_mul hper (-toIcoDiv hT 0 u) u]
      simpa [Function.comp_def, hβ_eq] using hmax hu'
    have hd2 : (p.field (β tm)).2 = 0 := by
      have h1 : HasDerivAt (fun u => (β u).2) (p.field (β tm)).2 tm :=
        (hasFDerivAt_snd (𝕜 := ℝ) (p := β tm)).comp_hasDerivAt tm (hβ_field tm)
      exact (hglob.isLocalMax univ_mem).hasDerivAt_eq_zero h1
    have hd1 : (p.field (β tm)).1 = 0 := by rw [p.field_fst, hall0 tm]; ring
    have hzero : extField p (β tm) = 0 := by
      rw [extField_eq_field p (hnonneg tm).1]
      exact Prod.ext hd1 hd2
    exact hFne_all tm hzero
  -- Second component is strictly positive everywhere
  have hsnd : ∀ t, 0 < (β t).2 := by
    intro t
    refine lt_of_le_of_ne (hnonneg t).2 fun h0 => ?_
    have hall0 : ∀ s, (β s).2 = 0 := by
      intro s
      by_contra hs_ne
      have hs_pos : 0 < (β s).2 := lt_of_le_of_ne (hnonneg s).2 (Ne.symm hs_ne)
      set k : ℕ := Nat.ceil (max (s - t) 0 / T) + 1
      have hkt : s ≤ t + (k : ℝ) * T := by
        have h1 : max (s - t) 0 / T ≤ (Nat.ceil (max (s - t) 0 / T) : ℝ) := Nat.le_ceil _
        have h2 : max (s - t) 0 ≤ (Nat.ceil (max (s - t) 0 / T) : ℝ) * T :=
          (div_le_iff₀ hT).mp h1
        have h3 : (k : ℝ) = (Nat.ceil (max (s - t) 0 / T) : ℝ) + 1 := by
          dsimp only [k]; push_cast; ring
        have : s - t ≤ max (s - t) 0 := le_max_left _ _
        nlinarith
      let βs : ℝ → ℝ × ℝ := fun u => β (u + s)
      have hβs : IsForwardSolution p.field βs := fun u _ => by
        simpa [βs] using (hβ_field (u + s)).comp_add_const u s
      have hpos_end := p.snd_pos hβs (by simpa [βs] using hfst s)
        (by simpa [βs] using hs_pos) (sub_nonneg.mpr hkt)
      have hend : (βs (t + (k : ℝ) * T - s)).2 = (β t).2 := by
        simp only [βs, sub_add_cancel]
        rw [show t + (k : ℝ) * T = t + ((k : ℤ) : ℝ) * T by push_cast; ring,
          Function.Periodic.int_mul hper k t]
      rw [hend, ← h0] at hpos_end
      exact lt_irrefl 0 hpos_end
    obtain ⟨tm, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
      (continuous_fst.comp hβ_cont).continuousOn
    have hglob : IsMaxOn (fun u => (β u).1) univ tm := by
      intro u _
      set u' : ℝ := toIcoMod hT 0 u
      have hu' : u' ∈ Icc 0 T := by
        have h := toIcoMod_mem_Ico hT 0 u
        exact ⟨h.1, by simpa using h.2.le⟩
      have hk := toIcoMod_sub_self hT 0 u
      simp only [zsmul_eq_mul, Int.cast_neg] at hk
      have hβ_eq : β u' = β u := by
        have : u' = u + ((-toIcoDiv hT 0 u : ℤ) : ℝ) * T := by
          dsimp only [u']; push_cast; linarith
        rw [this, Function.Periodic.int_mul hper (-toIcoDiv hT 0 u) u]
      simpa [Function.comp_def, hβ_eq] using hmax hu'
    have hd1 : (p.field (β tm)).1 = 0 := by
      have h1 : HasDerivAt (fun u => (β u).1) (p.field (β tm)).1 tm :=
        (hasFDerivAt_fst (𝕜 := ℝ) (p := β tm)).comp_hasDerivAt tm (hβ_field tm)
      exact (hglob.isLocalMax univ_mem).hasDerivAt_eq_zero h1
    have hd2 : (p.field (β tm)).2 = 0 := by rw [p.field_snd, hall0 tm]; ring
    have hzero : extField p (β tm) = 0 := by
      rw [extField_eq_field p (hnonneg tm).1]
      exact Prod.ext hd1 hd2
    exact hFne_all tm hzero
  exact fun t => ⟨hfst t, hsnd t⟩

/-- Poincaré–Bendixson dichotomy for bounded positive forward solutions of `p.field`. -/
private lemma poincare_bendixson_pos (p : Params) (hξ : 0 < p.ξ) {z : ℝ → ℝ × ℝ}
    (hz : IsForwardSolution p.field z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    (∃ w ∈ omegaSet z, 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ p.field w = 0) ∨
    (∃ T > 0, ∃ β : ℝ → ℝ × ℝ,
      (∀ t, HasDerivAt β (p.field (β t)) t) ∧ (∀ t, β (t + T) = β t) ∧
      (∀ t, 0 < (β t).1 ∧ 0 < (β t).2) ∧ (∃ t, β t ≠ β 0) ∧ omegaSet z = range β) := by
  -- Boundedness of `z '' Ici 0` from `fst_pos`, `snd_pos`, `fst_le_max`, `snd_le_max`
  have hz_pos : ∀ t ≥ 0, 0 < (z t).1 ∧ 0 < (z t).2 := fun t ht =>
    ⟨p.fst_pos hz h₀₁ ht, p.snd_pos hz h₀₁ h₀₂ ht⟩
  have hbd : Bornology.IsBounded (z '' Ici 0) := by
    set R₁ : ℝ := max (z 0).1 p.γ
    set R₂ : ℝ := max (z 0).2
      (max (p.β * p.ξ / (1 + p.α * p.ξ) - p.δ) (p.β - p.δ) / (p.c * p.ξ))
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨max R₁ R₂, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hx1 : 0 < (z t).1 := (hz_pos t ht).1
    have hy1 : 0 < (z t).2 := (hz_pos t ht).2
    have hx2 : (z t).1 ≤ R₁ := p.fst_le_max hz h₀₁ h₀₂ ht
    have hy2 : (z t).2 ≤ R₂ := p.snd_le_max hξ hz h₀₁ h₀₂ ht
    rw [Real.norm_of_nonneg hx1.le, Real.norm_of_nonneg hy1.le]
    exact max_le (hx2.trans (le_max_left R₁ R₂)) (hy2.trans (le_max_right R₁ R₂))
  -- Linear equivalence between `ℝ × ℝ` and `Plane = EuclideanSpace ℝ (Fin 2)`
  let eP : (ℝ × ℝ) ≃L[ℝ] MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics.Plane :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv
  let F_P : MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics.Plane →
      MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics.Plane :=
    fun v => eP (extField p (eP.symm v))
  have hF_P : ContDiff ℝ 1 F_P :=
    eP.contDiff.comp ((contDiff_extField p).comp eP.symm.contDiff)
  let γ_P : ℝ → MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics.Plane := fun t => eP (z t)
  have hγ_P : IsIntegralCurveOn γ_P (fun _ x => F_P x) (Ici 0) := by
    intro t ht
    have h1 : HasDerivAt z (extField p (z t)) t := by
      rw [extField_eq_field p (hz_pos t ht).1.le]; exact hz t ht
    have h2 := (eP.hasFDerivAt (x := z t)).comp_hasDerivAt t h1
    have h3 : F_P (γ_P t) = eP (extField p (z t)) := by simp [F_P, γ_P]
    dsimp only
    rw [h3]
    exact h2.hasDerivWithinAt
  have hω_nonneg : ∀ w ∈ omegaSet z, 0 ≤ w.1 ∧ 0 ≤ w.2 := by
    intro w hw
    have hcl : IsClosed {u : ℝ × ℝ | 0 ≤ u.1 ∧ 0 ≤ u.2} :=
      (isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_const continuous_snd)
    have hmem : w ∈ closure (z '' Ici 0) := mem_iInter.mp hw 0
    exact hcl.closure_subset_iff.mpr (by
      rintro _ ⟨t, ht, rfl⟩; exact ⟨(hz_pos t ht).1.le, (hz_pos t ht).2.le⟩) hmem
  have hω_map : ∀ w : ℝ × ℝ, w ∈ omegaSet z ↔
      eP w ∈ ⋂ s : ℝ, closure (γ_P '' Ici s) := by
    intro w
    simp only [omegaSet, mem_iInter, γ_P]
    refine forall_congr' fun s => ?_
    have himg : (fun t => eP (z t)) '' Ici s = eP.toHomeomorph '' (z '' Ici s) :=
      (image_image _ _ _).symm
    change w ∈ closure (z '' Ici s) ↔ eP.toHomeomorph w ∈ closure ((fun t => eP (z t)) '' Ici s)
    rw [himg, ← eP.toHomeomorph.image_closure]
    exact eP.toHomeomorph.injective.mem_set_image.symm
  rcases MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics.poincare_bendixson
      F_P hF_P γ_P hγ_P with hunbd | ⟨v₀, hv₀, hvω⟩ | ⟨T, hT, βP, hβP, hperP, hneP, hrangeP⟩
  · exfalso
    apply hunbd
    have : γ_P '' Ici 0 = eP '' (z '' Ici 0) := (image_image _ _ _).symm
    rw [this]
    exact eP.toContinuousLinearMap.lipschitzWith.isBounded_image hbd
  · left
    refine ⟨eP.symm v₀, ?_, ?_⟩
    · rw [hω_map, eP.apply_symm_apply]; exact hvω
    · have hmem : eP.symm v₀ ∈ omegaSet z := by rw [hω_map, eP.apply_symm_apply]; exact hvω
      have hnn := hω_nonneg _ hmem
      refine ⟨hnn.1, hnn.2, ?_⟩
      rw [← extField_eq_field p hnn.1]
      exact eP.map_eq_zero_iff.mp hv₀
  · right
    let β : ℝ → ℝ × ℝ := fun t => eP.symm (βP t)
    have hβ_ext : ∀ t, HasDerivAt β (extField p (β t)) t := by
      intro t
      have h1 : HasDerivAt β (eP.symm (F_P (βP t))) t :=
        (eP.symm.hasFDerivAt (x := βP t)).comp_hasDerivAt t (hβP t)
      have h2 : eP.symm (F_P (βP t)) = extField p (β t) := by simp [F_P, β]
      exact h1.congr_deriv h2
    have hβ_per : ∀ t, β (t + T) = β t := fun t => by simp [β, hperP t]
    have hrange : omegaSet z = range β := by
      ext w
      rw [hω_map, hrangeP]
      constructor
      · rintro ⟨t, ht⟩; exact ⟨t, by simp [β, ht]⟩
      · rintro ⟨t, rfl⟩; exact ⟨t, by simp [β]⟩
    have hβ_nonneg : ∀ t, 0 ≤ (β t).1 ∧ 0 ≤ (β t).2 := fun t =>
      hω_nonneg (β t) (hrange ▸ ⟨t, rfl⟩)
    have hFne : extField p (β 0) ≠ 0 := fun h0 => hneP (by simp [F_P, β, h0])
    have hβ_pos := periodic_pos_of_nonneg p hT hβ_ext hβ_per hβ_nonneg hFne
    have hβ_field : ∀ t, HasDerivAt β (p.field (β t)) t := fun t => by
      rw [← extField_eq_field p (hβ_pos t).1.le]; exact hβ_ext t
    have hβ_ne : ∃ t, β t ≠ β 0 := by
      by_contra hall
      push Not at hall
      have h0 : HasDerivAt β 0 0 := (hasDerivAt_const 0 (β 0)).congr_of_eventuallyEq
        (Eventually.of_forall hall)
      exact hFne ((hβ_ext 0).unique h0)
    exact ⟨T, hT, β, hβ_field, hβ_per, hβ_pos, hβ_ne, hrange⟩

/-- When `c > c₃*`, the pest-free saddle `(0, y*)` cannot belong to `omegaSet z` for any positive
forward solution `z`. -/
private lemma pestFree_not_mem_omegaSet (p : Params) (hα : p.α < 1) (hβ : p.δ * p.α < p.β)
    (hξ₁ : p.δ / (p.β - p.δ * p.α) < p.ξ) (hξ₂ : p.ξ < 1 / (1 - p.α)) (hc₃ : p.c₃ < p.c)
    {z : ℝ → ℝ × ℝ} (hz : IsForwardSolution p.field z)
    (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    (0, p.pestFreeDensity) ∉ omegaSet z := by
  intro hmem
  obtain ⟨hξ, hv, _, _⟩ := p.standing_consequences hα hβ hξ₁ hξ₂
  have hD : 0 < 1 + p.α * p.ξ := one_add_mul_pos p
  have hy_pos : 0 < p.pestFreeDensity := p.pestFreeDensity_pos hξ hv
  have h1sub : 0 < 1 - p.pestFreeDensity / (1 + p.α * p.ξ) :=
    (p.one_sub_pestFreeDensity_div_pos_iff hξ).mpr hc₃
  have hy_lt_D : p.pestFreeDensity < 1 + p.α * p.ξ := by
    have := (div_lt_one hD).mp (by linarith : p.pestFreeDensity / (1 + p.α * p.ξ) < 1)
    exact this
  -- Choose a small box `[0, δ] × [y* - η, y* + η]` where `1 - x/γ - y/(D + x) ≥ m > 0`
  set η : ℝ := min ((1 + p.α * p.ξ - p.pestFreeDensity) / 4) (p.pestFreeDensity / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_D : p.pestFreeDensity + η < 1 + p.α * p.ξ := by
    linarith [min_le_left ((1 + p.α * p.ξ - p.pestFreeDensity) / 4) (p.pestFreeDensity / 2)]
  set m : ℝ := (1 - (p.pestFreeDensity + η) / (1 + p.α * p.ξ)) / 2
  have hm_pos : 0 < m := by
    have : (p.pestFreeDensity + η) / (1 + p.α * p.ξ) < 1 := (div_lt_one hD).mpr hη_D
    dsimp only [m]; linarith
  set δ : ℝ := p.γ * m
  have hδ_pos : 0 < δ := mul_pos p.γ_pos hm_pos
  have hx_growth : ∀ x y : ℝ, 0 ≤ x → x ≤ δ → y ≤ p.pestFreeDensity + η →
      m ≤ 1 - x / p.γ - y / (1 + p.α * p.ξ + x) := by
    intro x y hx0 hxδ hyη
    have h1 : x / p.γ ≤ m := by
      rw [div_le_iff₀ p.γ_pos]; dsimp only [δ] at hxδ; linarith
    have h2 : y / (1 + p.α * p.ξ + x) ≤ (p.pestFreeDensity + η) / (1 + p.α * p.ξ) := by
      have hDx : 0 < 1 + p.α * p.ξ + x := by linarith
      calc y / (1 + p.α * p.ξ + x) ≤ (p.pestFreeDensity + η) / (1 + p.α * p.ξ + x) :=
            div_le_div_of_nonneg_right hyη hDx.le
        _ ≤ (p.pestFreeDensity + η) / (1 + p.α * p.ξ) :=
            div_le_div_of_nonneg_left (by positivity) hD (by linarith)
    dsimp only [m] at h1 ⊢; linarith
  -- Eventual lower bound `y(t) ≥ y* - η / 2` for `t ≥ T₁`
  obtain ⟨T₁, hT₁_nonneg, hT₁⟩ :=
    eventually_snd_ge_sub p hα hβ hξ₁ hξ₂ hz h₀₁ h₀₂ (half_pos hη_pos)
  -- Step 1: Prove `(0, y* + η) ∈ omegaSet z`
  have htop_mem : (0, p.pestFreeDensity + η) ∈ omegaSet z := by
    rw [mem_omegaSet_iff]
    intro M ε hε
    set M₁ : ℝ := max M T₁
    have hM₁_nonneg : 0 ≤ M₁ := hT₁_nonneg.trans (le_max_right M T₁)
    have hxM₁_pos : 0 < (z M₁).1 := p.fst_pos hz h₀₁ hM₁_nonneg
    set ε₁ : ℝ := min (min ε δ) (η / 2)
    have hε₁_pos : 0 < ε₁ := lt_min (lt_min hε hδ_pos) (half_pos hη_pos)
    -- Pick `t₁ > M₁` so `z` cannot stay in `[0, δ] × [0, y* + η]` on `[M₁, t₁]`
    set L_wait : ℝ := max (Real.log (δ / (z M₁).1) / m + 1) 1
    have hL_pos : 0 < L_wait := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨t₁, ht₁_ge, ht₁_dist⟩ := mem_omegaSet_iff.mp hmem (M₁ + L_wait) ε₁ hε₁_pos
    have ht₁_gt_M₁ : M₁ < t₁ := by linarith
    have ht₁_x : (z t₁).1 < ε₁ := by
      have h1 : |(z t₁).1 - 0| < ε₁ := lt_of_le_of_lt (le_max_left _ _) (by
        simpa [Prod.dist_eq, Real.dist_eq] using ht₁_dist)
      have hx_pos := p.fst_pos hz h₀₁ (hM₁_nonneg.trans ht₁_gt_M₁.le)
      rwa [sub_zero, abs_of_pos hx_pos] at h1
    have ht₁_y : (z t₁).2 < p.pestFreeDensity + η / 2 := by
      have h1 : |(z t₁).2 - p.pestFreeDensity| < ε₁ := lt_of_le_of_lt (le_max_right _ _) (by
        simpa [Prod.dist_eq, Real.dist_eq] using ht₁_dist)
      linarith [(abs_lt.mp h1).2, min_le_right (min ε δ) (η / 2)]
    -- Exponential growth of `x` on any interval `[a, t₁]` inside `[0, δ] × (-∞, y* + η]`
    have hexp_growth : ∀ a ∈ Icc M₁ t₁,
        (∀ v ∈ Icc a t₁, (z v).1 ≤ δ ∧ (z v).2 ≤ p.pestFreeDensity + η) →
        (z a).1 * Real.exp (m * (t₁ - a)) ≤ (z t₁).1 := by
      intro a ha hstay
      have hmono : MonotoneOn (fun v => (z v).1 * Real.exp (-m * v)) (Icc a t₁) := by
        have hcont_x : ContinuousOn (fun v => (z v).1) (Icc a t₁) := fun v hv =>
          (p.hasDerivAt_fst hz (hM₁_nonneg.trans (ha.1.trans hv.1))).continuousAt.continuousWithinAt
        refine monotoneOn_of_deriv_nonneg (convex_Icc a t₁) ?_ ?_ ?_
        · exact hcont_x.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        · intro v hv
          rw [interior_Icc] at hv
          have hv0 : 0 ≤ v := hM₁_nonneg.trans (ha.1.trans hv.1.le)
          have he : HasDerivAt (fun u => Real.exp (-m * u)) (Real.exp (-m * v) * (-m)) v := by
            have h1 : HasDerivAt (fun u => -m * u) (-m) v := by
              simpa using (hasDerivAt_id v).const_mul (-m)
            simpa [Function.comp_def] using (Real.hasDerivAt_exp (-m * v)).comp v h1
          exact ((p.hasDerivAt_fst hz hv0).mul he).differentiableAt.differentiableWithinAt
        · intro v hv
          rw [interior_Icc] at hv
          have hv0 : 0 ≤ v := hM₁_nonneg.trans (ha.1.trans hv.1.le)
          have hfx := p.hasDerivAt_fst hz hv0
          have he : HasDerivAt (fun u => Real.exp (-m * u)) (Real.exp (-m * v) * (-m)) v := by
            have h1 : HasDerivAt (fun u => -m * u) (-m) v := by
              simpa using (hasDerivAt_id v).const_mul (-m)
            simpa [Function.comp_def] using (Real.hasDerivAt_exp (-m * v)).comp v h1
          have hmul : HasDerivAt (fun u => (z u).1 * Real.exp (-m * u)) _ v := hfx.mul he
          rw [hmul.deriv]
          have hxv : 0 < (z v).1 := p.fst_pos hz h₀₁ hv0
          have hst := hstay v ⟨hv.1.le, hv.2.le⟩
          have hg := hx_growth (z v).1 (z v).2 hxv.le hst.1 hst.2
          have hexp_pos : 0 < Real.exp (-m * v) := Real.exp_pos _
          have hfac : ((z v).1 * (1 - (z v).1 / p.γ) -
                (z v).1 * (z v).2 / (1 + p.α * p.ξ + (z v).1)) * Real.exp (-m * v) +
                (z v).1 * (Real.exp (-m * v) * -m) =
              (z v).1 * Real.exp (-m * v) *
                (1 - (z v).1 / p.γ - (z v).2 / (1 + p.α * p.ξ + (z v).1) - m) := by ring
          rw [hfac]
          exact mul_nonneg (mul_nonneg hxv.le hexp_pos.le) (by linarith)
      have hle := hmono ⟨le_rfl, ha.2⟩ ⟨ha.2, le_rfl⟩ ha.2
      have h1 : (z a).1 * Real.exp (-m * a) * Real.exp (m * t₁) ≤
          (z t₁).1 * Real.exp (-m * t₁) * Real.exp (m * t₁) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add,
        show -m * a + m * t₁ = m * (t₁ - a) by ring,
        show -m * t₁ + m * t₁ = 0 by ring, Real.exp_zero, mul_one] at h1
      exact h1
    -- Last entry time `s` into `{x ≤ δ ∧ y ≤ y* + η}` before `t₁`
    set S : Set ℝ :=
      {u ∈ Icc M₁ t₁ | ∀ v ∈ Icc u t₁, (z v).1 ≤ δ ∧ (z v).2 ≤ p.pestFreeDensity + η}
    have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₁_gt_M₁.le, le_rfl⟩, fun v hv => by
      have hvt : v = t₁ := le_antisymm hv.2 hv.1
      subst hvt
      exact ⟨ht₁_x.le.trans ((min_le_left _ _).trans (min_le_right _ _)), by linarith⟩⟩
    have hS_bdd : BddBelow S := ⟨M₁, fun _ hu => hu.1.1⟩
    set s : ℝ := sInf S
    have hs_ge : M₁ ≤ s := le_csInf hS_ne fun _ hu => hu.1.1
    have hs_le : s ≤ t₁ := csInf_le hS_bdd ⟨⟨ht₁_gt_M₁.le, le_rfl⟩, fun v hv => by
      have hvt : v = t₁ := le_antisymm hv.2 hv.1
      subst hvt
      exact ⟨ht₁_x.le.trans ((min_le_left _ _).trans (min_le_right _ _)), by linarith⟩⟩
    have hcont_z : ContinuousOn z (Icc M₁ t₁) := fun v hv =>
      (hz v (hM₁_nonneg.trans hv.1)).continuousAt.continuousWithinAt
    have hstay_s : ∀ v ∈ Icc s t₁, (z v).1 ≤ δ ∧ (z v).2 ≤ p.pestFreeDensity + η := by
      intro v hv
      rcases eq_or_lt_of_le hv.1 with rfl | hlt
      · -- By continuity from the right of `s`
        have hmem_cl : s ∈ closure S := csInf_mem_closure hS_ne hS_bdd
        have hcl : IsClosed {u ∈ Icc M₁ t₁ | (z u).1 ≤ δ ∧ (z u).2 ≤ p.pestFreeDensity + η} := by
          have h1 := ((continuous_fst.comp_continuousOn hcont_z).preimage_isClosed_of_isClosed
            isClosed_Icc (isClosed_Iic (a := δ))).inter
            ((continuous_snd.comp_continuousOn hcont_z).preimage_isClosed_of_isClosed
              isClosed_Icc (isClosed_Iic (a := p.pestFreeDensity + η)))
          convert h1 using 1
          ext u
          simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq]
          tauto
        have hsub : S ⊆ {u ∈ Icc M₁ t₁ | (z u).1 ≤ δ ∧ (z u).2 ≤ p.pestFreeDensity + η} :=
          fun u hu => ⟨hu.1, hu.2 u ⟨le_rfl, hu.1.2⟩⟩
        exact (hcl.closure_subset_iff.mpr hsub hmem_cl).2
      · obtain ⟨u, huS, hus⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
        exact huS.2 v ⟨hus.le, hv.2⟩
    -- `s > M₁`, because otherwise `x(t₁) ≥ x(M₁) * exp(m (t₁ - M₁)) > δ`
    have hs_gt : M₁ < s := by
      refine lt_of_le_of_ne hs_ge fun hEq => ?_
      have hgrow := hexp_growth M₁ ⟨le_rfl, ht₁_gt_M₁.le⟩ (hEq ▸ hstay_s)
      have hlog_lt : Real.log (δ / (z M₁).1) < m * (t₁ - M₁) := by
        have h1 : Real.log (δ / (z M₁).1) / m < L_wait := by
          linarith [le_max_left (Real.log (δ / (z M₁).1) / m + 1) 1]
        have h2 : Real.log (δ / (z M₁).1) / m < t₁ - M₁ := by linarith
        linarith [(div_lt_iff₀ hm_pos).mp h2]
      have hexp_gt : δ / (z M₁).1 < Real.exp (m * (t₁ - M₁)) := by
        rw [← Real.exp_log (div_pos hδ_pos hxM₁_pos)]
        exact Real.exp_lt_exp.mpr hlog_lt
      have hδ_lt : δ < (z t₁).1 := by
        have := mul_lt_mul_of_pos_left hexp_gt hxM₁_pos
        rw [mul_div_cancel₀ _ hxM₁_pos.ne'] at this
        linarith
      have : (z t₁).1 < δ := ht₁_x.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      linarith
    -- Since `x` grows on `[s, t₁]`, `(z s).1 ≤ (z t₁).1 < ε₁ ≤ min ε δ`
    have hxs_le : (z s).1 ≤ (z t₁).1 := by
      have h1 := hexp_growth s ⟨hs_ge, hs_le⟩ hstay_s
      have h2 : 1 ≤ Real.exp (m * (t₁ - s)) := Real.one_le_exp (mul_nonneg hm_pos.le (by linarith))
      have hxs_pos : 0 < (z s).1 := p.fst_pos hz h₀₁ (hM₁_nonneg.trans hs_ge)
      nlinarith
    have hxs_lt_δ : (z s).1 < δ :=
      hxs_le.trans_lt (ht₁_x.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    -- Therefore `(z s).2 = p.pestFreeDensity + η` (otherwise `s` could be decreased!)
    have hys_eq : (z s).2 = p.pestFreeDensity + η := by
      refine le_antisymm (hstay_s s ⟨le_rfl, hs_le⟩).2 ?_
      by_contra hlt
      push Not at hlt
      have hcont_s : ContinuousAt z s := (hz s (hM₁_nonneg.trans hs_ge)).continuousAt
      have hev : ∀ᶠ u in 𝓝 s, (z u).1 < δ ∧ (z u).2 < p.pestFreeDensity + η :=
        ((continuous_fst.continuousAt.comp hcont_s).eventually (gt_mem_nhds hxs_lt_δ)).and
          ((continuous_snd.continuousAt.comp hcont_s).eventually (gt_mem_nhds hlt))
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
      set s' : ℝ := max M₁ (s - r / 2)
      have hs'_lt : s' < s := max_lt hs_gt (by linarith)
      have hs'_mem : s' ∈ S := by
        refine ⟨⟨le_max_left _ _, hs'_lt.le.trans hs_le⟩, fun v hv => ?_⟩
        by_cases hvs : s ≤ v
        · exact hstay_s v ⟨hvs, hv.2⟩
        · push Not at hvs
          have hdist_vs : dist v s < r := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hvs)]
            linarith [hv.1, le_max_right M₁ (s - r / 2)]
          have h1 := hr hdist_vs
          exact ⟨h1.1.le, h1.2.le⟩
      exact hs'_lt.not_ge (csInf_le hS_bdd hs'_mem)
    refine ⟨s, (le_max_left M T₁).trans hs_ge, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, hys_eq, sub_self, abs_zero]
    have hxs_pos : 0 < (z s).1 := p.fst_pos hz h₀₁ (hM₁_nonneg.trans hs_ge)
    rw [abs_of_pos hxs_pos]
    exact max_lt (hxs_le.trans_lt (ht₁_x.trans_le ((min_le_left _ _).trans (min_le_left _ _)))) hε
  -- Step 2: Backward blow-up along `{x = 0}` from `(0, y* + η)` contradicts boundedness of `z`
  set R_z : ℝ := max (max (z 0).1 p.γ)
    (max (z 0).2 (max (p.β * p.ξ / (1 + p.α * p.ξ) - p.δ) (p.β - p.δ) / (p.c * p.ξ)))
  have hz_bound : ∀ t ≥ 0, ‖z t‖ ≤ R_z := fun t ht => by
    have hx1 : 0 < (z t).1 := p.fst_pos hz h₀₁ ht
    have hy1 : 0 < (z t).2 := p.snd_pos hz h₀₁ h₀₂ ht
    rw [Prod.norm_def, Real.norm_of_nonneg hx1.le, Real.norm_of_nonneg hy1.le]
    exact max_le ((p.fst_le_max hz h₀₁ h₀₂ ht).trans (le_max_left _ _))
      ((p.snd_le_max hξ hz h₀₁ h₀₂ ht).trans (le_max_right _ _))
  -- Exact backward logistic solution on `{x = 0}`: `u(t) = y* / (1 - q * exp(-a t))`
  set a : ℝ := p.c * p.ξ * p.pestFreeDensity
  have ha_pos : 0 < a := by have := p.c_pos; positivity
  set q : ℝ := η / (p.pestFreeDensity + η)
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  -- Pick `t_star > 0` so `1 - q * exp(a * t_star) = y* / (max R_z (y* + η) + 2)`
  set M_big : ℝ := max (max R_z (p.pestFreeDensity + η)) 1 + 2
  have hM_gt : p.pestFreeDensity + η < M_big := by
    dsimp only [M_big]; linarith [le_max_right R_z (p.pestFreeDensity + η),
      le_max_left (max R_z (p.pestFreeDensity + η)) 1]
  have hM_gt_R : R_z + 1 < M_big := by
    dsimp only [M_big]; linarith [le_max_left R_z (p.pestFreeDensity + η),
      le_max_left (max R_z (p.pestFreeDensity + η)) 1]
  have hM_pos : 0 < M_big := by linarith
  set r_target : ℝ := (1 - p.pestFreeDensity / M_big) / q
  have hr_gt1 : 1 < r_target := by
    rw [one_lt_div hq_pos]
    have h1 : 1 - q = p.pestFreeDensity / (p.pestFreeDensity + η) := by
      dsimp only [q]; field_simp [show p.pestFreeDensity + η ≠ 0 by positivity]; ring
    have h2 : p.pestFreeDensity / M_big < p.pestFreeDensity / (p.pestFreeDensity + η) :=
      div_lt_div_of_pos_left hy_pos (by positivity) hM_gt
    linarith
  set t_star : ℝ := Real.log r_target / a
  have ht_star_pos : 0 < t_star := div_pos (Real.log_pos hr_gt1) ha_pos
  -- Define `φ(s) = (0, y* / (1 - q * exp(a * (t_star - s))))` on `[0, t_star]`
  let φ : ℝ → ℝ × ℝ := fun s =>
    (0, p.pestFreeDensity / (1 - q * Real.exp (a * (t_star - s))))
  have hdenom_pos : ∀ s ∈ Icc 0 t_star, 0 < 1 - q * Real.exp (a * (t_star - s)) := by
    intro s hs
    have hle : a * (t_star - s) ≤ a * t_star :=
      mul_le_mul_of_nonneg_left (by linarith [hs.1]) ha_pos.le
    have hexp_le : Real.exp (a * (t_star - s)) ≤ r_target := by
      calc Real.exp (a * (t_star - s)) ≤ Real.exp (a * t_star) := Real.exp_le_exp.mpr hle
        _ = r_target := by
            dsimp only [t_star]; rw [mul_div_cancel₀ _ ha_pos.ne', Real.exp_log (by linarith)]
    have hq_le : q * Real.exp (a * (t_star - s)) ≤ 1 - p.pestFreeDensity / M_big := by
      calc q * Real.exp (a * (t_star - s)) ≤ q * r_target :=
            mul_le_mul_of_nonneg_left hexp_le hq_pos.le
        _ = 1 - p.pestFreeDensity / M_big := by
            dsimp only [r_target]; rw [mul_div_cancel₀ _ hq_pos.ne']
    have : 0 < p.pestFreeDensity / M_big := div_pos hy_pos hM_pos
    linarith
  have hφ_deriv : ∀ s ∈ Icc 0 t_star, HasDerivAt φ (extField p (φ s)) s := by
    intro s hs
    have hdn := (hdenom_pos s hs).ne'
    have h1 : HasDerivAt (fun u => a * (t_star - u)) (-a) s := by
      have := ((hasDerivAt_id s).const_sub t_star).const_mul a
      simpa using this
    have h2 : HasDerivAt (fun u => Real.exp (a * (t_star - u)))
        (Real.exp (a * (t_star - s)) * (-a)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (a * (t_star - s))).comp s h1
    have h3 : HasDerivAt (fun u => 1 - q * Real.exp (a * (t_star - u)))
        (-(q * (Real.exp (a * (t_star - s)) * (-a)))) s :=
      (h2.const_mul q).const_sub 1
    have h4 : HasDerivAt (fun u => p.pestFreeDensity / (1 - q * Real.exp (a * (t_star - u))))
        ((0 * (1 - q * Real.exp (a * (t_star - s))) -
          p.pestFreeDensity * -(q * (Real.exp (a * (t_star - s)) * -a))) /
          (1 - q * Real.exp (a * (t_star - s))) ^ 2) s :=
      (hasDerivAt_const s p.pestFreeDensity).div h3 hdn
    have hprod : HasDerivAt φ
        ((0 : ℝ), (0 * (1 - q * Real.exp (a * (t_star - s))) -
          p.pestFreeDensity * -(q * (Real.exp (a * (t_star - s)) * -a))) /
          (1 - q * Real.exp (a * (t_star - s))) ^ 2) s :=
      (hasDerivAt_const s (0 : ℝ)).prodMk h4
    refine hprod.congr_deriv ?_
    rw [extField_eq_field p le_rfl]
    ext
    · rw [p.field_fst]; simp [φ]
    · rw [p.field_snd]
      dsimp only [φ]
      have hrate0 : p.toParams.predatorRate 0 = a := predatorRate_zero_eq p hξ
      rw [hrate0]
      have ha_def : p.c * p.ξ * p.pestFreeDensity = a := rfl
      rw [show (p.pestFreeDensity / (1 - q * Real.exp (a * (t_star - s)))) *
          (a - p.c * p.ξ * (p.pestFreeDensity / (1 - q * Real.exp (a * (t_star - s))))) =
          p.pestFreeDensity * (a * (1 - q * Real.exp (a * (t_star - s))) -
            p.c * p.ξ * p.pestFreeDensity) /
            (1 - q * Real.exp (a * (t_star - s))) ^ 2 by field_simp [hdn]]
      rw [ha_def]
      field_simp [hdn]
      ring
  have hφ_end : φ t_star = (0, p.pestFreeDensity + η) := by
    simp only [φ, sub_self, mul_zero, Real.exp_zero, mul_one]
    ext
    · rfl
    · dsimp only [q]
      rw [one_sub_div (show p.pestFreeDensity + η ≠ 0 by positivity)]
      have hsub : p.pestFreeDensity + η - η = p.pestFreeDensity := by ring
      rw [hsub]
      field_simp [hy_pos.ne', show p.pestFreeDensity + η ≠ 0 by positivity]
  have hφ_start : (φ 0).2 = M_big := by
    simp only [φ, sub_zero]
    have hexp : Real.exp (a * t_star) = r_target := by
      dsimp only [t_star]; rw [mul_div_cancel₀ _ ha_pos.ne', Real.exp_log (by linarith)]
    rw [hexp]
    dsimp only [r_target]
    rw [mul_div_cancel₀ _ hq_pos.ne', sub_sub_cancel]
    field_simp [hy_pos.ne', hM_pos.ne']
  -- Gronwall bound on `[0, t_star]` in `closedBall 0 R_all`
  set R_all : ℝ := max R_z M_big
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_extField p R_all
  have hφ_ball : ∀ s ∈ Icc 0 t_star, φ s ∈ Metric.closedBall (0 : ℝ × ℝ) R_all := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hdn_ge : p.pestFreeDensity / M_big ≤ 1 - q * Real.exp (a * (t_star - s)) := by
      have hle : a * (t_star - s) ≤ a * t_star :=
        mul_le_mul_of_nonneg_left (by linarith [hs.1]) ha_pos.le
      have hexp_le : Real.exp (a * (t_star - s)) ≤ r_target := by
        calc Real.exp (a * (t_star - s)) ≤ Real.exp (a * t_star) := Real.exp_le_exp.mpr hle
          _ = r_target := by
              dsimp only [t_star]; rw [mul_div_cancel₀ _ ha_pos.ne', Real.exp_log (by linarith)]
      have hq_le : q * Real.exp (a * (t_star - s)) ≤ 1 - p.pestFreeDensity / M_big := by
        calc q * Real.exp (a * (t_star - s)) ≤ q * r_target :=
              mul_le_mul_of_nonneg_left hexp_le hq_pos.le
          _ = 1 - p.pestFreeDensity / M_big := by
              dsimp only [r_target]; rw [mul_div_cancel₀ _ hq_pos.ne']
      linarith
    have hφ2_pos : 0 < (φ s).2 := div_pos hy_pos (hdenom_pos s hs)
    have hφ2_le : (φ s).2 ≤ M_big := by
      dsimp only [φ]
      rw [div_le_iff₀ (hdenom_pos s hs)]
      have := mul_le_mul_of_nonneg_left hdn_ge hM_pos.le
      rw [mul_div_cancel₀ _ hM_pos.ne'] at this
      linarith
    simp only [φ, norm_zero, Real.norm_of_nonneg hφ2_pos.le]
    exact max_le (by linarith [le_max_right R_z M_big]) (hφ2_le.trans (le_max_right R_z M_big))
  -- Pick `s_k ≥ t_star` with `dist (z s_k) (0, y* + η) < exp(-K * t_star)`
  set ε_gron : ℝ := Real.exp (-((K : ℝ) * t_star))
  have hε_gron_pos : 0 < ε_gron := Real.exp_pos _
  obtain ⟨s_k, hs_k_ge, hs_k_dist⟩ := mem_omegaSet_iff.mp htop_mem t_star ε_gron hε_gron_pos
  -- Compare `w(s) := z (s_k - t_star + s)` with `φ(s)` backwards from `t_star` to `0`
  let w : ℝ → ℝ × ℝ := fun s => z (s_k - t_star + s)
  have hw_deriv : ∀ s ∈ Icc 0 t_star, HasDerivAt w (extField p (w s)) s := by
    intro s hs
    have ht0 : 0 ≤ s_k - t_star + s := by linarith [hs_k_ge, hs.1]
    have h1 : HasDerivAt z (extField p (z (s_k - t_star + s))) (s_k - t_star + s) := by
      rw [extField_eq_field p (p.fst_pos hz h₀₁ ht0).le]; exact hz _ ht0
    have h2 : HasDerivAt (fun u => s_k - t_star + u) 1 s :=
      (hasDerivAt_id s).const_add (s_k - t_star)
    simpa [w, Function.comp_def] using h1.scomp s h2
  have hw_ball : ∀ s ∈ Icc 0 t_star, w s ∈ Metric.closedBall (0 : ℝ × ℝ) R_all := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hz_bound _ (by linarith [hs_k_ge, hs.1])).trans (le_max_left R_z M_big)
  have hgron : dist (w 0) (φ 0) ≤ dist (w t_star) (φ t_star) * Real.exp ((K : ℝ) * t_star) := by
    -- Time-reverse on `[0, t_star]` to apply `dist_le_of_trajectories_ODE_of_mem` forward
    let wr : ℝ → ℝ × ℝ := fun s => w (t_star - s)
    let φr : ℝ → ℝ × ℝ := fun s => φ (t_star - s)
    have hK_neg : LipschitzOnWith K (fun x => -extField p x) (Metric.closedBall 0 R_all) := by
      intro x hx y hy
      simpa [edist_neg_neg] using hK hx hy
    have hwr_d : ∀ s ∈ Icc 0 t_star, HasDerivAt wr (-extField p (wr s)) s := by
      intro s hs
      have h1 := (hw_deriv (t_star - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).scomp s
        ((hasDerivAt_id s).const_sub t_star)
      simpa [wr, Function.comp_def] using h1
    have hφr_d : ∀ s ∈ Icc 0 t_star, HasDerivAt φr (-extField p (φr s)) s := by
      intro s hs
      have h1 := (hφ_deriv (t_star - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).scomp s
        ((hasDerivAt_id s).const_sub t_star)
      simpa [φr, Function.comp_def] using h1
    have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ x => -extField p x)
      (s := fun _ => Metric.closedBall 0 R_all) (K := K) (fun _ _ => hK_neg)
      (fun s hs => (hwr_d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hwr_d s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (fun s hs => hw_ball (t_star - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (fun s hs => (hφr_d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hφr_d s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (fun s hs => hφ_ball (t_star - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (δ := dist (w t_star) (φ t_star)) (by simp [wr, φr])
      t_star ⟨ht_star_pos.le, le_rfl⟩
    simpa [wr, φr, sub_zero, sub_self] using h
  have hw_end : w t_star = z s_k := by simp [w]
  rw [hw_end, hφ_end] at hgron
  have hdist0 : dist (w 0) (φ 0) < 1 := by
    have hmul := mul_lt_mul_of_pos_right hs_k_dist (Real.exp_pos ((K : ℝ) * t_star))
    have h1 : ε_gron * Real.exp ((K : ℝ) * t_star) = 1 := by
      dsimp only [ε_gron]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have hnorm_w0 : M_big - 1 < ‖w 0‖ := by
    have h1 : |(w 0).2 - (φ 0).2| < 1 := lt_of_le_of_lt (le_max_right _ _) (by
      simpa [Prod.dist_eq, Real.dist_eq] using hdist0)
    rw [hφ_start] at h1
    have h2 : M_big - 1 < (w 0).2 := by linarith [(abs_lt.mp h1).1]
    have h3 : (w 0).2 ≤ ‖w 0‖ := by
      rw [Prod.norm_def]
      exact (le_abs_self (w 0).2).trans (le_max_right _ _)
    linarith
  have hbound_w0 : ‖w 0‖ ≤ R_z := by
    dsimp only [w]; rw [add_zero]
    exact hz_bound (s_k - t_star) (by linarith)
  linarith

end GlobalDynamics

/-! ## Section 4: Local Liénard Lyapunov stability and `tendsto_interiorEquilibrium` -/

section InteriorEquilibrium

/-- **Global attraction of a unique interior equilibrium under strong competition.** Assume
`α < 1`, `β > δ α`, `δ / (β - δ α) < ξ < 1 / (1 - α)`,
`c > c₃* = ((β - δ α) ξ - δ) / (ξ (1 + α ξ)²)` and `c > 1 / (2 ξ (1 + α ξ))`. If `E` is the only
zero of the field in the open quadrant, every solution on `[0, ∞)` with `x(0) > 0` and
`y(0) > 0` tends to `E`.

The source's version: Theorem 5.6 states, for `c > 1 / (2 ξ (1 + α ξ))` alone, that there is
only one interior equilibrium and that it is globally attracting, for `α > 0`; its proof uses
that `(0, y*)` is a saddle, which needs `c > c₃*`, and does not show uniqueness.

Source: Parshad, Wickramasooriya, Antwi-Fordjour and Banerjee, Internat. J. Bifur. Chaos 33 (2023)
2350034, numbering of arXiv:2208.00153v1 (the version read): Section 5.1, Theorem 5.6. -/
public theorem tendsto_interiorEquilibrium (p : Params) (hα : p.α < 1)
    (hβ : p.δ * p.α < p.β) (hξ₁ : p.δ / (p.β - p.δ * p.α) < p.ξ) (hξ₂ : p.ξ < 1 / (1 - p.α))
    (hc₃ : p.c₃ < p.c) (hc : 1 / (2 * p.ξ * (1 + p.α * p.ξ)) < p.c) (E : ℝ × ℝ)
    (hE : ∀ w : ℝ × ℝ, 0 < w.1 ∧ 0 < w.2 ∧ p.field w = 0 ↔ w = E) (z : ℝ → ℝ × ℝ)
    (hz : IsForwardSolution p.field z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    Tendsto z atTop (𝓝 E) := by
  obtain ⟨hξ, hv, hξD, hβδ⟩ := p.standing_consequences hα hβ hξ₁ hξ₂
  have hD : 0 < 1 + p.α * p.ξ := one_add_mul_pos p
  have hy_star_pos : 0 < p.pestFreeDensity := p.pestFreeDensity_pos hξ hv
  -- Step 1: `E ∈ omegaSet z` by Poincaré–Bendixson + Dulac + boundary exclusion
  have hE_mem : E ∈ omegaSet z := by
    rcases poincare_bendixson_pos p hξ hz h₀₁ h₀₂ with
      ⟨w, hwω, hw1, hw2, hfw⟩ | ⟨T, hT, β, hβ, hper, hβ_pos, ⟨t₁, ht₁⟩, _⟩
    · have hw2_pos : 0 < w.2 := lt_of_lt_of_le hy_star_pos
        (pestFreeDensity_le_of_mem_omegaSet p hα hβ hξ₁ hξ₂ hz h₀₁ h₀₂ hwω)
      rcases eq_or_lt_of_le hw1 with hw1_eq | hw1_pos
      · -- `w.1 = 0` and `w.2 > 0` forces `w = (0, y*)`, impossible by `pestFree_not_mem_omegaSet`
        have h2 : (p.field w).2 = 0 := by rw [hfw]; rfl
        rw [p.field_snd, ← hw1_eq] at h2
        have hrate0 : p.toParams.predatorRate 0 = p.c * p.ξ * p.pestFreeDensity :=
          predatorRate_zero_eq p hξ
        rw [hrate0] at h2
        have hw2_eq : w.2 = p.pestFreeDensity := by
          have := (mul_eq_zero.mp h2).resolve_left hw2_pos.ne'
          have hcx : 0 < p.c * p.ξ := mul_pos p.c_pos hξ
          nlinarith
        have hw_eq : w = (0, p.pestFreeDensity) := Prod.ext hw1_eq.symm hw2_eq
        rw [hw_eq] at hwω
        exact absurd hwω (pestFree_not_mem_omegaSet p hα hβ hξ₁ hξ₂ hc₃ hz h₀₁ h₀₂)
      · have hwE : w = E := (hE w).mp ⟨hw1_pos, hw2_pos, hfw⟩
        rwa [← hwE]
    · exact absurd (eq_of_periodic p hξ hc β hβ hβ_pos hT hper t₁) ht₁
  -- Step 2: Properties of `E = (x_E, y_E)` and sign of `g(s) - f(s)` on `(0, γ)`
  have hE_prop := (hE E).mpr rfl
  have hxE_pos : 0 < E.1 := hE_prop.1
  have hyE_pos : 0 < E.2 := hE_prop.2.1
  have hE_eq := (p.field_eq_zero_iff hξ hxE_pos hyE_pos).mp hE_prop.2.2
  have hxE_lt_γ : E.1 < p.γ := hE_eq.1
  have hyE_eq : E.2 = p.pestNullcline E.1 := hE_eq.2.1
  have hPE_zero : p.cubic.eval E.1 = 0 := hE_eq.2.2
  -- `P(0) > 0`, `P(γ) < 0`, and `E.1` is the unique root of `P` in `(0, γ)`
  have hP0_pos : 0 < p.cubic.eval 0 := by
    rw [p.eval_cubic_zero hξ]
    have := p.γ_pos; positivity
  have hPγ_neg : p.cubic.eval p.γ < 0 := by
    rw [p.eval_cubic_γ]
    have h1 : 0 < p.β * (p.γ + p.ξ) - p.δ * (1 + p.α * p.ξ + p.γ) := by
      have : p.β * (p.γ + p.ξ) - p.δ * (1 + p.α * p.ξ + p.γ) =
          (p.β - p.δ) * p.γ + ((p.β - p.δ * p.α) * p.ξ - p.δ) := by ring
      rw [this]
      nlinarith [p.γ_pos]
    nlinarith [p.γ_pos]
  have hP_ne_zero : ∀ s ∈ Ioo 0 p.γ, s ≠ E.1 → p.cubic.eval s ≠ 0 := by
    intro s hs hne hzero
    have hf_pos : 0 < p.pestNullcline s := p.pestNullcline_pos hs.1 hs.2
    have hfield : p.field (s, p.pestNullcline s) = 0 :=
      (p.field_eq_zero_iff hξ hs.1 hf_pos).mpr ⟨hs.2, rfl, hzero⟩
    have heq := (hE (s, p.pestNullcline s)).mp ⟨hs.1, hf_pos, hfield⟩
    exact hne (congr_arg Prod.fst heq)
  have hcubic_cont : Continuous (fun x => p.cubic.eval x) := by
    simp_rw [p.eval_cubic]; fun_prop
  have hP_pos_left : ∀ s ∈ Ioo 0 E.1, 0 < p.cubic.eval s := by
    intro s hs
    by_contra hle; push Not at hle
    have hlt : p.cubic.eval s < 0 :=
      lt_of_le_of_ne hle (hP_ne_zero s ⟨hs.1, hs.2.trans hxE_lt_γ⟩ hs.2.ne)
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.1.le hcubic_cont.continuousOn
      ⟨hlt.le, hP0_pos.le⟩
    have hr_pos : 0 < r := lt_of_le_of_ne hr.1 fun h => by rw [← h] at hr0; linarith
    have hr_lt : r < E.1 := lt_of_le_of_lt hr.2 hs.2
    exact hP_ne_zero r ⟨hr_pos, hr_lt.trans hxE_lt_γ⟩ hr_lt.ne hr0
  have hP_neg_right : ∀ s ∈ Ioo E.1 p.γ, p.cubic.eval s < 0 := by
    intro s hs
    by_contra hge; push Not at hge
    have hgt : 0 < p.cubic.eval s :=
      lt_of_le_of_ne hge (Ne.symm (hP_ne_zero s ⟨hxE_pos.trans hs.1, hs.2⟩ hs.1.ne'))
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.2.le hcubic_cont.continuousOn
      ⟨hPγ_neg.le, hgt.le⟩
    have hr_lt : r < p.γ := lt_of_le_of_ne hr.2 fun h => by rw [h] at hr0; linarith
    have hr_gt : E.1 < r := lt_of_lt_of_le hs.1 hr.1
    exact hP_ne_zero r ⟨hxE_pos.trans hr_gt, hr_lt⟩ hr_gt.ne' hr0
  -- Step 3: Local Liénard Lyapunov function `W(x, y)` on `(0, γ) × ℝ`
  let g_null : ℝ → ℝ := fun s => p.toParams.predatorRate s / (p.c * p.ξ)
  let Φ_int : ℝ → ℝ := fun s =>
    p.c * p.ξ * p.pestNullcline s * (g_null s - p.pestNullcline s) * (1 + p.α * p.ξ + s) / s
  let W : ℝ × ℝ → ℝ := fun w =>
    (∫ s in E.1..w.1, Φ_int s) + (w.2 - p.pestNullcline w.1) ^ 2 / 2
  have hΦ_eq_cubic : ∀ s : ℝ, 0 < s →
      Φ_int s = -p.pestNullcline s * p.cubic.eval s / (p.γ * s) := by
    intro s hs
    set Ds : ℝ := 1 + p.α * p.ξ + s
    have hDs : 0 < Ds := by dsimp only [Ds]; linarith
    have hrate_s : p.toParams.predatorRate s = p.β * (s + p.ξ) / Ds - p.δ := rfl
    have hP_s : p.cubic.eval s = p.c * p.ξ * (p.γ - s) * Ds ^ 2 -
        p.γ * (p.β * (s + p.ξ) - p.δ * Ds) := p.eval_cubic s
    dsimp only [Φ_int, g_null]
    rw [hrate_s, hP_s]
    change p.c * p.ξ * ((1 - s / p.γ) * Ds) *
        ((p.β * (s + p.ξ) / Ds - p.δ) / (p.c * p.ξ) - (1 - s / p.γ) * Ds) * Ds / s =
      -((1 - s / p.γ) * Ds) *
        (p.c * p.ξ * (p.γ - s) * Ds ^ 2 - p.γ * (p.β * (s + p.ξ) - p.δ * Ds)) /
        (p.γ * s)
    field_simp [p.c_pos.ne', hξ.ne', p.γ_pos.ne', hs.ne', hDs.ne']
    ring
  have hΦ_cont : ContinuousOn Φ_int (Ioo 0 p.γ) := by
    have h1 : ContinuousOn (fun s =>
        -p.pestNullcline s * p.cubic.eval s / (p.γ * s)) (Ioo 0 p.γ) := by
      have hf : Continuous p.pestNullcline := by
        unfold Params.pestNullcline; fun_prop
      refine ((hf.neg.mul hcubic_cont).continuousOn).div
        (by fun_prop) fun s hs => mul_ne_zero p.γ_pos.ne' hs.1.ne'
    exact h1.congr fun s hs => hΦ_eq_cubic s hs.1
  have hΦ_neg_left : ∀ s ∈ Ioo 0 E.1, Φ_int s < 0 := by
    intro s hs
    rw [hΦ_eq_cubic s hs.1]
    have hf : 0 < p.pestNullcline s := p.pestNullcline_pos hs.1 (hs.2.trans hxE_lt_γ)
    have hP : 0 < p.cubic.eval s := hP_pos_left s hs
    exact div_neg_of_neg_of_pos (by nlinarith) (mul_pos p.γ_pos hs.1)
  have hΦ_pos_right : ∀ s ∈ Ioo E.1 p.γ, 0 < Φ_int s := by
    intro s hs
    rw [hΦ_eq_cubic s (hxE_pos.trans hs.1)]
    have hf : 0 < p.pestNullcline s := p.pestNullcline_pos (hxE_pos.trans hs.1) hs.2
    have hP : p.cubic.eval s < 0 := hP_neg_right s hs
    exact div_pos (by nlinarith) (mul_pos p.γ_pos (hxE_pos.trans hs.1))
  have hW_E : W E = 0 := by simp [W, hyE_eq]
  have hW_pos : ∀ w : ℝ × ℝ, w.1 ∈ Ioo 0 p.γ → w ≠ E → 0 < W w := by
    intro w hw hne
    have hint_nn : 0 ≤ ∫ s in E.1..w.1, Φ_int s := by
      rcases lt_trichotomy w.1 E.1 with hlt | heq | hgt
      · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_nonneg hlt.le fun s hs => ?_
        rcases eq_or_lt_of_le hs.2 with rfl | hslt
        · rw [hΦ_eq_cubic E.1 hxE_pos, hPE_zero]; simp
        · exact (neg_pos.mpr (hΦ_neg_left s ⟨lt_of_lt_of_le hw.1 hs.1, hslt⟩)).le
      · rw [heq, intervalIntegral.integral_same]
      · refine intervalIntegral.integral_nonneg hgt.le fun s hs => ?_
        rcases eq_or_lt_of_le hs.1 with rfl | hsgt
        · rw [hΦ_eq_cubic E.1 hxE_pos, hPE_zero]; simp
        · exact (hΦ_pos_right s ⟨hsgt, lt_of_le_of_lt hs.2 hw.2⟩).le
    rcases eq_or_ne w.1 E.1 with hwx | hwx
    · have hwy : w.2 ≠ p.pestNullcline w.1 := by
        rw [hwx, ← hyE_eq]
        intro h; exact hne (Prod.ext hwx h)
      have hsq : 0 < (w.2 - p.pestNullcline w.1) ^ 2 / 2 := by
        have : 0 < (w.2 - p.pestNullcline w.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hwy)
        linarith
      dsimp only [W]; linarith
    · have hint_pos : 0 < ∫ s in E.1..w.1, Φ_int s := by
        rcases lt_or_gt_of_ne hwx with hlt | hgt
        · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_pos hlt (hΦ_cont.neg.mono fun s hs =>
            ⟨lt_of_lt_of_le hw.1 hs.1, lt_of_le_of_lt hs.2 hxE_lt_γ⟩)
            (fun s hs => by
              rcases eq_or_lt_of_le hs.2 with rfl | hslt
              · rw [hΦ_eq_cubic E.1 hxE_pos, hPE_zero]; simp
              · exact (neg_pos.mpr (hΦ_neg_left s ⟨hw.1.trans hs.1, hslt⟩)).le)
            ⟨(w.1 + E.1) / 2, ⟨by linarith, by linarith⟩,
              neg_pos.mpr (hΦ_neg_left _ ⟨by linarith [hw.1], by linarith⟩)⟩
        · refine intervalIntegral.integral_pos hgt (hΦ_cont.mono fun s hs =>
            ⟨lt_of_lt_of_le hxE_pos hs.1, lt_of_le_of_lt hs.2 hw.2⟩)
            (fun s hs => (hΦ_pos_right s ⟨hs.1, lt_of_le_of_lt hs.2 hw.2⟩).le)
            ⟨(E.1 + w.1) / 2, ⟨by linarith, by linarith⟩,
              hΦ_pos_right _ ⟨by linarith, by linarith [hw.2]⟩⟩
      have hsq : 0 ≤ (w.2 - p.pestNullcline w.1) ^ 2 / 2 := by positivity
      dsimp only [W]; linarith
  -- Damping `damp (x, y) = c ξ y - f'(x) x / (D + x) + c ξ (f(x) - g(x))` is `> 0` at `E`
  let f' : ℝ → ℝ := fun x => 1 - (1 + p.α * p.ξ + 2 * x) / p.γ
  let damp : ℝ × ℝ → ℝ := fun w =>
    p.c * p.ξ * w.2 - f' w.1 * (w.1 / (1 + p.α * p.ξ + w.1)) +
      p.c * p.ξ * (p.pestNullcline w.1 - g_null w.1)
  have hdamp_E : 0 < damp E := by
    have hDE : 0 < 1 + p.α * p.ξ + E.1 := by linarith
    have hgE : g_null E.1 = p.pestNullcline E.1 := by
      dsimp only [g_null]
      have h2 : (p.field E).2 = 0 := by rw [hE_prop.2.2]; rfl
      rw [p.field_snd] at h2
      have hrate := (mul_eq_zero.mp h2).resolve_left hyE_pos.ne'
      rw [hyE_eq] at hrate
      rw [div_eq_iff (mul_ne_zero p.c_pos.ne' hξ.ne')]; linarith
    have hdiv_pos : 0 < p.c * p.ξ / E.1 - 1 / (1 + p.α * p.ξ + E.1) ^ 2 + 1 / (p.γ * E.2) := by
      have h1 : 1 / (1 + p.α * p.ξ + E.1) ^ 2 < 1 / (2 * (1 + p.α * p.ξ) * E.1) := by
        refine one_div_lt_one_div_of_lt (by positivity) ?_
        nlinarith [sq_nonneg (1 + p.α * p.ξ - E.1)]
      have h2 : 1 / (2 * (1 + p.α * p.ξ) * E.1) < p.c * p.ξ / E.1 := by
        have hc' : 1 / (2 * (1 + p.α * p.ξ)) < p.c * p.ξ := by
          have := (div_lt_iff₀ (by positivity : 0 < 2 * p.ξ * (1 + p.α * p.ξ))).mp hc
          rw [div_lt_iff₀ (by positivity : 0 < 2 * (1 + p.α * p.ξ))]; linarith
        have := div_lt_div_of_pos_right hc' hxE_pos
        rwa [div_div] at this
      have h3 : 0 < 1 / (p.γ * E.2) := by have := p.γ_pos; positivity
      linarith
    have hdamp_id : damp E =
        E.1 * E.2 * (p.c * p.ξ / E.1 - 1 / (1 + p.α * p.ξ + E.1) ^ 2 + 1 / (p.γ * E.2)) := by
      set DE : ℝ := 1 + p.α * p.ξ + E.1
      have hDE' : DE ≠ 0 := hDE.ne'
      have h1 : E.2 = (1 - E.1 / p.γ) * DE := hyE_eq
      have hfac_ne : (1 - E.1 / p.γ) * DE ≠ 0 := h1 ▸ hyE_pos.ne'
      have hf'_eq : f' E.1 = 1 - (DE + E.1) / p.γ := by dsimp only [f', DE]; ring
      change p.c * p.ξ * E.2 - f' E.1 * (E.1 / DE) +
          p.c * p.ξ * (p.pestNullcline E.1 - g_null E.1) =
        E.1 * E.2 * (p.c * p.ξ / E.1 - 1 / DE ^ 2 + 1 / (p.γ * E.2))
      rw [hgE, sub_self, mul_zero, add_zero, hf'_eq, h1]
      field_simp [hxE_pos.ne', p.γ_pos.ne', hDE', hfac_ne]
      ring
    rw [hdamp_id]
    exact mul_pos (mul_pos hxE_pos hyE_pos) hdiv_pos
  -- Choose `r₀ > 0` so `closedBall E r₀ ⊆ (0, γ) × (0, ∞)` and `0 ≤ damp w` on `closedBall E r₀`
  have hdamp_cont : ContinuousOn damp (Ioo 0 p.γ ×ˢ univ) := by
    have hf : Continuous p.pestNullcline := by unfold Params.pestNullcline; fun_prop
    have hf' : Continuous f' := by dsimp only [f']; fun_prop
    have hg : ContinuousOn g_null (Ioo 0 p.γ) := by
      dsimp only [g_null, Domains.Biology.Ecology.AdditionalFoodPredatorPest.Params.predatorRate]
      refine (((continuousOn_const.mul (continuousOn_id.add continuousOn_const)).div
        (continuousOn_const.add continuousOn_id)
        fun s hs => (by linarith [hs.1, hD] : 0 < 1 + p.α * p.ξ + s).ne').sub
          continuousOn_const).div_const _
    refine ((continuousOn_const.mul continuousOn_snd).sub
      ((hf'.comp_continuousOn continuousOn_fst).mul
        (continuousOn_fst.div (continuousOn_const.add continuousOn_fst)
          fun w hw => (by linarith [hw.1.1, hD] : 0 < 1 + p.α * p.ξ + w.1).ne'))).add
      (continuousOn_const.mul ((hf.comp_continuousOn continuousOn_fst).sub
        (hg.comp continuousOn_fst fun w hw => hw.1)))
  have hopen_box : IsOpen (Ioo 0 p.γ ×ˢ Ioi (0 : ℝ)) := isOpen_Ioo.prod isOpen_Ioi
  have hE_in_box : E ∈ Ioo 0 p.γ ×ˢ Ioi (0 : ℝ) := ⟨⟨hxE_pos, hxE_lt_γ⟩, hyE_pos⟩
  have hdamp_at : ContinuousAt damp E :=
    (hdamp_cont E ⟨⟨hxE_pos, hxE_lt_γ⟩, trivial⟩).continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hxE_pos, hxE_lt_γ⟩, trivial⟩)
  have hev_box : ∀ᶠ w in 𝓝 E, w ∈ Ioo 0 p.γ ×ˢ Ioi (0 : ℝ) ∧ 0 ≤ damp w :=
    Filter.Eventually.and (hopen_box.mem_nhds hE_in_box) (hdamp_at.eventually (le_mem_nhds hdamp_E))
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hev_box
  have hΦ_meas : Measurable Φ_int := by
    dsimp only [Φ_int, g_null, Params.pestNullcline,
      Domains.Biology.Ecology.AdditionalFoodPredatorPest.Params.predatorRate]
    fun_prop
  -- Derivative of `t ↦ W (z t)` is `-damp (z t) * (y - f(x))^2 ≤ 0` while `z t ∈ ball E r₀`
  have hW_deriv : ∀ t ≥ 0, dist (z t) E < r₀ →
      HasDerivAt (fun s => W (z s)) (-damp (z t) * ((z t).2 - p.pestNullcline (z t).1) ^ 2) t := by
    intro t ht hball
    have hbox := (hr₀ hball).1
    have hx_pos : 0 < (z t).1 := hbox.1.1
    have hx_lt : (z t).1 < p.γ := hbox.1.2
    have hDx : 0 < 1 + p.α * p.ξ + (z t).1 := by linarith
    have hfx := p.hasDerivAt_fst hz ht
    have hfy := p.hasDerivAt_snd hz ht
    have hint_d : HasDerivAt (fun x => ∫ s in E.1..x, Φ_int s) (Φ_int (z t).1) (z t).1 := by
      have hcont_at : ContinuousAt Φ_int (z t).1 :=
        (hΦ_cont (z t).1 hbox.1).continuousAt (isOpen_Ioo.mem_nhds hbox.1)
      have hint_int : IntervalIntegrable Φ_int volume E.1 (z t).1 :=
        (hΦ_cont.mono fun s hs => by
          rcases le_total E.1 (z t).1 with hle | hle
          · rw [uIcc_of_le hle] at hs
            exact ⟨lt_of_lt_of_le hxE_pos hs.1, lt_of_le_of_lt hs.2 hx_lt⟩
          · rw [uIcc_of_ge hle] at hs
            exact ⟨lt_of_lt_of_le hx_pos hs.1, lt_of_le_of_lt hs.2 hxE_lt_γ⟩).intervalIntegrable
      exact intervalIntegral.integral_hasDerivAt_right hint_int
        hΦ_meas.stronglyMeasurable.stronglyMeasurableAtFilter hcont_at
    have h1 : HasDerivAt (fun s => ∫ u in E.1..(z s).1, Φ_int u)
        (Φ_int (z t).1 * ((z t).1 * (1 - (z t).1 / p.γ) -
          (z t).1 * (z t).2 / (1 + p.α * p.ξ + (z t).1))) t := by
      simpa [Function.comp_def] using hint_d.comp t hfx
    have hf_d : HasDerivAt p.pestNullcline (f' (z t).1) (z t).1 := by
      unfold Params.pestNullcline
      have ha : HasDerivAt (fun x => 1 - x / p.γ) (-(1 / p.γ)) (z t).1 :=
        ((hasDerivAt_id (z t).1).div_const p.γ).const_sub 1
      have hb : HasDerivAt (fun x => 1 + p.α * p.ξ + x) 1 (z t).1 :=
        (hasDerivAt_id (z t).1).const_add (1 + p.α * p.ξ)
      refine (ha.mul hb).congr_deriv ?_
      dsimp only [f']; field_simp [p.γ_pos.ne']; ring
    have hu_d : HasDerivAt (fun s => (z s).2 - p.pestNullcline (z s).1)
        ((z t).2 * (p.toParams.predatorRate (z t).1 - p.c * p.ξ * (z t).2) -
          f' (z t).1 * ((z t).1 * (1 - (z t).1 / p.γ) -
            (z t).1 * (z t).2 / (1 + p.α * p.ξ + (z t).1))) t :=
      hfy.sub (by simpa [Function.comp_def] using hf_d.comp t hfx)
    have h2 : HasDerivAt (fun s => ((z s).2 - p.pestNullcline (z s).1) ^ 2 / 2)
        (((z t).2 - p.pestNullcline (z t).1) *
          ((z t).2 * (p.toParams.predatorRate (z t).1 - p.c * p.ξ * (z t).2) -
            f' (z t).1 * ((z t).1 * (1 - (z t).1 / p.γ) -
              (z t).1 * (z t).2 / (1 + p.α * p.ξ + (z t).1)))) t := by
      have hsq := (hu_d.pow 2).div_const 2
      refine hsq.congr_deriv ?_; ring
    refine (h1.add h2).congr_deriv ?_
    set x := (z t).1
    set y := (z t).2
    set Dx := 1 + p.α * p.ξ + x
    set fx := p.pestNullcline x
    set gx := g_null x
    set f'x := f' x
    have hDx' : Dx ≠ 0 := hDx.ne'
    have hfx_eq : fx = (1 - x / p.γ) * Dx := rfl
    have hrate_eq : p.toParams.predatorRate x = p.c * p.ξ * gx := by
      dsimp only [gx, g_null]
      rw [mul_div_cancel₀ _ (mul_ne_zero p.c_pos.ne' hξ.ne')]
    have hx_rhs : x * (1 - x / p.γ) - x * y / Dx = -(x / Dx) * (y - fx) := by
      rw [hfx_eq]; field_simp [hDx']; ring
    change p.c * p.ξ * fx * (gx - fx) * Dx / x * (x * (1 - x / p.γ) - x * y / Dx) +
        (y - fx) * (y * (p.toParams.predatorRate x - p.c * p.ξ * y) -
          f'x * (x * (1 - x / p.γ) - x * y / Dx)) =
      -(p.c * p.ξ * y - f'x * (x / Dx) + p.c * p.ξ * (fx - gx)) * (y - fx) ^ 2
    rw [hx_rhs, hrate_eq]
    field_simp [hx_pos.ne', hDx']
    ring
  -- Continuity of `W` on `ball E r₀`
  have hW_cont : ContinuousOn W (Metric.ball E r₀) := by
    have hint_c : ContinuousOn (fun x => ∫ s in E.1..x, Φ_int s) (Ioo 0 p.γ) := by
      intro x hx
      have hcont_at : ContinuousAt Φ_int x := (hΦ_cont x hx).continuousAt (isOpen_Ioo.mem_nhds hx)
      have hint_int : IntervalIntegrable Φ_int volume E.1 x :=
        (hΦ_cont.mono fun s hs => by
          rcases le_total E.1 x with hle | hle
          · rw [uIcc_of_le hle] at hs
            exact ⟨lt_of_lt_of_le hxE_pos hs.1, lt_of_le_of_lt hs.2 hx.2⟩
          · rw [uIcc_of_ge hle] at hs
            exact ⟨lt_of_lt_of_le hx.1 hs.1, lt_of_le_of_lt hs.2 hxE_lt_γ⟩).intervalIntegrable
      have hderiv := intervalIntegral.integral_hasDerivAt_right hint_int
        hΦ_meas.stronglyMeasurable.stronglyMeasurableAtFilter hcont_at
      exact hderiv.continuousAt.continuousWithinAt
    have hf : Continuous p.pestNullcline := by unfold Params.pestNullcline; fun_prop
    exact (hint_c.comp continuousOn_fst fun w hw => (hr₀ hw).1.1).add
      (((continuousOn_snd.sub (hf.comp_continuousOn continuousOn_fst)).pow 2).div_const 2)
  -- Step 4: Lyapunov stability + `E ∈ omegaSet z` ⇒ `Tendsto z atTop (𝓝 E)`
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε₁ : ℝ := min (ε / 2) (r₀ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) (half_pos hr₀_pos)
  have hε₁_lt_r₀ : ε₁ < r₀ := by linarith [min_le_right (ε / 2) (r₀ / 2)]
  have hε₁_lt_ε : ε₁ < ε := by linarith [min_le_left (ε / 2) (r₀ / 2)]
  -- Positive minimum `m_sph` of `W` on `Metric.sphere E ε₁`
  have hsph_sub : Metric.sphere E ε₁ ⊆ Metric.ball E r₀ := fun w hw => by
    rw [Metric.mem_sphere] at hw; rw [Metric.mem_ball]; linarith
  have hsph_ne : (Metric.sphere E ε₁).Nonempty :=
    ⟨(E.1 + ε₁, E.2), by
      rw [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        add_sub_cancel_left, abs_of_pos hε₁_pos, max_eq_left hε₁_pos.le]⟩
  obtain ⟨w_min, hw_min_sph, hw_min⟩ :=
    (isCompact_sphere E ε₁).exists_isMinOn hsph_ne (hW_cont.mono hsph_sub)
  have hw_min_ne : w_min ≠ E := by
    intro h; rw [Metric.mem_sphere, h, dist_self] at hw_min_sph; linarith
  have hm_sph_pos : 0 < W w_min := hW_pos w_min (hr₀ (hsph_sub hw_min_sph)).1.1 hw_min_ne
  -- Pick `δ₁ ∈ (0, ε₁)` so `dist w E < δ₁ → W w < W w_min`
  have hW_at_E : ContinuousAt W E :=
    (hW_cont E (Metric.mem_ball_self hr₀_pos)).continuousAt (Metric.ball_mem_nhds E hr₀_pos)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (hW_at_E.eventually (gt_mem_nhds (by rw [hW_E]; exact hm_sph_pos)))
  obtain ⟨t₀, ht₀_nonneg, ht₀_dist⟩ :=
    mem_omegaSet_iff.mp hE_mem 0 (min δ₁ ε₁) (lt_min hδ₁_pos hε₁_pos)
  refine ⟨t₀, fun t ht => ?_⟩
  -- Show `dist (z t) E < ε₁ < ε` for all `t ≥ t₀`
  suffices hstay : dist (z t) E < ε₁ from hstay.trans hε₁_lt_ε
  by_contra hge
  push Not at hge
  set S_exit : Set ℝ := {u ∈ Icc t₀ t | ε₁ ≤ dist (z u) E}
  have hSe_ne : S_exit.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hge⟩
  have hSe_bdd : BddBelow S_exit := ⟨t₀, fun _ hu => hu.1.1⟩
  set s : ℝ := sInf S_exit
  have hs_ge : t₀ ≤ s := le_csInf hSe_ne fun _ hu => hu.1.1
  have hs_le : s ≤ t := csInf_le hSe_bdd ⟨⟨ht, le_rfl⟩, hge⟩
  have hcont_d : ContinuousOn (fun u => dist (z u) E) (Icc t₀ t) :=
    continuous_id.dist continuous_const |>.comp_continuousOn fun u hu =>
      (hz u (ht₀_nonneg.trans hu.1)).continuousAt.continuousWithinAt
  have hds_ge : ε₁ ≤ dist (z s) E := by
    have hmem_cl : s ∈ closure S_exit := csInf_mem_closure hSe_ne hSe_bdd
    have hcl : IsClosed S_exit :=
      hcont_d.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    exact (hcl.closure_subset_iff.mpr subset_rfl hmem_cl).2
  have hs_gt : t₀ < s := lt_of_le_of_ne hs_ge fun hEq => by
    rw [← hEq] at hds_ge
    linarith [lt_of_lt_of_le ht₀_dist (min_le_right δ₁ ε₁)]
  have hlt_before : ∀ u ∈ Ico t₀ s, dist (z u) E < ε₁ := fun u hu => by
    by_contra h; push Not at h
    exact hu.2.not_ge (csInf_le hSe_bdd ⟨⟨hu.1, hu.2.le.trans hs_le⟩, h⟩)
  have hds_eq : dist (z s) E = ε₁ := by
    refine le_antisymm ?_ hds_ge
    have hlim : Tendsto (fun u => dist (z u) E) (𝓝[<] s) (𝓝 (dist (z s) E)) :=
      (hz s (ht₀_nonneg.trans hs_ge)).continuousAt.dist continuousAt_const |>.mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hs_gt] with u hu
    exact (hlt_before u ⟨hu.1.le, hu.2⟩).le
  have hball_on : ∀ u ∈ Icc t₀ s, dist (z u) E < r₀ := fun u hu => by
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · rw [hds_eq]; exact hε₁_lt_r₀
    · exact (hlt_before u ⟨hu.1, hlt⟩).trans hε₁_lt_r₀
  have hanti : AntitoneOn (fun u => W (z u)) (Icc t₀ s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ s) ?_ ?_ ?_
    · exact hW_cont.comp
        (fun u hu => (hz u (ht₀_nonneg.trans hu.1)).continuousAt.continuousWithinAt)
        fun u hu => hball_on u hu
    · intro u hu
      rw [interior_Icc] at hu
      exact (hW_deriv u (ht₀_nonneg.trans hu.1.le)
        (hball_on u ⟨hu.1.le, hu.2.le⟩)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hW_deriv u (ht₀_nonneg.trans hu.1.le) (hball_on u ⟨hu.1.le, hu.2.le⟩)).deriv]
      have hdamp_nn : 0 ≤ damp (z u) := (hr₀ (hball_on u ⟨hu.1.le, hu.2.le⟩)).2
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdamp_nn) (sq_nonneg _)
  have hWs_le : W (z s) ≤ W (z t₀) := hanti ⟨le_rfl, hs_gt.le⟩ ⟨hs_gt.le, le_rfl⟩ hs_gt.le
  have hWt₀_lt : W (z t₀) < W w_min := hδ₁ (lt_of_lt_of_le ht₀_dist (min_le_left δ₁ ε₁))
  have hWs_ge : W w_min ≤ W (z s) := hw_min hds_eq
  linarith

end InteriorEquilibrium

/-! ## Section 5: Second-derivative exclusion of periodic orbits and `tendsto_pestFree` -/

section PestFree

/-- If `p.cubic.eval x < 0` on `[0, γ]`, then `p.field` has no periodic orbit in `(0, ∞)²`: at a
global minimum of `x`, `x' = 0` gives `y = f(x) < g(x)`, hence `y' > 0` and `x'' < 0`. -/
private lemma no_periodic_of_eval_cubic_neg (p : Params)
    (hcubic : ∀ x ∈ Icc 0 p.γ, p.cubic.eval x < 0)
    {β : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T) (hβ : ∀ t, HasDerivAt β (p.field (β t)) t)
    (hper : ∀ t, β (t + T) = β t) (hpos : ∀ t, 0 < (β t).1 ∧ 0 < (β t).2) : False := by
  have hβ_cont : Continuous β := continuous_iff_continuousAt.mpr fun t => (hβ t).continuousAt
  obtain ⟨t₂, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le)
    (continuous_fst.comp hβ_cont).continuousOn
  have hglob : IsMinOn (fun u => (β u).1) univ t₂ := by
    intro u _
    set u' : ℝ := toIcoMod hT 0 u
    have hu' : u' ∈ Icc 0 T := by
      have h := toIcoMod_mem_Ico hT 0 u; exact ⟨h.1, by simpa using h.2.le⟩
    have hk := toIcoMod_sub_self hT 0 u
    simp only [zsmul_eq_mul, Int.cast_neg] at hk
    have hβ_eq : β u' = β u := by
      have : u' = u + ((-toIcoDiv hT 0 u : ℤ) : ℝ) * T := by
        dsimp only [u']; push_cast; linarith
      rw [this, Function.Periodic.int_mul hper (-toIcoDiv hT 0 u) u]
    simpa [Function.comp_def, hβ_eq] using hmin hu'
  have hfx : ∀ t, HasDerivAt (fun u => (β u).1)
      ((β t).1 * (1 - (β t).1 / p.γ) - (β t).1 * (β t).2 / (1 + p.α * p.ξ + (β t).1)) t :=
    fun t => ((hasFDerivAt_fst (𝕜 := ℝ) (p := β t)).comp_hasDerivAt t (hβ t)).congr_deriv
      (p.field_fst (β t))
  have hfy : ∀ t, HasDerivAt (fun u => (β u).2)
      ((β t).2 * (p.toParams.predatorRate (β t).1 - p.c * p.ξ * (β t).2)) t :=
    fun t => ((hasFDerivAt_snd (𝕜 := ℝ) (p := β t)).comp_hasDerivAt t (hβ t)).congr_deriv
      (p.field_snd (β t))
  set x₂ : ℝ := (β t₂).1
  set y₂ : ℝ := (β t₂).2
  have hx₂_pos : 0 < x₂ := (hpos t₂).1
  have hy₂_pos : 0 < y₂ := (hpos t₂).2
  have hDx₂ : 0 < 1 + p.α * p.ξ + x₂ := by linarith [one_add_mul_pos p]
  have hd1_zero : x₂ * (1 - x₂ / p.γ) - x₂ * y₂ / (1 + p.α * p.ξ + x₂) = 0 :=
    (hglob.isLocalMin univ_mem).hasDerivAt_eq_zero (hfx t₂)
  have hy₂_eq : y₂ = p.pestNullcline x₂ := by
    unfold Params.pestNullcline
    have h1 : x₂ * (1 - x₂ / p.γ) = x₂ * y₂ / (1 + p.α * p.ξ + x₂) := by linarith
    have h2 : x₂ * ((1 - x₂ / p.γ) * (1 + p.α * p.ξ + x₂) - y₂) = 0 := by
      have := congr_arg (· * (1 + p.α * p.ξ + x₂)) h1
      rw [div_mul_cancel₀ _ hDx₂.ne'] at this
      linarith
    linarith [(mul_eq_zero.mp h2).resolve_left hx₂_pos.ne']
  have hx₂_lt_γ : x₂ < p.γ := by
    by_contra hge; push Not at hge
    have h1 : 1 - x₂ / p.γ ≤ 0 := by
      have : 1 ≤ x₂ / p.γ := (one_le_div p.γ_pos).mpr hge
      linarith
    have h2 : p.pestNullcline x₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 hDx₂.le
    linarith [hy₂_eq]
  -- `cubic.eval x₂ < 0` gives `y'(t₂) > 0`
  have hy₂_deriv_pos : 0 < y₂ * (p.toParams.predatorRate x₂ - p.c * p.ξ * y₂) := by
    have hneg := hcubic x₂ ⟨hx₂_pos.le, hx₂_lt_γ.le⟩
    rw [p.eval_cubic] at hneg
    have hrate : p.toParams.predatorRate x₂ - p.c * p.ξ * y₂ =
        -p.cubic.eval x₂ / (p.γ * (1 + p.α * p.ξ + x₂)) := by
      set Dx₂ : ℝ := 1 + p.α * p.ξ + x₂
      have hDx₂' : Dx₂ ≠ 0 := hDx₂.ne'
      have hrate_x₂ : p.toParams.predatorRate x₂ = p.β * (x₂ + p.ξ) / Dx₂ - p.δ := rfl
      have hP_x₂ : p.cubic.eval x₂ = p.c * p.ξ * (p.γ - x₂) * Dx₂ ^ 2 -
          p.γ * (p.β * (x₂ + p.ξ) - p.δ * Dx₂) := p.eval_cubic x₂
      have hy₂' : y₂ = (1 - x₂ / p.γ) * Dx₂ := hy₂_eq
      change p.toParams.predatorRate x₂ - p.c * p.ξ * y₂ = -p.cubic.eval x₂ / (p.γ * Dx₂)
      rw [hrate_x₂, hP_x₂, hy₂']
      field_simp [p.γ_pos.ne', hDx₂']
      ring
    rw [hrate, p.eval_cubic]
    exact mul_pos hy₂_pos (div_pos (by linarith) (mul_pos p.γ_pos hDx₂))
  -- Differentiate `φ(t) = x'(t)` at `t₂`: `φ(t₂) = 0` and `φ'(t₂) = -(x₂ / (D + x₂)) * y'(t₂) < 0`
  let φ : ℝ → ℝ := fun t =>
    (β t).1 * (1 - (β t).1 / p.γ) - (β t).1 * (β t).2 / (1 + p.α * p.ξ + (β t).1)
  have hφ_deriv : HasDerivAt φ
      (-(x₂ / (1 + p.α * p.ξ + x₂)) * (y₂ * (p.toParams.predatorRate x₂ - p.c * p.ξ * y₂))) t₂ := by
    have hx0 : HasDerivAt (fun u => (β u).1) 0 t₂ := (hfx t₂).congr_deriv hd1_zero
    have h1 : HasDerivAt (fun u => (β u).1 * (1 - (β u).1 / p.γ)) 0 t₂ := by
      have ha : HasDerivAt (fun u => 1 - (β u).1 / p.γ) (-(0 / p.γ)) t₂ :=
        (hx0.div_const p.γ).const_sub 1
      exact (hx0.mul ha).congr_deriv (by ring)
    have hnum : HasDerivAt (fun u => (β u).1 * (β u).2)
        (x₂ * (y₂ * (p.toParams.predatorRate x₂ - p.c * p.ξ * y₂))) t₂ :=
      (hx0.mul (hfy t₂)).congr_deriv (by dsimp only [x₂, y₂]; ring)
    have hden : HasDerivAt (fun u => 1 + p.α * p.ξ + (β u).1) 0 t₂ := hx0.const_add _
    have h2 : HasDerivAt (fun u => (β u).1 * (β u).2 / (1 + p.α * p.ξ + (β u).1))
        ((x₂ / (1 + p.α * p.ξ + x₂)) *
          (y₂ * (p.toParams.predatorRate x₂ - p.c * p.ξ * y₂))) t₂ := by
      have hdiv := hnum.div hden hDx₂.ne'
      refine hdiv.congr_deriv ?_
      set Dx₂ : ℝ := 1 + p.α * p.ξ + x₂
      have hDx₂' : Dx₂ ≠ 0 := hDx₂.ne'
      change (x₂ * (y₂ * (p.toParams.predatorRate x₂ - p.c * p.ξ * y₂)) * Dx₂ -
          x₂ * y₂ * 0) / Dx₂ ^ 2 =
        x₂ / Dx₂ * (y₂ * (p.toParams.predatorRate x₂ - p.c * p.ξ * y₂))
      field_simp [hDx₂']
      ring
    exact (h1.sub h2).congr_deriv (by ring)
  have hφ_deriv_neg :
      -(x₂ / (1 + p.α * p.ξ + x₂)) * (y₂ * (p.toParams.predatorRate x₂ - p.c * p.ξ * y₂)) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hx₂_pos hDx₂)) hy₂_deriv_pos
  -- Thus `φ(t) < 0` on `(t₂, t₂ + δ)`, giving `(β (t₂ + δ)).1 < (β t₂).1`
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hφ_deriv
  have hev := (hslope.mono_left (nhdsGT_le_nhdsNE 0)).eventually (gt_mem_nhds hφ_deriv_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  have hφ_neg : ∀ u ∈ Ioo t₂ (t₂ + δ), φ u < 0 := by
    intro u hu
    have h1 := hδ (y := u - t₂) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2])
      (sub_pos.mpr hu.1)
    have hφ0 : φ t₂ = 0 := hd1_zero
    simp only [smul_eq_mul, add_sub_cancel, hφ0, sub_zero] at h1
    have hpos_inv : 0 < (u - t₂)⁻¹ := inv_pos.mpr (sub_pos.mpr hu.1)
    nlinarith
  have hanti : StrictAntiOn (fun u => (β u).1) (Icc t₂ (t₂ + δ / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t₂ (t₂ + δ / 2))
      (continuous_fst.comp hβ_cont).continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hfx u).deriv]
    exact hφ_neg u ⟨hu.1, by linarith [hu.2]⟩
  have hlt := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : t₂ < t₂ + δ / 2)
  have hmin_at : (β t₂).1 ≤ (β (t₂ + δ / 2)).1 := hglob (mem_univ (t₂ + δ / 2))
  linarith

/-- **Global attraction of the pest-free state under weak competition.** Assume `α < 1`,
`β > δ α`, `δ / (β - δ α) < ξ < 1 / (1 - α)`, `γ > 1 + α ξ` and `c < c₁*`, the minimum of
`4 γ (β - δ) / (ξ (1 + α ξ + γ)²)`, `((β - δ α) ξ - δ) / (ξ (1 + α ξ)²)` and
`(4 β / ξ) ((1 + α ξ - ξ) / (1 + α ξ + γ)²) (γ / (γ - (1 + α ξ)))`. Every solution on `[0, ∞)`
with `x(0) > 0` and `y(0) > 0` tends to the pest-free state `(0, y*)`,
`y* = ((β - δ α) ξ - δ) / (c ξ (1 + α ξ))`.

The source's version: Theorem 5.7 states that `(0, y*)` is globally stable with no interior
equilibrium when `c < c₁*`, with `1 + α ξ + γ` in place of `(1 + α ξ + γ)²` in the third bound,
for `α > 0`; its proof uses `γ > 1 + α ξ` and the squared bound. Under these hypotheses
`(0, y*)` is locally exponentially stable and there is no interior equilibrium (items 2 and 3 of
the competition thresholds); the statement here is the global attraction.

Source: Parshad, Wickramasooriya, Antwi-Fordjour and Banerjee, Internat. J. Bifur. Chaos 33 (2023)
2350034, numbering of arXiv:2208.00153v1 (the version read): Section 5.1, Theorem 5.7. -/
public theorem tendsto_pestFree (p : Params) (hα : p.α < 1) (hβ : p.δ * p.α < p.β)
    (hξ₁ : p.δ / (p.β - p.δ * p.α) < p.ξ) (hξ₂ : p.ξ < 1 / (1 - p.α))
    (hγ : 1 + p.α * p.ξ < p.γ) (hc : p.c < min (min p.c₂ p.c₃) p.slopeBound) (z : ℝ → ℝ × ℝ)
    (hz : IsForwardSolution p.field z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    Tendsto z atTop (𝓝 (0, p.pestFreeDensity)) := by
  have _ := hγ
  obtain ⟨hξ, hv, hξD, _⟩ := p.standing_consequences hα hβ hξ₁ hξ₂
  have hc₃ : p.c < p.c₃ := lt_of_lt_of_le hc ((min_le_left _ _).trans (min_le_right _ _))
  have hc_slope : p.c < p.slopeBound := lt_of_lt_of_le hc (min_le_right _ _)
  have hD : 0 < 1 + p.α * p.ξ := one_add_mul_pos p
  have hy_star_pos : 0 < p.pestFreeDensity := p.pestFreeDensity_pos hξ hv
  have hcubic_neg : ∀ x ∈ Icc 0 p.γ, p.cubic.eval x < 0 := fun x hx =>
    p.eval_cubic_neg hξ hξD hc₃ (Or.inr hc_slope) hx.1 hx.2
  have hno_int := p.interiorEquilibria_eq_empty hξ hξD hc₃ (Or.inr hc_slope)
  -- Step 1: `(0, p.pestFreeDensity) ∈ omegaSet z` by Poincaré–Bendixson
  have hpf_mem : (0, p.pestFreeDensity) ∈ omegaSet z := by
    rcases poincare_bendixson_pos p hξ hz h₀₁ h₀₂ with
      ⟨w, hwω, hw1, hw2, hfw⟩ | ⟨T, hT, β, hβ, hper, hβ_pos, _, _⟩
    · have hw2_pos : 0 < w.2 := lt_of_lt_of_le hy_star_pos
        (pestFreeDensity_le_of_mem_omegaSet p hα hβ hξ₁ hξ₂ hz h₀₁ h₀₂ hwω)
      rcases eq_or_lt_of_le hw1 with hw1_eq | hw1_pos
      · have h2 : (p.field w).2 = 0 := by rw [hfw]; rfl
        rw [p.field_snd, ← hw1_eq] at h2
        have hrate0 : p.toParams.predatorRate 0 = p.c * p.ξ * p.pestFreeDensity :=
          predatorRate_zero_eq p hξ
        rw [hrate0] at h2
        have hw2_eq : w.2 = p.pestFreeDensity := by
          have := (mul_eq_zero.mp h2).resolve_left hw2_pos.ne'
          have hcx : 0 < p.c * p.ξ := mul_pos p.c_pos hξ
          nlinarith
        have hw_eq : w = (0, p.pestFreeDensity) := Prod.ext hw1_eq.symm hw2_eq
        rwa [← hw_eq]
      · exfalso
        have hw_mem : w ∈ {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2 ∧ p.field u = 0} :=
          ⟨hw1_pos, hw2_pos, hfw⟩
        rw [hno_int] at hw_mem
        exact hw_mem
    · exact absurd (no_periodic_of_eval_cubic_neg p hcubic_neg hT hβ hper hβ_pos) id
  -- Step 2: Local exponential stability of `(0, y*)` + `(0, y*) ∈ omegaSet z` ⇒ `Tendsto z atTop`
  obtain ⟨δ, C, α_exp, hδ_pos, hC_pos, hα_exp, hstab⟩ :=
    p.isLocallyExponentiallyStable_pestFree hξ hv hc₃
  obtain ⟨t₀, ht₀_nonneg, ht₀_dist⟩ := mem_omegaSet_iff.mp hpf_mem 0 δ hδ_pos
  let z_shift : ℝ → ℝ × ℝ := fun s => z (s + t₀)
  have hz_shift : IsForwardSolution p.field z_shift := fun s hs => by
    simpa [z_shift] using (hz (s + t₀) (add_nonneg hs ht₀_nonneg)).comp_add_const s t₀
  have h0_shift : ‖z_shift 0 - (0, p.pestFreeDensity)‖ < δ := by
    simpa [z_shift, dist_eq_norm] using ht₀_dist
  have hdecay : ∀ s ≥ 0, dist (z_shift s) (0, p.pestFreeDensity) ≤
      C * Real.exp (-α_exp * s) * dist (z_shift 0) (0, p.pestFreeDensity) := fun s hs => by
    simpa [dist_eq_norm, neg_mul] using hstab z_shift hz_shift h0_shift s hs
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim_exp : Tendsto (fun s : ℝ =>
      C * Real.exp (-α_exp * s) * dist (z_shift 0) (0, p.pestFreeDensity)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-α_exp * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_exp))
    simpa using (h1.const_mul C).mul_const (dist (z_shift 0) (0, p.pestFreeDensity))
  obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp hlim_exp) ε hε
  refine ⟨t₀ + max S 0, fun t ht => ?_⟩
  set s : ℝ := t - t₀
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith [le_max_right S 0]
  have hsS : S ≤ s := by dsimp only [s]; linarith [le_max_left S 0]
  have h1 := hdecay s hs0
  have h2 := hS s hsS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  have hzs : z_shift s = z t := by simp [z_shift, s]
  rw [hzs] at h1
  exact lt_of_le_of_lt h1 h2

end PestFree

end WantedExt.Biology.Ecology.AdditionalFoodPredatorPestCompetitionWanted
