/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Asymptotics.Defs
public import Domains.Biology.Biophysics.FreelyJointedChainIntegralExpInner
public import Domains.Biology.Biophysics.FreelyJointedChainPartitionFunctionAndMeanExtension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Weak- and strong-force asymptotics of the freely jointed chain

This module proves `langevin_asymptotics`, establishing the weak-force and strong-force
asymptotic expansions of the Langevin function $L(\varphi) = \coth \varphi - 1/\varphi$ and the
freely jointed chain force–extension relation $\langle r \rangle(f) = n \ell L(f \ell / (k_B T))$
(Kuhn–Grün 1942; Tokmakoff, §9.3):

1. $L(\varphi) - \varphi / 3 = O(\varphi^3)$ as $\varphi \to 0$;
2. $\langle r \rangle(f) - \frac{n \ell^2 f}{3 k_B T} = O(f^3)$ as $f \to 0$;
3. for $n > 0$, the inverse spring law
   $f - \frac{3 k_B T}{n \ell^2} \langle r \rangle(f) = O(\langle r \rangle(f)^3)$ as $f \to 0$;
4. $L(\varphi) - (1 - 1/\varphi) = o(1/\varphi)$ as $\varphi \to +\infty$.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.FreelyJointedChainWanted

open MeasureTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace

/-! ### Elementary hyperbolic inequalities -/

private lemma sinh_ge_self {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  let f : ℝ → ℝ := fun t => Real.sinh t - t
  have hd : ∀ t : ℝ, HasDerivAt f (Real.cosh t - 1) t :=
    fun t => (Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id t)
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hd t).deriv]; linarith [Real.one_le_cosh t])
  have h := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simpa [f] using h

private lemma sinh_le_mul_cosh_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sinh x ≤ x * Real.cosh 1 := by
  let f : ℝ → ℝ := fun t => t * Real.cosh 1 - Real.sinh t
  have hd : ∀ t : ℝ, HasDerivAt f (Real.cosh 1 - Real.cosh t) t := by
    intro t
    have h1 : HasDerivAt (fun s => s * Real.cosh 1) (1 * Real.cosh 1) t :=
      (hasDerivAt_id t).mul_const (Real.cosh 1)
    simpa [f] using h1.fun_sub (Real.hasDerivAt_sinh t)
  have hcosh_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.cosh t ≤ Real.cosh 1 := by
    intro t ht
    rw [Real.cosh_le_cosh, abs_of_nonneg ht.1, abs_of_nonneg zero_le_one]
    exact ht.2
  have hm : MonotoneOn f (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd t).deriv]
        linarith [hcosh_le t (interior_subset ht)])
  have h := hm ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  simpa [f] using h

/-- Numerator of $L(\varphi) - \varphi / 3 = N(\varphi) / (3 \varphi \sinh \varphi)$. -/
private noncomputable def langevinNum (φ : ℝ) : ℝ :=
  3 * φ * Real.cosh φ - (3 + φ ^ 2) * Real.sinh φ

private lemma langevinNum_bound_nonneg {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) :
    -Real.cosh 1 * φ ^ 5 ≤ langevinNum φ ∧ langevinNum φ ≤ 0 := by
  let C : ℝ := Real.cosh 1
  have hC : 0 < C := Real.cosh_pos 1
  let g1 : ℝ → ℝ := fun t => t * Real.sinh t - t ^ 2 * Real.cosh t
  let g2 : ℝ → ℝ := fun t => (1 - t ^ 2) * Real.sinh t - t * Real.cosh t
  let g3 : ℝ → ℝ := fun t => -3 * t * Real.sinh t - t ^ 2 * Real.cosh t
  have hdN : ∀ t : ℝ, HasDerivAt langevinNum (g1 t) t := by
    intro t
    have h1' : HasDerivAt (fun s => 3 * s * Real.cosh s)
        ((3 * 1) * Real.cosh t + 3 * t * Real.sinh t) t :=
      ((hasDerivAt_id t).const_mul 3).fun_mul (Real.hasDerivAt_cosh t)
    have h2' : HasDerivAt (fun s => (3 + s ^ 2) * Real.sinh s)
        ((2 * t ^ 1 * 1) * Real.sinh t + (3 + t ^ 2) * Real.cosh t) t :=
      (((hasDerivAt_id t).pow 2).const_add 3).fun_mul (Real.hasDerivAt_sinh t)
    have hsub := h1'.fun_sub h2'
    have hder : (3 * 1 * Real.cosh t + 3 * t * Real.sinh t) -
        (2 * t ^ 1 * 1 * Real.sinh t + (3 + t ^ 2) * Real.cosh t) = g1 t := by
      dsimp only [g1]; ring
    rwa [hder] at hsub
  have hdg1 : ∀ t : ℝ, HasDerivAt g1 (g2 t) t := by
    intro t
    have h1' : HasDerivAt (fun s => s * Real.sinh s)
        (1 * Real.sinh t + t * Real.cosh t) t :=
      (hasDerivAt_id t).fun_mul (Real.hasDerivAt_sinh t)
    have h2' : HasDerivAt (fun s => s ^ 2 * Real.cosh s)
        ((2 * t ^ 1 * 1) * Real.cosh t + t ^ 2 * Real.sinh t) t :=
      ((hasDerivAt_id t).pow 2).fun_mul (Real.hasDerivAt_cosh t)
    convert h1'.fun_sub h2' using 1
    dsimp only [g2]
    ring
  have hdg2 : ∀ t : ℝ, HasDerivAt g2 (g3 t) t := by
    intro t
    have h1' : HasDerivAt (fun s => (1 - s ^ 2) * Real.sinh s)
        ((-(2 * t ^ 1 * 1)) * Real.sinh t + (1 - t ^ 2) * Real.cosh t) t :=
      (((hasDerivAt_id t).pow 2).const_sub 1).fun_mul (Real.hasDerivAt_sinh t)
    have h2'' : HasDerivAt (fun s => s * Real.cosh s)
        (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t)
    convert h1'.fun_sub h2'' using 1
    dsimp only [g3]
    ring
  have hg3_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, -4 * C * t ^ 2 ≤ g3 t ∧ g3 t ≤ 0 := by
    intro t ht
    have hsh0 : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht.1
    have hsh1 : Real.sinh t ≤ t * C := sinh_le_mul_cosh_one ht.1 ht.2
    have hch1 : Real.cosh t ≤ C := by
      rw [Real.cosh_le_cosh, abs_of_nonneg ht.1, abs_of_nonneg zero_le_one]
      exact ht.2
    have hch0 : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
    dsimp only [g3]
    have ht0 : 0 ≤ t := ht.1
    constructor <;> nlinarith [sq_nonneg t]
  have hg2_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, -(4 / 3) * C * t ^ 3 ≤ g2 t ∧ g2 t ≤ 0 := by
    have hup : AntitoneOn g2 (Set.Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t _ => (hdg2 t).continuousAt.continuousWithinAt)
        (fun t _ => (hdg2 t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hdg2 t).deriv]; exact (hg3_bound t (interior_subset ht)).2)
    let lo2 : ℝ → ℝ := fun t => g2 t + (4 / 3) * C * t ^ 3
    have hdlo2 : ∀ t : ℝ, HasDerivAt lo2 (g3 t + 4 * C * t ^ 2) t := by
      intro t
      have hp : HasDerivAt (fun s => (4 / 3) * C * s ^ 3) ((4 / 3) * C * (3 * t ^ 2 * 1)) t :=
        ((hasDerivAt_id t).pow 3).const_mul ((4 / 3) * C)
      convert (hdg2 t).fun_add hp using 1
      ring
    have hlo : MonotoneOn lo2 (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => (hdlo2 t).continuousAt.continuousWithinAt)
        (fun t _ => (hdlo2 t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hdlo2 t).deriv]
          linarith [(hg3_bound t (interior_subset ht)).1])
    intro t ht
    have h1' := hlo ⟨le_rfl, zero_le_one⟩ ht ht.1
    have h2' := hup ⟨le_rfl, zero_le_one⟩ ht ht.1
    have hlo0 : lo2 0 = 0 := by simp [lo2, g2]
    have hg20 : g2 0 = 0 := by simp [g2]
    rw [hlo0] at h1'
    rw [hg20] at h2'
    dsimp only [lo2] at h1'
    exact ⟨by linarith, h2'⟩
  have hg1_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, -(1 / 3) * C * t ^ 4 ≤ g1 t ∧ g1 t ≤ 0 := by
    have hup : AntitoneOn g1 (Set.Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t _ => (hdg1 t).continuousAt.continuousWithinAt)
        (fun t _ => (hdg1 t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hdg1 t).deriv]; exact (hg2_bound t (interior_subset ht)).2)
    let lo1 : ℝ → ℝ := fun t => g1 t + (1 / 3) * C * t ^ 4
    have hdlo1 : ∀ t : ℝ, HasDerivAt lo1 (g2 t + (4 / 3) * C * t ^ 3) t := by
      intro t
      have hp : HasDerivAt (fun s => (1 / 3) * C * s ^ 4) ((1 / 3) * C * (4 * t ^ 3 * 1)) t :=
        ((hasDerivAt_id t).pow 4).const_mul ((1 / 3) * C)
      convert (hdg1 t).fun_add hp using 1
      ring
    have hlo : MonotoneOn lo1 (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => (hdlo1 t).continuousAt.continuousWithinAt)
        (fun t _ => (hdlo1 t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hdlo1 t).deriv]
          linarith [(hg2_bound t (interior_subset ht)).1])
    intro t ht
    have h1' := hlo ⟨le_rfl, zero_le_one⟩ ht ht.1
    have h2' := hup ⟨le_rfl, zero_le_one⟩ ht ht.1
    have hlo0 : lo1 0 = 0 := by simp [lo1, g1]
    have hg10 : g1 0 = 0 := by simp [g1]
    rw [hlo0] at h1'
    rw [hg10] at h2'
    dsimp only [lo1] at h1'
    exact ⟨by linarith, h2'⟩
  have hup : AntitoneOn langevinNum (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hdN t).continuousAt.continuousWithinAt)
      (fun t _ => (hdN t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hdN t).deriv]; exact (hg1_bound t (interior_subset ht)).2)
  let lo0 : ℝ → ℝ := fun t => langevinNum t + (1 / 15) * C * t ^ 5
  have hdlo0 : ∀ t : ℝ, HasDerivAt lo0 (g1 t + (1 / 3) * C * t ^ 4) t := by
    intro t
    have hp : HasDerivAt (fun s => (1 / 15) * C * s ^ 5) ((1 / 15) * C * (5 * t ^ 4 * 1)) t :=
      ((hasDerivAt_id t).pow 5).const_mul ((1 / 15) * C)
    convert (hdN t).fun_add hp using 1
    ring
  have hlo : MonotoneOn lo0 (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hdlo0 t).continuousAt.continuousWithinAt)
      (fun t _ => (hdlo0 t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hdlo0 t).deriv]
        linarith [(hg1_bound t (interior_subset ht)).1])
  have hlo_φ := hlo ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  have hup_φ := hup ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  have hlo00 : lo0 0 = 0 := by simp [lo0, langevinNum]
  have hN0 : langevinNum 0 = 0 := by simp [langevinNum]
  rw [hlo00] at hlo_φ
  rw [hN0] at hup_φ
  dsimp only [lo0, C] at hlo_φ
  have hpow5 : 0 ≤ φ ^ 5 := pow_nonneg h0 5
  have hCpos : 0 < Real.cosh 1 := Real.cosh_pos 1
  exact ⟨by nlinarith, hup_φ⟩

private lemma langevin_weak_bound {φ : ℝ} (hφ : |φ| ≤ 1) :
    |langevin φ - φ / 3| ≤ Real.cosh 1 * |φ| ^ 3 := by
  by_cases hz : φ = 0
  · subst hz; simp [langevin]
  · have hpos_case : ∀ t : ℝ, 0 < t → t ≤ 1 → |langevin t - t / 3| ≤ Real.cosh 1 * t ^ 3 := by
      intro t ht0 ht1
      have hsh_ge : t ≤ Real.sinh t := sinh_ge_self ht0.le
      have hsh_pos : 0 < Real.sinh t := lt_of_lt_of_le ht0 hsh_ge
      have hrew : langevin t - t / 3 = langevinNum t / (3 * t * Real.sinh t) := by
        rw [langevin, ite_eq_right ht0.ne', langevinNum]
        field_simp [ht0.ne', hsh_pos.ne']
        ring
      rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 3 * t * Real.sinh t)]
      have ⟨hlo, hhi⟩ := langevinNum_bound_nonneg ht0.le ht1
      have habs : |langevinNum t| ≤ Real.cosh 1 * t ^ 5 :=
        abs_le.mpr ⟨by linarith,
          by linarith [mul_nonneg (Real.cosh_pos 1).le (pow_nonneg ht0.le 5)]⟩
      have hden : 3 * t ^ 2 ≤ 3 * t * Real.sinh t := by nlinarith
      have hnum_nn : 0 ≤ Real.cosh 1 * t ^ 5 :=
        mul_nonneg (Real.cosh_pos 1).le (pow_nonneg ht0.le 5)
      calc
        |langevinNum t| / (3 * t * Real.sinh t)
          ≤ (Real.cosh 1 * t ^ 5) / (3 * t * Real.sinh t) :=
            div_le_div_of_nonneg_right habs (by positivity)
        _ ≤ (Real.cosh 1 * t ^ 5) / (3 * t ^ 2) :=
            div_le_div_of_nonneg_left hnum_nn (by positivity) hden
        _ = (Real.cosh 1 / 3) * t ^ 3 := by field_simp [ht0.ne']
        _ ≤ Real.cosh 1 * t ^ 3 := by
            nlinarith [Real.cosh_pos 1, pow_nonneg ht0.le 3]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have ht0 : 0 < -φ := neg_pos.mpr hlt
      have ht1 : -φ ≤ 1 := by rwa [abs_of_neg hlt] at hφ
      have hodd : langevin (-φ) = -langevin φ := by
        simp only [langevin, neg_eq_zero, hz, ↓reduceIte, Real.cosh_neg, Real.sinh_neg]
        ring
      have heq : |langevin φ - φ / 3| = |langevin (-φ) - (-φ) / 3| := by
        rw [hodd, show -langevin φ - -φ / 3 = -(langevin φ - φ / 3) by ring, abs_neg]
      rw [heq, abs_of_neg hlt]
      exact hpos_case (-φ) ht0 ht1
    · rw [abs_of_pos hgt]
      exact hpos_case φ hgt (by rwa [abs_of_pos hgt] at hφ)

private lemma langevin_isBigO_zero :
    (fun φ => langevin φ - φ / 3) =O[𝓝 0] (fun φ => φ ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.cosh 1, ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨1, zero_lt_one, fun φ hφ => ?_⟩
  have h1 : |φ| ≤ 1 := by
    rw [Real.dist_eq, sub_zero] at hφ
    exact hφ.le
  simpa only [Real.norm_eq_abs, abs_pow] using langevin_weak_bound h1

private lemma langevin_strong_isLittleO :
    (fun φ => langevin φ - (1 - 1 / φ)) =o[atTop] (fun φ => 1 / φ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (2 / c), fun φ hφ => ?_⟩
  have hφ1 : 1 ≤ φ := le_trans (le_max_left _ _) hφ
  have hφ2c : 2 / c ≤ φ := le_trans (le_max_right _ _) hφ
  have hφ0 : 0 < φ := lt_of_lt_of_le zero_lt_one hφ1
  have he2 : (2 : ℝ) ≤ Real.exp (2 * φ) := by
    have h1 := Real.add_one_le_exp (2 * φ)
    linarith
  have he_quad : 2 * φ ^ 2 ≤ Real.exp (2 * φ) := by
    have h := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 2 * φ)
    nlinarith
  have hdiff : langevin φ - (1 - 1 / φ) = 2 / (Real.exp (2 * φ) - 1) := by
    rw [langevin, ite_eq_right hφ0.ne', Real.cosh_eq, Real.sinh_eq]
    have hsub_ne : Real.exp φ - Real.exp (-φ) ≠ 0 := by
      have : Real.exp (-φ) < Real.exp φ := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have he2_ne : Real.exp (2 * φ) - 1 ≠ 0 := by linarith
    have hexp_mul : Real.exp (2 * φ) = Real.exp φ ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    rw [Real.exp_neg] at hsub_ne ⊢
    rw [hexp_mul] at he2_ne ⊢
    field_simp [hφ0.ne', hsub_ne, he2_ne, (Real.exp_pos φ).ne']
    ring
  have hbound : 2 / (Real.exp (2 * φ) - 1) ≤ 2 / φ ^ 2 := by
    have hden_ge : φ ^ 2 ≤ Real.exp (2 * φ) - 1 := by
      have h1 : Real.exp (2 * φ) / 2 ≤ Real.exp (2 * φ) - 1 := by linarith
      linarith
    exact div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hφ0) hden_ge
  have hle_c : 2 / φ ^ 2 ≤ c * (1 / φ) := by
    have hmul : 2 ≤ c * φ := by linarith [(div_le_iff₀ hc).mp hφ2c]
    rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hφ0) hφ0]
    nlinarith
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos zero_lt_two (by linarith)),
    abs_of_pos (one_div_pos.mpr hφ0)]
  exact le_trans hbound hle_c

/-! ### Main theorem -/

/-- **Weak- and strong-force limits** (Tokmakoff, Section 9.3). As `φ → 0`,
`L(φ) - φ/3 = O(φ³)`, hence (for `k_B, T, ℓ > 0`, `n : ℕ` and a unit vector `e`)
`⟨r⟩(f) - n ℓ² f / (3 k_B T) = O(f³)` as `f → 0`, and if moreover `n > 0`, the inverse spring
law `f - 3 k_B T ⟨r⟩(f) / (n ℓ²) = O(⟨r⟩(f)³)` as `f → 0`. As `φ → ∞`,
`L(φ) - (1 - 1/φ) = o(1/φ)`.

Source: Kuhn and Grün (1942); Tokmakoff, Section 9.3. -/
theorem langevin_asymptotics (n : ℕ) (kB T ℓ : ℝ) (hkB : 0 < kB) (hT : 0 < T)
    (hℓ : 0 < ℓ) (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) :
    (fun φ => langevin φ - φ / 3) =O[𝓝 0] (fun φ => φ ^ 3) ∧
      (fun f => meanExtension n kB T ℓ e f - n * ℓ ^ 2 * f / (3 * kB * T)) =O[𝓝 0]
        (fun f => f ^ 3) ∧
      (0 < n → (fun f => f - 3 * kB * T * meanExtension n kB T ℓ e f / (n * ℓ ^ 2)) =O[𝓝 0]
        (fun f => meanExtension n kB T ℓ e f ^ 3)) ∧
      (fun φ => langevin φ - (1 - 1 / φ)) =o[atTop] (fun φ => 1 / φ) := by
  have hme : ∀ f : ℝ, meanExtension n kB T ℓ e f = n * ℓ * langevin (f * ℓ / (kB * T)) :=
    fun f => (partitionFunction_and_meanExtension n kB T ℓ hkB hT hℓ e he f).2.2
  have h2 : (fun f => meanExtension n kB T ℓ e f - n * ℓ ^ 2 * f / (3 * kB * T)) =O[𝓝 0]
      (fun f => f ^ 3) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(n : ℝ) * ℓ * Real.cosh 1 * (ℓ / (kB * T)) ^ 3, ?_⟩
    rw [Metric.eventually_nhds_iff]
    refine ⟨(kB * T) / ℓ, div_pos (mul_pos hkB hT) hℓ, fun f hf => ?_⟩
    have hf_abs : |f| < kB * T / ℓ := by simpa [Real.dist_eq] using hf
    have hφ_le : |f * ℓ / (kB * T)| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos hℓ, abs_of_pos (mul_pos hkB hT),
        div_le_one (mul_pos hkB hT)]
      have h1 := (lt_div_iff₀ hℓ).mp hf_abs
      linarith
    have heq : meanExtension n kB T ℓ e f - n * ℓ ^ 2 * f / (3 * kB * T) =
        (n : ℝ) * ℓ * (langevin (f * ℓ / (kB * T)) - (f * ℓ / (kB * T)) / 3) := by
      rw [hme f]
      field_simp [hkB.ne', hT.ne']
    rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
    have hbound := langevin_weak_bound hφ_le
    have hpow : |f * ℓ / (kB * T)| ^ 3 = (ℓ / (kB * T)) ^ 3 * |f| ^ 3 := by
      rw [abs_div, abs_mul, abs_of_pos hℓ, abs_of_pos (mul_pos hkB hT)]
      ring
    rw [hpow] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (n : ℝ) * ℓ)
    linarith
  refine ⟨langevin_isBigO_zero, h2, ?_, langevin_strong_isLittleO⟩
  intro hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set β : ℝ := (n : ℝ) * ℓ ^ 2 / (3 * kB * T)
  have hβ : 0 < β := div_pos (mul_pos hnR (sq_pos_of_pos hℓ)) (by positivity)
  obtain ⟨C₁, hC₁_ev⟩ := Asymptotics.isBigO_iff.mp h2
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hC₁_ev
  let C : ℝ := max C₁ 0
  have hC : 0 ≤ C := le_max_right _ _
  set δ : ℝ := min δ₁ (Real.sqrt (β / (2 * (C + 1))))
  have hδ : 0 < δ := lt_min hδ₁ (Real.sqrt_pos.mpr (by positivity))
  rw [Asymptotics.isBigO_iff]
  refine ⟨8 * C / β ^ 4, ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun f hf => ?_⟩
  have hf_lt1 : dist f 0 < δ₁ := lt_of_lt_of_le hf (min_le_left _ _)
  have hf_lt2 : |f| < Real.sqrt (β / (2 * (C + 1))) := by
    have h' := lt_of_lt_of_le hf (min_le_right _ _)
    simpa [Real.dist_eq] using h'
  have herr : |meanExtension n kB T ℓ e f - β * f| ≤ C * |f| ^ 3 := by
    have h1 := hball₁ hf_lt1
    have hrew : (n : ℝ) * ℓ ^ 2 * f / (3 * kB * T) = β * f := by
      dsimp only [β]; ring
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg f) 3))
  have hf_sq : |f| ^ 2 ≤ β / (2 * (C + 1)) := by
    have hsq := sq_le_sq' (by linarith [abs_nonneg f, Real.sqrt_nonneg (β / (2 * (C + 1)))])
      hf_lt2.le
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hCf2 : C * |f| ^ 2 ≤ β / 2 := by
    have h1 : C * |f| ^ 2 ≤ (C + 1) * |f| ^ 2 := by nlinarith [sq_nonneg |f|]
    have h2' : (C + 1) * |f| ^ 2 ≤ (C + 1) * (β / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hf_sq (by linarith)
    have hC1_ne : C + 1 ≠ 0 := by linarith
    have h3 : (C + 1) * (β / (2 * (C + 1))) = β / 2 := by field_simp [hC1_ne]
    linarith
  have hme_lb : (β / 2) * |f| ≤ |meanExtension n kB T ℓ e f| := by
    have htri : |β * f| - |meanExtension n kB T ℓ e f - β * f| ≤
        |meanExtension n kB T ℓ e f| := by
      have h := abs_sub_abs_le_abs_sub (β * f) (meanExtension n kB T ℓ e f)
      rw [abs_sub_comm] at h
      linarith
    rw [abs_mul, abs_of_pos hβ] at htri
    have h3 : C * |f| ^ 3 ≤ (β / 2) * |f| := by
      have : C * |f| ^ 3 = (C * |f| ^ 2) * |f| := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hCf2 (abs_nonneg f)
    linarith
  have hf_le_me : |f| ≤ (2 / β) * |meanExtension n kB T ℓ e f| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
    linarith
  have hf3_le : |f| ^ 3 ≤ (8 / β ^ 3) * |meanExtension n kB T ℓ e f| ^ 3 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg f) hf_le_me 3
    have hr : ((2 / β) * |meanExtension n kB T ℓ e f|) ^ 3 =
        (8 / β ^ 3) * |meanExtension n kB T ℓ e f| ^ 3 := by ring
    rwa [hr] at hpow
  have hinv_eq : f - 3 * kB * T * meanExtension n kB T ℓ e f / (n * ℓ ^ 2) =
      -(meanExtension n kB T ℓ e f - β * f) / β := by
    dsimp only [β]
    field_simp [hnR.ne', hℓ.ne', hkB.ne', hT.ne']
    ring
  rw [hinv_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hβ, abs_pow]
  calc
    |meanExtension n kB T ℓ e f - β * f| / β
      ≤ (C * |f| ^ 3) / β := div_le_div_of_nonneg_right herr hβ.le
    _ ≤ (C * ((8 / β ^ 3) * |meanExtension n kB T ℓ e f| ^ 3)) / β :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf3_le hC) hβ.le
    _ = (8 * C / β ^ 4) * |meanExtension n kB T ℓ e f| ^ 3 := by
        field_simp [hβ.ne']

end WantedExt.Biology.Biophysics.FreelyJointedChainWanted
