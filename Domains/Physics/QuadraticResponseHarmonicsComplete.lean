/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace WantedExt.Physics

open scoped BigOperators
open Filter Topology

/-- For real $a,b,A_1,A_2,\omega_1,\omega_2$, the ordered list of (frequency, signed coefficient)
pairs is $(0,b(A_1^2+A_2^2)/2)$, $(\omega_1,aA_1)$, $(\omega_2,aA_2)$, $(2\omega_1,bA_1^2/2)$,
$(2\omega_2,bA_2^2/2)$, $(\omega_1+\omega_2,bA_1A_2)$, $(|\omega_1-\omega_2|,bA_1A_2)$. Zero
coefficients and repeated frequencies are retained. -/
public noncomputable def quadraticResponseLines (a b A₁ A₂ ω₁ ω₂ : ℝ) : List (ℝ × ℝ) :=
  [(0, b * (A₁ ^ 2 + A₂ ^ 2) / 2), (ω₁, a * A₁), (ω₂, a * A₂),
    (2 * ω₁, b * A₁ ^ 2 / 2), (2 * ω₂, b * A₂ ^ 2 / 2),
    (ω₁ + ω₂, b * A₁ * A₂), (|ω₁ - ω₂|, b * A₁ * A₂)]

/-- The listed spectral lines after zero signed coefficients are removed. -/
public noncomputable def quadraticResponseSpectrum (a b A₁ A₂ ω₁ ω₂ : ℝ) :
    Finset (ℝ × ℝ) := by
  classical
  exact (quadraticResponseLines a b A₁ A₂ ω₁ ω₂).toFinset.filter (fun p => p.2 ≠ 0)

section Helpers

private lemma timeAvg_cos_tendsto_zero {γ : ℝ} (hγ : γ ≠ 0) :
    Tendsto (fun L : ℝ => L⁻¹ * ∫ t in (0 : ℝ)..L, Real.cos (γ * t)) atTop (𝓝 0) := by
  have hint : ∀ L : ℝ, ∫ t in (0 : ℝ)..L, Real.cos (γ * t) = Real.sin (γ * L) / γ := by
    intro L
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun x => Real.sin (γ * x) / γ) (Real.cos (γ * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x => γ * x) γ t := by
        simpa using (hasDerivAt_id t).const_mul γ
      have h2 := ((Real.hasDerivAt_sin (γ * t)).comp t h1).div_const γ
      convert h2 using 1
      · rfl
      · field_simp [hγ]
    have hcont : IntervalIntegrable (fun t => Real.cos (γ * t)) MeasureTheory.volume 0 L :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    simp
  have hbound : ∀ᶠ L : ℝ in atTop,
      ‖L⁻¹ * ∫ t in (0 : ℝ)..L, Real.cos (γ * t)‖ ≤ |γ|⁻¹ * L⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [hint L, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hL, abs_div]
    have hsin : |Real.sin (γ * L)| ≤ 1 := Real.abs_sin_le_one _
    calc L⁻¹ * (|Real.sin (γ * L)| / |γ|)
        ≤ L⁻¹ * (1 / |γ|) := by gcongr
      _ = |γ|⁻¹ * L⁻¹ := by ring
  have htend_rhs : Tendsto (fun L : ℝ => |γ|⁻¹ * L⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul |γ|⁻¹
  exact squeeze_zero_norm' hbound htend_rhs

private lemma timeAvg_cos_mul_cos {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Tendsto (fun L : ℝ => L⁻¹ * ∫ t in (0 : ℝ)..L, Real.cos (α * t) * Real.cos (β * t))
      atTop (𝓝 (if α = β then (if α = 0 then (1 : ℝ) else 1 / 2) else 0)) := by
  have hprod : ∀ t : ℝ,
      Real.cos (α * t) * Real.cos (β * t) =
        (Real.cos ((α + β) * t) + Real.cos ((α - β) * t)) / 2 := by
    intro t
    have h1 : Real.cos ((α + β) * t) = Real.cos (α * t + β * t) := by ring_nf
    have h2 : Real.cos ((α - β) * t) = Real.cos (α * t - β * t) := by ring_nf
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  have hsplit : ∀ L : ℝ,
      L⁻¹ * ∫ t in (0 : ℝ)..L, Real.cos (α * t) * Real.cos (β * t) =
        (L⁻¹ * ∫ t in (0 : ℝ)..L, Real.cos ((α + β) * t)) / 2 +
        (L⁻¹ * ∫ t in (0 : ℝ)..L, Real.cos ((α - β) * t)) / 2 := by
    intro L
    simp_rw [hprod]
    have hi1 : IntervalIntegrable (fun t => Real.cos ((α + β) * t)) MeasureTheory.volume 0 L :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L
    have hi2 : IntervalIntegrable (fun t => Real.cos ((α - β) * t)) MeasureTheory.volume 0 L :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2]
    ring
  simp_rw [hsplit]
  by_cases hab : α = β
  · subst hab
    simp only [↓reduceIte, sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
    have hconst : Tendsto (fun L : ℝ => L⁻¹ * L) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      exact (inv_mul_cancel₀ hL.ne').symm
    by_cases h0 : α = 0
    · subst h0
      simp only [↓reduceIte, add_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_one]
      have hsum := (hconst.div_const 2).add (hconst.div_const 2)
      convert hsum using 1
      norm_num
    · simp only [h0, ↓reduceIte]
      have h2α : α + α ≠ 0 := fun h => h0 (by linarith)
      have hsum := ((timeAvg_cos_tendsto_zero h2α).div_const 2).add (hconst.div_const 2)
      convert hsum using 1
      norm_num
  · simp only [hab, ↓reduceIte]
    have hsub : α - β ≠ 0 := sub_ne_zero.mpr hab
    have hadd : α + β ≠ 0 := by
      intro h
      have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      exact hab (hα0.trans hβ0.symm)
    have hsum := ((timeAvg_cos_tendsto_zero hadd).div_const 2).add
      ((timeAvg_cos_tendsto_zero hsub).div_const 2)
    convert hsum using 1
    norm_num

private lemma timeAvg_finset_cos (s : Finset (ℝ × ℝ))
    (hs_nonneg : ∀ p ∈ s, 0 ≤ p.1) (hs_inj : Set.InjOn Prod.fst (s : Set (ℝ × ℝ)))
    {ω : ℝ} (hω : 0 ≤ ω) :
    Tendsto (fun L : ℝ => L⁻¹ * ∫ t in (0 : ℝ)..L,
        (∑ p ∈ s, p.2 * Real.cos (p.1 * t)) * Real.cos (ω * t)) atTop
      (𝓝 (∑ p ∈ s, p.2 * (if p.1 = ω then (if p.1 = 0 then (1 : ℝ) else 1 / 2) else 0))) := by
  let _ := hs_inj
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert q s hq ih =>
    have hs_sub : ∀ p ∈ s, 0 ≤ p.1 := fun p hp => hs_nonneg p (Finset.mem_insert_of_mem hp)
    have hs_inj' : Set.InjOn Prod.fst (s : Set (ℝ × ℝ)) :=
      hs_inj.mono (Finset.coe_subset.mpr (Finset.subset_insert q s))
    have hq_nonneg : 0 ≤ q.1 := hs_nonneg q (Finset.mem_insert_self q s)
    have h1 := (timeAvg_cos_mul_cos hq_nonneg hω).const_mul q.2
    have h2 := ih hs_sub hs_inj'
    have hadd := h1.add h2
    rw [Finset.sum_insert hq]
    refine hadd.congr fun L => ?_
    have hiq : IntervalIntegrable (fun t => q.2 * Real.cos (q.1 * t) * Real.cos (ω * t))
        MeasureTheory.volume 0 L :=
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 L
    have his : IntervalIntegrable
        (fun t => (∑ p ∈ s, p.2 * Real.cos (p.1 * t)) * Real.cos (ω * t))
        MeasureTheory.volume 0 L := by
      have hcont : Continuous
          (fun t => (∑ p ∈ s, p.2 * Real.cos (p.1 * t)) * Real.cos (ω * t)) := by
        fun_prop
      exact hcont.intervalIntegrable 0 L
    have hfun : (fun t => (∑ p ∈ insert q s, p.2 * Real.cos (p.1 * t)) * Real.cos (ω * t)) =
        fun t => q.2 * Real.cos (q.1 * t) * Real.cos (ω * t) +
          (∑ p ∈ s, p.2 * Real.cos (p.1 * t)) * Real.cos (ω * t) := by
      ext t; rw [Finset.sum_insert hq, add_mul]
    rw [hfun, intervalIntegral.integral_add hiq his]
    have hq_mul : ∫ t in (0 : ℝ)..L, q.2 * Real.cos (q.1 * t) * Real.cos (ω * t) =
        q.2 * ∫ t in (0 : ℝ)..L, Real.cos (q.1 * t) * Real.cos (ω * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hq_mul]
    ring

private lemma finset_cos_unique (s₁ s₂ : Finset (ℝ × ℝ))
    (hs₁ : ∀ p ∈ s₁, 0 ≤ p.1 ∧ p.2 ≠ 0) (hs₁_inj : Set.InjOn Prod.fst (s₁ : Set (ℝ × ℝ)))
    (hs₂ : ∀ p ∈ s₂, 0 ≤ p.1 ∧ p.2 ≠ 0) (hs₂_inj : Set.InjOn Prod.fst (s₂ : Set (ℝ × ℝ)))
    (heq : ∀ t : ℝ, ∑ p ∈ s₁, p.2 * Real.cos (p.1 * t) = ∑ p ∈ s₂, p.2 * Real.cos (p.1 * t)) :
    s₁ = s₂ := by
  have hcoeff : ∀ ω : ℝ, 0 ≤ ω →
      (∑ p ∈ s₁, p.2 * (if p.1 = ω then (if p.1 = 0 then (1 : ℝ) else 1 / 2) else 0)) =
      (∑ p ∈ s₂, p.2 * (if p.1 = ω then (if p.1 = 0 then (1 : ℝ) else 1 / 2) else 0)) := by
    intro ω hω
    have h1 := timeAvg_finset_cos s₁ (fun p hp => (hs₁ p hp).1) hs₁_inj hω
    have h2 := timeAvg_finset_cos s₂ (fun p hp => (hs₂ p hp).1) hs₂_inj hω
    have hfun : (fun L : ℝ => L⁻¹ * ∫ t in (0 : ℝ)..L,
        (∑ p ∈ s₁, p.2 * Real.cos (p.1 * t)) * Real.cos (ω * t)) =
      fun L : ℝ => L⁻¹ * ∫ t in (0 : ℝ)..L,
        (∑ p ∈ s₂, p.2 * Real.cos (p.1 * t)) * Real.cos (ω * t) := by
      ext L
      simp_rw [heq]
    rw [hfun] at h1
    exact tendsto_nhds_unique h1 h2
  have hsub : ∀ (a b : Finset (ℝ × ℝ)),
      (∀ p ∈ a, 0 ≤ p.1 ∧ p.2 ≠ 0) → Set.InjOn Prod.fst (a : Set (ℝ × ℝ)) →
      (∀ p ∈ b, 0 ≤ p.1 ∧ p.2 ≠ 0) → Set.InjOn Prod.fst (b : Set (ℝ × ℝ)) →
      (∀ ω : ℝ, 0 ≤ ω →
        (∑ p ∈ a, p.2 * (if p.1 = ω then (if p.1 = 0 then (1 : ℝ) else 1 / 2) else 0)) =
        (∑ p ∈ b, p.2 * (if p.1 = ω then (if p.1 = 0 then (1 : ℝ) else 1 / 2) else 0))) →
      a ⊆ b := by
    intro a b ha ha_inj hb hb_inj hc p hp
    have hsum_a : (∑ q ∈ a, q.2 * (if q.1 = p.1 then (if q.1 = 0 then (1 : ℝ) else 1 / 2) else 0)) =
        p.2 * (if p.1 = 0 then (1 : ℝ) else 1 / 2) := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q hq hqp
        have hne : q.1 ≠ p.1 := fun h => hqp (ha_inj hq hp h)
        simp [hne]
      · intro hnp; exact absurd hp hnp
    have hsum_eq := hc p.1 (ha p hp).1
    rw [hsum_a] at hsum_eq
    have hwt_ne : (if p.1 = 0 then (1 : ℝ) else 1 / 2) ≠ 0 := by split_ifs <;> norm_num
    have hnz : p.2 * (if p.1 = 0 then (1 : ℝ) else 1 / 2) ≠ 0 :=
      mul_ne_zero (ha p hp).2 hwt_ne
    have hex : ∃ q ∈ b, q.1 = p.1 := by
      by_contra hnone
      push Not at hnone
      have hzero : (∑ q ∈ b, q.2 *
          (if q.1 = p.1 then (if q.1 = 0 then (1 : ℝ) else 1 / 2) else 0)) = 0 :=
        Finset.sum_eq_zero fun q hq => by simp [hnone q hq]
      exact hnz (hsum_eq.trans hzero)
    rcases hex with ⟨q, hq, hq1⟩
    have hsum_b : (∑ r ∈ b, r.2 * (if r.1 = p.1 then (if r.1 = 0 then (1 : ℝ) else 1 / 2) else 0)) =
        q.2 * (if p.1 = 0 then (1 : ℝ) else 1 / 2) := by
      rw [Finset.sum_eq_single q]
      · simp [hq1]
      · intro r hr hrq
        have hne : r.1 ≠ p.1 := fun h => hrq (hb_inj hr hq (h.trans hq1.symm))
        simp [hne]
      · intro hnq; exact absurd hq hnq
    rw [hsum_b] at hsum_eq
    have hq2 : q.2 = p.2 := (mul_right_cancel₀ hwt_ne hsum_eq).symm
    have hqp : p = q := Prod.ext hq1.symm hq2.symm
    exact hqp ▸ hq
  exact Finset.Subset.antisymm
    (hsub s₁ s₂ hs₁ hs₁_inj hs₂ hs₂_inj hcoeff)
    (hsub s₂ s₁ hs₂ hs₂_inj hs₁ hs₁_inj fun ω hω => (hcoeff ω hω).symm)

end Helpers

/-- A memoryless response `y = a * x + b * x ^ 2` to a two-tone cosine input has the
explicit constant, fundamental, second-harmonic, sum-frequency and difference-frequency
coefficients below, without restrictions on its real parameters. For positive input frequencies
with all seven listed frequencies distinct, its nonzero frequency–coefficient pairs form the
unique finite cosine expansion at distinct nonnegative frequencies. In each pair the signed
coefficient is the amplitude, and its absolute value is the magnitude.

The cubic single-tone identity gives the first and third harmonics. For the general odd-response
refinement we assume a continuous real nonlinearity and a positive single-tone frequency:
continuity ensures that the Fourier coefficient integrals exist. The response is periodic and
changes sign after half a period; its DC and even cosine Fourier coefficients, and all sine
Fourier coefficients, vanish. Thus only odd cosine harmonics can have nonzero coefficients.

Feynman, Leighton and Sands use linear gain $K$ and quadratic coefficient $K\epsilon$, with
$\epsilon$ small. Their two-tone calculation gives the constant, fundamental, doubled, sum and
difference terms. The uniqueness statement for arbitrary distinct nonnegative frequencies and the
Fourier coefficient statement for every continuous odd response are further targets, not results
proved in the cited chapter.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume I, New Millennium Edition, Sections 50-2, 50-5 and 50-6,
https://www.feynmanlectures.caltech.edu/I_50.html. -/
public theorem quadraticResponse_harmonics (a b A₁ A₂ ω₁ ω₂ : ℝ) :
    let x : ℝ → ℝ := fun t => A₁ * Real.cos (ω₁ * t) + A₂ * Real.cos (ω₂ * t)
    let y : ℝ → ℝ := fun t => a * x t + b * (x t) ^ 2
    let S := quadraticResponseSpectrum a b A₁ A₂ ω₁ ω₂
    (∀ t : ℝ,
      y t = b * (A₁ ^ 2 + A₂ ^ 2) / 2 +
        a * A₁ * Real.cos (ω₁ * t) + a * A₂ * Real.cos (ω₂ * t) +
        b * A₁ ^ 2 / 2 * Real.cos ((2 * ω₁) * t) +
        b * A₂ ^ 2 / 2 * Real.cos ((2 * ω₂) * t) +
        b * A₁ * A₂ * (Real.cos ((ω₁ + ω₂) * t) + Real.cos ((ω₁ - ω₂) * t))) ∧
    (0 < ω₁ → 0 < ω₂ → ((quadraticResponseLines a b A₁ A₂ ω₁ ω₂).map Prod.fst).Nodup →
      (∀ p ∈ S, 0 ≤ p.1 ∧ p.2 ≠ 0) ∧
      Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) ∧
      (∀ t : ℝ, y t = ∑ p ∈ S, p.2 * Real.cos (p.1 * t)) ∧
      (∀ s : Finset (ℝ × ℝ),
        (∀ p ∈ s, 0 ≤ p.1 ∧ p.2 ≠ 0) →
        Set.InjOn Prod.fst (s : Set (ℝ × ℝ)) →
        (∀ t : ℝ, y t = ∑ p ∈ s, p.2 * Real.cos (p.1 * t)) → s = S)) ∧
    (∀ A ω t : ℝ,
      (A * Real.cos (ω * t)) ^ 3 =
        A ^ 3 / 4 * (3 * Real.cos (ω * t) + Real.cos ((3 * ω) * t))) ∧
    (∀ (f : ℝ → ℝ) (A ω : ℝ), Continuous f → (∀ u : ℝ, f (-u) = -f u) → 0 < ω →
      let z : ℝ → ℝ := fun t => f (A * Real.cos (ω * t))
      let T := 2 * Real.pi / ω
      Function.Periodic z T ∧
      (∀ t : ℝ, z (t + Real.pi / ω) = -z t) ∧
      (∀ n : ℕ,
        IntervalIntegrable (fun t => z t * Real.cos ((n : ℝ) * ω * t))
          MeasureTheory.volume 0 T ∧
        IntervalIntegrable (fun t => z t * Real.sin ((n : ℝ) * ω * t))
          MeasureTheory.volume 0 T) ∧
      (∀ n : ℕ, (∫ t in 0..T, z t * Real.cos ((2 * (n : ℝ)) * ω * t)) = 0) ∧
      (∀ n : ℕ, (∫ t in 0..T, z t * Real.sin ((n : ℝ) * ω * t)) = 0)) := by
  classical
  intro x y S
  -- 1. Two-tone quadratic trigonometric identity.
  have hQuad : ∀ t : ℝ,
      y t = b * (A₁ ^ 2 + A₂ ^ 2) / 2 +
        a * A₁ * Real.cos (ω₁ * t) + a * A₂ * Real.cos (ω₂ * t) +
        b * A₁ ^ 2 / 2 * Real.cos ((2 * ω₁) * t) +
        b * A₂ ^ 2 / 2 * Real.cos ((2 * ω₂) * t) +
        b * A₁ * A₂ * (Real.cos ((ω₁ + ω₂) * t) + Real.cos ((ω₁ - ω₂) * t)) := by
    intro t
    dsimp only [y, x]
    have hsq1 : Real.cos (ω₁ * t) ^ 2 = (1 + Real.cos ((2 * ω₁) * t)) / 2 := by
      have h := Real.cos_sq (ω₁ * t)
      have h2 : 2 * (ω₁ * t) = (2 * ω₁) * t := by ring
      rw [h2] at h
      linarith
    have hsq2 : Real.cos (ω₂ * t) ^ 2 = (1 + Real.cos ((2 * ω₂) * t)) / 2 := by
      have h := Real.cos_sq (ω₂ * t)
      have h2 : 2 * (ω₂ * t) = (2 * ω₂) * t := by ring
      rw [h2] at h
      linarith
    have hcross : 2 * Real.cos (ω₁ * t) * Real.cos (ω₂ * t) =
        Real.cos ((ω₁ + ω₂) * t) + Real.cos ((ω₁ - ω₂) * t) := by
      have h1 : (ω₁ + ω₂) * t = ω₁ * t + ω₂ * t := by ring
      have h2 : (ω₁ - ω₂) * t = ω₁ * t - ω₂ * t := by ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring
    linear_combination b * A₁ ^ 2 * hsq1 + b * A₂ ^ 2 * hsq2 + b * A₁ * A₂ * hcross
  -- 2. Spectral-line properties and uniqueness of finite cosine expansion.
  have hSpec : 0 < ω₁ → 0 < ω₂ →
      ((quadraticResponseLines a b A₁ A₂ ω₁ ω₂).map Prod.fst).Nodup →
      (∀ p ∈ S, 0 ≤ p.1 ∧ p.2 ≠ 0) ∧
      Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) ∧
      (∀ t : ℝ, y t = ∑ p ∈ S, p.2 * Real.cos (p.1 * t)) ∧
      (∀ s : Finset (ℝ × ℝ),
        (∀ p ∈ s, 0 ≤ p.1 ∧ p.2 ≠ 0) →
        Set.InjOn Prod.fst (s : Set (ℝ × ℝ)) →
        (∀ t : ℝ, y t = ∑ p ∈ s, p.2 * Real.cos (p.1 * t)) → s = S) := by
    intro hω₁ hω₂ hnodup_fst
    set L := quadraticResponseLines a b A₁ A₂ ω₁ ω₂
    have hnodup_L : L.Nodup := List.Nodup.of_map Prod.fst hnodup_fst
    have hS_props : ∀ p ∈ S, 0 ≤ p.1 ∧ p.2 ≠ 0 := by
      intro p hp
      have hp' : p ∈ L.toFinset ∧ p.2 ≠ 0 := by
        simpa only [S, quadraticResponseSpectrum, Finset.mem_filter] using hp
      refine ⟨?_, hp'.2⟩
      have hmem : p ∈ L := List.mem_toFinset.mp hp'.1
      simp only [L, quadraticResponseLines, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact hω₁.le
      · exact hω₂.le
      · linarith
      · linarith
      · linarith
      · exact abs_nonneg _
    have hS_inj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := by
      intro p hp q hq hpq
      have hpL : p ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp hp).1
      have hqL : q ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp hq).1
      by_contra hne
      obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hpL
      obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hqL
      have hij : i ≠ j := fun h => hne (by subst h; rw [← hpi, ← hqj])
      have hmap_eq : (L.map Prod.fst)[i]'(by simpa using hi) =
          (L.map Prod.fst)[j]'(by simpa using hj) := by
        simp [hpi, hqj, hpq]
      have hfin : (⟨i, by simpa using hi⟩ : Fin (L.map Prod.fst).length) =
          ⟨j, by simpa using hj⟩ :=
        List.nodup_iff_injective_getElem.mp hnodup_fst hmap_eq
      exact hij (congrArg Fin.val hfin)
    have hS_sum : ∀ t : ℝ, y t = ∑ p ∈ S, p.2 * Real.cos (p.1 * t) := by
      intro t
      have hfilt : ∑ p ∈ S, p.2 * Real.cos (p.1 * t) =
          ∑ p ∈ L.toFinset, p.2 * Real.cos (p.1 * t) := by
        change ∑ p ∈ L.toFinset.filter (fun p => p.2 ≠ 0), p.2 * Real.cos (p.1 * t) = _
        exact Finset.sum_filter_of_ne fun p _ hne => fun h0 => hne (by simp [h0])
      rw [hfilt, List.sum_toFinset _ hnodup_L]
      have habs_cos : Real.cos (|ω₁ - ω₂| * t) = Real.cos ((ω₁ - ω₂) * t) := by
        rcases abs_cases (ω₁ - ω₂) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]
        · rw [h, neg_mul, Real.cos_neg]
      rw [hQuad t]
      simp only [L, quadraticResponseLines, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, zero_mul, Real.cos_zero, mul_one, add_zero, habs_cos]
      ring
    refine ⟨hS_props, hS_inj, hS_sum, fun s hs hs_inj hs_sum => ?_⟩
    exact finset_cos_unique s S hs hs_inj hS_props hS_inj fun t =>
      (hs_sum t).symm.trans (hS_sum t)
  -- 3. Cubic single-tone trigonometric identity.
  have hCubic : ∀ A ω t : ℝ,
      (A * Real.cos (ω * t)) ^ 3 =
        A ^ 3 / 4 * (3 * Real.cos (ω * t) + Real.cos ((3 * ω) * t)) := by
    intro A ω t
    have h3 := Real.cos_three_mul (ω * t)
    have harg : 3 * (ω * t) = (3 * ω) * t := by ring
    rw [harg] at h3
    linear_combination -(A ^ 3 / 4) * h3
  -- 4. General continuous odd nonlinearity: periodicity, half-period sign flip, Fourier zeros.
  have hOdd : ∀ (f : ℝ → ℝ) (A ω : ℝ), Continuous f → (∀ u : ℝ, f (-u) = -f u) → 0 < ω →
      let z : ℝ → ℝ := fun t => f (A * Real.cos (ω * t))
      let T := 2 * Real.pi / ω
      Function.Periodic z T ∧
      (∀ t : ℝ, z (t + Real.pi / ω) = -z t) ∧
      (∀ n : ℕ,
        IntervalIntegrable (fun t => z t * Real.cos ((n : ℝ) * ω * t))
          MeasureTheory.volume 0 T ∧
        IntervalIntegrable (fun t => z t * Real.sin ((n : ℝ) * ω * t))
          MeasureTheory.volume 0 T) ∧
      (∀ n : ℕ, (∫ t in 0..T, z t * Real.cos ((2 * (n : ℝ)) * ω * t)) = 0) ∧
      (∀ n : ℕ, (∫ t in 0..T, z t * Real.sin ((n : ℝ) * ω * t)) = 0) := by
    intro f A ω hf hodd hω z T
    have hω_ne : ω ≠ 0 := hω.ne'
    have hz_cont : Continuous z :=
      hf.comp (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hper : Function.Periodic z T := by
      intro t
      dsimp only [z, T]
      have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
        field_simp [hω_ne]
      rw [harg, Real.cos_add_two_pi]
    have hhalf : ∀ t : ℝ, z (t + Real.pi / ω) = -z t := by
      intro t
      dsimp only [z]
      have harg : ω * (t + Real.pi / ω) = ω * t + Real.pi := by
        field_simp [hω_ne]
      rw [harg, Real.cos_add_pi, mul_neg, hodd]
    have hint : ∀ n : ℕ,
        IntervalIntegrable (fun t => z t * Real.cos ((n : ℝ) * ω * t))
          MeasureTheory.volume 0 T ∧
        IntervalIntegrable (fun t => z t * Real.sin ((n : ℝ) * ω * t))
          MeasureTheory.volume 0 T := fun n =>
      ⟨(hz_cont.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 T,
       (hz_cont.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 T⟩
    have heven_cos : ∀ n : ℕ,
        (∫ t in (0 : ℝ)..T, z t * Real.cos ((2 * (n : ℝ)) * ω * t)) = 0 := by
      intro n
      have hcont_g : Continuous (fun t => z t * Real.cos ((2 * (n : ℝ)) * ω * t)) :=
        hz_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hcont_g.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / ω))
        (hcont_g.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / ω) T)).symm
      rw [hsplit]
      have hT_eq : T = Real.pi / ω + Real.pi / ω := by dsimp only [T]; ring
      have hshift : (∫ t in (Real.pi / ω)..T, z t * Real.cos ((2 * (n : ℝ)) * ω * t)) =
          -(∫ u in (0 : ℝ)..(Real.pi / ω), z u * Real.cos ((2 * (n : ℝ)) * ω * u)) := by
        have h1 := intervalIntegral.integral_comp_add_right
          (fun t => z t * Real.cos ((2 * (n : ℝ)) * ω * t)) (Real.pi / ω)
          (a := (0 : ℝ)) (b := Real.pi / ω)
        rw [zero_add, ← hT_eq] at h1
        rw [← h1, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [hhalf u]
        have harg : (2 * (n : ℝ)) * ω * (u + Real.pi / ω) =
            (2 * (n : ℝ)) * ω * u + n * (2 * Real.pi) := by
          field_simp [hω_ne]
        rw [harg, Real.cos_periodic.nat_mul n]
        ring
      rw [hshift, add_neg_cancel]
    have hsine : ∀ n : ℕ,
        (∫ t in (0 : ℝ)..T, z t * Real.sin ((n : ℝ) * ω * t)) = 0 := by
      intro n
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun t => z t * Real.sin ((n : ℝ) * ω * t)) T (a := (0 : ℝ)) (b := T)
      rw [sub_self, sub_zero] at h1
      have hneg : (∫ u in (0 : ℝ)..T, z (T - u) * Real.sin ((n : ℝ) * ω * (T - u))) =
          -(∫ u in (0 : ℝ)..T, z u * Real.sin ((n : ℝ) * ω * u)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u _ => ?_
        have hz_sym : z (T - u) = z u := by
          dsimp only [z, T]
          have harg : ω * (2 * Real.pi / ω - u) = 2 * Real.pi - ω * u := by
            field_simp [hω_ne]
          rw [harg, Real.cos_two_pi_sub]
        have hsin_sym : Real.sin ((n : ℝ) * ω * (T - u)) = -Real.sin ((n : ℝ) * ω * u) := by
          dsimp only [T]
          have harg : (n : ℝ) * ω * (2 * Real.pi / ω - u) =
              -((n : ℝ) * ω * u) + n * (2 * Real.pi) := by
            field_simp [hω_ne]; ring
          rw [harg, Real.sin_periodic.nat_mul n, Real.sin_neg]
        rw [hz_sym, hsin_sym]
        ring
      rw [hneg] at h1
      linarith
    exact ⟨hper, hhalf, hint, heven_cos, hsine⟩
  exact ⟨hQuad, hSpec, hCubic, hOdd⟩

end WantedExt.Physics
