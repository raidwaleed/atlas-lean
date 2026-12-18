/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRIDistributedDelayRelapse
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Global dynamics of the SIRI distributed-delay relapse model

This module proves global existence, positive invariance of the feasible region, and the sharp
threshold global asymptotic stability of the disease-free and endemic equilibria for the SIRI
epidemic model with distributed delay and relapse (`SIRIDistributedDelayRelapse`).

Source: A. Elazzouzi, A. Lamrani Alaoui, M. Tilioua and D. F. M. Torres, *Analysis of a SIRI
Epidemic Model with Distributed Delay and Relapse*, Stat. Optim. Inf. Comput. 7 (2019), 545–557.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace WantedExt.Biology.Epidemiology.SIRIDistributedDelayRelapseWanted

open Domains.Biology.Epidemiology.SIRIDistributedDelayRelapse

section Helpers

private lemma flow_nonneg {p : Rates} {K : Kernel} {f : ℝ × ℝ → ℝ} (hf : IsIncidence f)
    {x : ℝ → State} {t : ℝ} (hs : 0 ≤ (x t).1)
    (hi : ∀ τ ∈ Icc 0 K.h, 0 ≤ (x (t - τ)).2.1) :
    0 ≤ flow p K f x t := by
  unfold flow
  refine mul_nonneg p.transmission_pos.le ?_
  rw [intervalIntegral.integral_of_le K.horizon_pos.le]
  refine setIntegral_nonneg measurableSet_Ioc fun τ hτ => ?_
  have hτ' : τ ∈ Icc 0 K.h := ⟨hτ.1.le, hτ.2⟩
  exact mul_nonneg (K.nonneg τ hτ') (hf.nonneg _ hs _ (hi τ hτ'))

private lemma flow_eq_zero_of_s_eq_zero {p : Rates} {K : Kernel} {f : ℝ × ℝ → ℝ}
    (hf : IsIncidence f) {x : ℝ → State} {t : ℝ} (hs : (x t).1 = 0)
    (hi : ∀ τ ∈ Icc 0 K.h, 0 ≤ (x (t - τ)).2.1) :
    flow p K f x t = 0 := by
  unfold flow
  have h0 : ∀ τ ∈ Ioc 0 K.h, K.density τ * f ((x t).1, (x (t - τ)).2.1) = 0 := fun τ hτ => by
    rw [hs, hf.zero_left _ (hi τ ⟨hτ.1.le, hτ.2⟩), mul_zero]
  rw [intervalIntegral.integral_of_le K.horizon_pos.le,
    setIntegral_eq_zero_of_forall_eq_zero h0, mul_zero]

private lemma gronwall_lower_Icc {u u' : ℝ → ℝ} {k T : ℝ}
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Ici 0) t)
    (hk : ∀ t ∈ Icc 0 T, -(k * u t) ≤ u' t) (h0 : 0 < u 0) :
    ∀ t ∈ Icc 0 T, 0 < u t := by
  intro t ht
  have hb := le_gronwallBound_of_liminf_deriv_right_le (f := fun s => -u s) (f' := fun s => -u' s)
    (δ := -u 0) (K := -k) (ε := 0)
    (fun s hs => ((hu s hs).continuousWithinAt.mono Icc_subset_Ici_self).neg)
    (fun s hs _ hr => ((hu s ⟨hs.1, le_of_lt hs.2⟩).neg.mono
      (Ici_subset_Ici.2 hs.1)).liminf_right_slope_le hr)
    le_rfl (fun s hs => by nlinarith [hk s ⟨hs.1, le_of_lt hs.2⟩]) t ht
  rw [gronwallBound_ε0, sub_zero] at hb
  nlinarith [mul_pos h0 (Real.exp_pos (-k * t))]

private lemma total_pop_bound {p : Rates} {K : Kernel} {f : ℝ × ℝ → ℝ}
    {x : ℝ → State} (hx : IsSolution p K f x)
    (hi : ∀ t ≥ 0, 0 ≤ (x t).2.1) :
    ∀ t ≥ 0, (x t).1 + (x t).2.1 + (x t).2.2 - p.Λ / p.μ ≤
      ((x 0).1 + (x 0).2.1 + (x 0).2.2 - p.Λ / p.μ) * Real.exp (-p.μ * t) := by
  intro t ht
  let N : ℝ → ℝ := fun u => (x u).1 + (x u).2.1 + (x u).2.2 - p.Λ / p.μ
  have hN : ∀ u ∈ Icc 0 t, HasDerivWithinAt N
      (p.Λ - p.μ * ((x u).1 + (x u).2.1 + (x u).2.2) - p.c * (x u).2.1) (Ici 0) u := by
    intro u hu
    have hd := hx.2 u hu.1
    have h1 : HasDerivWithinAt (fun v => (x v).1) (field p (x u) (flow p K f x u)).1 (Ici 0) u :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt u hd
    have h2 : HasDerivWithinAt (fun v => (x v).2.1)
        (field p (x u) (flow p K f x u)).2.1 (Ici 0) u :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u hd
    have h3 : HasDerivWithinAt (fun v => (x v).2.2)
        (field p (x u) (flow p K f x u)).2.2 (Ici 0) u :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u hd
    convert ((h1.add h2).add h3).sub_const (p.Λ / p.μ) using 1
    simp [field]; ring
  have hk : ∀ u ∈ Ico 0 t,
      p.Λ - p.μ * ((x u).1 + (x u).2.1 + (x u).2.2) - p.c * (x u).2.1 ≤ (-p.μ) * N u + 0 := by
    intro u hu
    have hcu : 0 ≤ p.c * (x u).2.1 := mul_nonneg p.diseaseDeath_nonneg (hi u hu.1)
    have hμ : p.μ * (p.Λ / p.μ) = p.Λ := mul_div_cancel₀ _ p.death_pos.ne'
    dsimp [N]
    linarith
  have hb := le_gronwallBound_of_liminf_deriv_right_le
    (f := N) (f' := fun u => p.Λ - p.μ * ((x u).1 + (x u).2.1 + (x u).2.2) - p.c * (x u).2.1)
    (δ := N 0) (K := -p.μ) (ε := 0)
    (fun u hu => (hN u hu).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu _ hr => ((hN u ⟨hu.1, le_of_lt hu.2⟩).mono
      (Ici_subset_Ici.2 hu.1)).liminf_right_slope_le hr)
    le_rfl hk t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at hb
  exact hb

end Helpers

/-- Let $f$ be an incidence function (`IsIncidence`: (H1)–(H3), $C^1$ on the open quadrant and
continuous on the closed nonnegative quadrant). Every solution $(s, i, r)$ of equation (1)
(`IsSolution`) whose history is componentwise nonnegative on $[-h, 0]$, with
$s(0), i(0), r(0) > 0$, satisfies $s(t), i(t), r(t) > 0$ for all $t \ge 0$; if moreover
$s(0) + i(0) + r(0) \le \Lambda/\mu$, then $s(t) + i(t) + r(t) \le \Lambda/\mu$ for all $t \ge 0$.
Here $h$ is the horizon of the delay kernel, $\Lambda$ the recruitment rate and $\mu$ the natural
death rate.

Source: Elazzouzi et al. (2019), Theorem 1. -/
public theorem positive_invariant (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (x : ℝ → State) (hx : IsSolution p K f x) (hφ : AdmissibleHistory K x) :
    ∀ t ≥ 0, 0 < (x t).1 ∧ 0 < (x t).2.1 ∧ 0 < (x t).2.2 ∧
      ((x 0).1 + (x 0).2.1 + (x 0).2.2 ≤ p.Λ / p.μ →
        (x t).1 + (x t).2.1 + (x t).2.2 ≤ p.Λ / p.μ) := by
  have hpos : ∀ t ≥ 0, 0 < (x t).1 ∧ 0 < (x t).2.1 ∧ 0 < (x t).2.2 := by
    by_contra hbad
    push Not at hbad
    let S : Set ℝ := {t | 0 ≤ t ∧ ((x t).1 ≤ 0 ∨ (x t).2.1 ≤ 0 ∨ (x t).2.2 ≤ 0)}
    have hSne : S.Nonempty := by
      obtain ⟨t, ht, h⟩ := hbad
      refine ⟨t, ht, ?_⟩
      by_cases h1 : 0 < (x t).1
      · by_cases h2 : 0 < (x t).2.1
        · exact Or.inr (Or.inr (h h1 h2))
        · exact Or.inr (Or.inl (le_of_not_gt h2))
      · exact Or.inl (le_of_not_gt h1)
    let T := sInf S
    have hSclosed : IsClosed S := by
      have hcont : ContinuousOn x (Ici 0) :=
        hx.1.mono (Ici_subset_Ici.2 (neg_nonpos.mpr K.horizon_pos.le))
      have hsub : S = Ici 0 ∩ (x ⁻¹' {y : State | y.1 ≤ 0 ∨ y.2.1 ≤ 0 ∨ y.2.2 ≤ 0}) := rfl
      rw [hsub]
      refine hcont.preimage_isClosed_of_isClosed isClosed_Ici ?_
      exact (isClosed_le continuous_fst continuous_const).union
        ((isClosed_le (continuous_fst.comp continuous_snd) continuous_const).union
          (isClosed_le (continuous_snd.comp continuous_snd) continuous_const))
    have hTmem : T ∈ S :=
      hSclosed.csInf_mem hSne ⟨0, fun _ hy => hy.1⟩
    have hTpos : 0 < T := by
      rcases eq_or_lt_of_le hTmem.1 with h0 | h0
      · exfalso
        rw [← h0] at hTmem
        rcases hTmem.2 with h1 | h2 | h3 <;> linarith [hφ.2.1, hφ.2.2.1, hφ.2.2.2]
      · exact h0
    have hltT : ∀ u ∈ Ico 0 T, 0 < (x u).1 ∧ 0 < (x u).2.1 ∧ 0 < (x u).2.2 := by
      intro u hu
      by_contra hnu
      have huS : u ∈ S := by
        refine ⟨hu.1, ?_⟩
        by_cases h1 : 0 < (x u).1
        · by_cases h2 : 0 < (x u).2.1
          · exact Or.inr (Or.inr (le_of_not_gt (fun h3 => hnu ⟨h1, h2, h3⟩)))
          · exact Or.inr (Or.inl (le_of_not_gt h2))
        · exact Or.inl (le_of_not_gt h1)
      exact (not_lt_of_ge (csInf_le ⟨0, fun y (hy : y ∈ S) => hy.1⟩ huS)) hu.2
    have hnonneg_T : ∀ u ∈ Icc (-K.h) T, 0 ≤ (x u).1 ∧ 0 ≤ (x u).2.1 ∧ 0 ≤ (x u).2.2 := by
      intro u hu
      by_cases hu0 : u ≤ 0
      · exact hφ.1 u ⟨hu.1, hu0⟩
      · have hu' : 0 < u := lt_of_not_ge hu0
        rcases eq_or_lt_of_le hu.2 with rfl | huT
        · have hcont : ContinuousWithinAt x (Ico 0 T) T :=
            (hx.1 T hu.1).mono
              (Ico_subset_Ici_self.trans (Ici_subset_Ici.2 (neg_nonpos.mpr K.horizon_pos.le)))
          have hcl : ∀ᶠ v in 𝓝[Ico 0 T] T, 0 ≤ (x v).1 ∧ 0 ≤ (x v).2.1 ∧ 0 ≤ (x v).2.2 := by
            filter_upwards [self_mem_nhdsWithin] with v hv
            have hv' := hltT v hv
            exact ⟨hv'.1.le, hv'.2.1.le, hv'.2.2.le⟩
          have hmem : T ∈ closure (Ico 0 T) := by
            rw [closure_Ico hTpos.ne]
            exact ⟨hTpos.le, le_rfl⟩
          have hnhds : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
          have ht1 : Tendsto (fun v => (x v).1) (𝓝[Ico 0 T] T) (𝓝 (x T).1) :=
            continuous_fst.continuousAt.tendsto.comp hcont
          have ht2 : Tendsto (fun v => (x v).2.1) (𝓝[Ico 0 T] T) (𝓝 (x T).2.1) :=
            (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hcont
          have ht3 : Tendsto (fun v => (x v).2.2) (𝓝[Ico 0 T] T) (𝓝 (x T).2.2) :=
            (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hcont
          exact ⟨ge_of_tendsto ht1 (hcl.mono fun _ h => h.1),
            ge_of_tendsto ht2 (hcl.mono fun _ h => h.2.1),
            ge_of_tendsto ht3 (hcl.mono fun _ h => h.2.2)⟩
        · have hv := hltT u ⟨hu'.le, huT⟩
          exact ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩
    have hi_pos_T : 0 < (x T).2.1 := by
      refine gronwall_lower_Icc (u := fun v => (x v).2.1)
        (u' := fun v => (field p (x v) (flow p K f x v)).2.1) (k := p.μ + p.c + p.γ)
        ?_ ?_ hφ.2.2.1 T ⟨hTpos.le, le_rfl⟩
      · intro u hu
        exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u (hx.2 u hu.1)
      · intro u hu
        have hu_nn := hnonneg_T u ⟨by linarith [K.horizon_pos, hu.1], hu.2⟩
        have hflow : 0 ≤ flow p K f x u := flow_nonneg hf hu_nn.1 fun τ hτ =>
          (hnonneg_T (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2.1
        have hr_nn : 0 ≤ p.δ * (x u).2.2 := mul_nonneg p.relapse_nonneg hu_nn.2.2
        dsimp [field]
        linarith
    have hr_pos_T : 0 < (x T).2.2 := by
      refine gronwall_lower_Icc (u := fun v => (x v).2.2)
        (u' := fun v => (field p (x v) (flow p K f x v)).2.2) (k := p.μ + p.δ)
        ?_ ?_ hφ.2.2.2 T ⟨hTpos.le, le_rfl⟩
      · intro u hu
        exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u (hx.2 u hu.1)
      · intro u hu
        have hu_nn := hnonneg_T u ⟨by linarith [K.horizon_pos, hu.1], hu.2⟩
        have hi_nn : 0 ≤ p.γ * (x u).2.1 := mul_nonneg p.recovery_pos.le hu_nn.2.1
        dsimp [field]
        linarith
    have hs_zero_T : (x T).1 = 0 := by
      have hs_nn := (hnonneg_T T ⟨by linarith [K.horizon_pos, hTpos], le_rfl⟩).1
      rcases hTmem.2 with hs_le | hi_le | hr_le
      · exact le_antisymm hs_le hs_nn
      · exact absurd hi_le (not_le_of_gt hi_pos_T)
      · exact absurd hr_le (not_le_of_gt hr_pos_T)
    have hflow0 : flow p K f x T = 0 := flow_eq_zero_of_s_eq_zero hf hs_zero_T fun τ hτ =>
      (hnonneg_T (T - τ) ⟨by linarith [hTpos, hτ.2], by linarith [hτ.1]⟩).2.1
    have hs_deriv : HasDerivWithinAt (fun u => (x u).1) p.Λ (Ici 0) T := by
      have hd := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt T
        (hx.2 T hTpos.le)
      exact hd.congr_deriv (by simp [field, hs_zero_T, hflow0])
    have hs_at : HasDerivAt (fun u => (x u).1) p.Λ T :=
      hs_deriv.hasDerivAt (Ici_mem_nhds hTpos)
    have hlim : Tendsto (fun t => t⁻¹ • ((x (T + t)).1 - (x T).1)) (𝓝[<] 0) (𝓝 p.Λ) :=
      hs_at.tendsto_slope_zero_left
    have hIoo : Ioo (-T) 0 ∈ 𝓝[<] (0 : ℝ) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Ioi (-T), Ioi_mem_nhds (neg_lt_zero.mpr hTpos), fun t ht => ⟨ht.1, ht.2⟩⟩
    have h1 : ∀ᶠ t in 𝓝[<] (0 : ℝ), p.Λ / 2 < t⁻¹ • ((x (T + t)).1 - (x T).1) :=
      hlim (Ioi_mem_nhds (half_lt_self p.recruitment_pos))
    have h2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
    have h3 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Ioo (-T) 0 := hIoo
    have hfilt : ∀ᶠ t in 𝓝[<] (0 : ℝ),
        p.Λ / 2 < t⁻¹ • ((x (T + t)).1 - (x T).1) ∧ t < 0 ∧ t ∈ Ioo (-T) 0 :=
      h1.and (h2.and h3)
    obtain ⟨t, ht_pos, ht_neg, ht_Ioo⟩ := Filter.Eventually.exists hfilt
    have hsub_neg : (x (T + t)).1 - (x T).1 < 0 := by
      have hdiv : 0 < ((x (T + t)).1 - (x T).1) / t := by
        have hp : 0 < p.Λ / 2 := half_pos p.recruitment_pos
        linarith [show t⁻¹ • ((x (T + t)).1 - (x T).1) = ((x (T + t)).1 - (x T).1) / t by
          simp [smul_eq_mul, div_eq_inv_mul]]
      have ht_lt : t < 0 := ht_neg
      nlinarith [div_mul_cancel₀ ((x (T + t)).1 - (x T).1) ht_lt.ne]
    have hpos_u := (hltT (T + t) ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩).1
    linarith [hs_zero_T]
  intro t ht
  refine ⟨(hpos t ht).1, (hpos t ht).2.1, (hpos t ht).2.2, fun hN0 => ?_⟩
  have hb := total_pop_bound hx (fun u hu => (hpos u hu).2.1.le) t ht
  have h1 : (x 0).1 + (x 0).2.1 + (x 0).2.2 - p.Λ / p.μ ≤ 0 := by linarith
  have h2 : ((x 0).1 + (x 0).2.1 + (x 0).2.2 - p.Λ / p.μ) * Real.exp (-p.μ * t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
  linarith

section GlobalExistence

private noncomputable def eulerFun (p : Rates) (K : Kernel) (f_ext : ℝ × ℝ → ℝ)
    (φ_ext : ℝ → State) (n : ℕ) : ℕ → ℝ → State
  | 0 => φ_ext
  | k + 1 =>
    let h := (1 : ℝ) / n
    let prev := eulerFun p K f_ext φ_ext n k
    let xk := prev (k * h)
    let v := field p xk (flow p K f_ext prev (k * h))
    fun t => if t ≤ k * h then prev t else xk + (t - k * h) • v

private lemma eulerFun_continuous (p : Rates) (K : Kernel) (f_ext : ℝ × ℝ → ℝ)
    (φ_ext : ℝ → State) (hφ : Continuous φ_ext) (n k : ℕ) :
    Continuous (eulerFun p K f_ext φ_ext n k) := by
  induction k with
  | zero => exact hφ
  | succ k ih =>
    dsimp [eulerFun]
    refine Continuous.if_le ih ?_ continuous_id continuous_const fun t ht => ?_
    · exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
    · simp [ht]

private lemma eulerFun_eq_of_le (p : Rates) (K : Kernel) (f_ext : ℝ × ℝ → ℝ)
    (φ_ext : ℝ → State) (n : ℕ) {k m : ℕ} (hkm : k ≤ m) {t : ℝ}
    (ht : t ≤ k * ((1 : ℝ) / n)) :
    eulerFun p K f_ext φ_ext n m t = eulerFun p K f_ext φ_ext n k t := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkm
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hk_le : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hm : t ≤ m * ((1 : ℝ) / n) := by
        have : (k : ℝ) ≤ m := Nat.cast_le.mpr hk_le
        linarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 1 / n)]
      dsimp [eulerFun]
      split_ifs
      exact ih hk_le

private lemma eulerFun_step_eq (p : Rates) (K : Kernel) (f_ext : ℝ × ℝ → ℝ)
    (φ_ext : ℝ → State) (n k : ℕ) {t : ℝ} (ht1 : k * ((1 : ℝ) / n) ≤ t) :
    eulerFun p K f_ext φ_ext n (k + 1) t =
      eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n)) +
        (t - k * ((1 : ℝ) / n)) •
          field p (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n)))
            (flow p K f_ext (eulerFun p K f_ext φ_ext n k) (k * ((1 : ℝ) / n))) := by
  dsimp [eulerFun]
  split_ifs with h
  · have heq : t = k * ((1 : ℝ) / n) := le_antisymm h ht1
    simp [heq]
  · rfl

private lemma eulerFun_bounds (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (φ : ℝ → State) (hφ : AdmissibleHistory K φ)
    (f_ext : ℝ × ℝ → ℝ) (hf_ext_def : f_ext = fun q => f (max q.1 0, max q.2 0))
    (hf_ext_cont : Continuous f_ext) (hf_ext_nn : ∀ q, 0 ≤ f_ext q)
    (φ_ext : ℝ → State) (hφ_ext_cont : Continuous φ_ext)
    (hφ_ext_eq : ∀ t ≤ 0, φ_ext t ∈ φ '' Icc (-K.h) 0)
    (hφ_ext_on : EqOn φ_ext φ (Icc (-K.h) 0))
    (M_φ : ℝ) (hM_φ : ∀ t ≤ 0, (φ_ext t).2.1 ≤ M_φ)
    (M₀ : ℝ) (hM₀_def : M₀ = max ((φ 0).1 + (φ 0).2.1 + (φ 0).2.2) (p.Λ / p.μ))
    (M_i : ℝ) (hM_i_def : M_i = max (M₀ + 1) M_φ)
    (B_f' : ℝ) (hB_f_nn : 0 ≤ B_f')
    (hB_f_bound : ∀ s ∈ Icc (0 : ℝ) (M₀ + 1), ∀ i ∈ Icc (0 : ℝ) M_i, f_ext (s, i) ≤ B_f')
    (B_s : ℝ) (hB_s_def : B_s = p.Λ + p.μ * (M₀ + 1) + p.β * B_f')
    (hB_s_pos : 0 < B_s)
    (N₀ : ℕ) (hN₀ : max (p.μ + p.c + p.γ + 1) (max (p.μ + p.δ + 1) (B_s + 1)) < N₀)
    (hN₀_pos : 0 < N₀) :
    ∀ n ≥ N₀, ∀ k ≤ n,
      0 ≤ (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))).2.1 ∧
      0 ≤ (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))).2.2 ∧
      -B_s * ((1 : ℝ) / n) ≤ (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))).1 ∧
      (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))).1 +
        (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))).2.1 +
        (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))).2.2 ≤ M₀ ∧
      (∀ t ≤ k * ((1 : ℝ) / n), 0 ≤ (eulerFun p K f_ext φ_ext n k t).2.1 ∧
        (eulerFun p K f_ext φ_ext n k t).2.1 ≤ M_i) := by
  intro n hn k hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hN₀_pos hn)
  have h_step_pos : (0 : ℝ) < 1 / n := by positivity
  have hn_ge : max (p.μ + p.c + p.γ + 1) (max (p.μ + p.δ + 1) (B_s + 1)) < n :=
    hN₀.trans_le (Nat.cast_le.mpr hn)
  have hμcg : (p.μ + p.c + p.γ) * (1 / n) ≤ 1 := by
    have h1 : p.μ + p.c + p.γ ≤ n :=
      (le_trans (by linarith) (le_max_left (p.μ + p.c + p.γ + 1)
        (max (p.μ + p.δ + 1) (B_s + 1)))).trans hn_ge.le
    rw [mul_one_div, div_le_one hn_pos]; exact h1
  have hμδ : (p.μ + p.δ) * (1 / n) ≤ 1 := by
    have h1 : p.μ + p.δ ≤ n :=
      (le_trans (by linarith) (le_trans (le_max_left (p.μ + p.δ + 1) (B_s + 1))
        (le_max_right _ _))).trans hn_ge.le
    rw [mul_one_div, div_le_one hn_pos]; exact h1
  have hμ_le : p.μ * (1 / n) ≤ 1 := by
    have : p.μ ≤ p.μ + p.c + p.γ := by linarith [p.diseaseDeath_nonneg, p.recovery_pos]
    exact (mul_le_mul_of_nonneg_right this h_step_pos.le).trans hμcg
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, eulerFun]
    have h0 : φ_ext 0 = φ 0 := hφ_ext_on ⟨neg_nonpos.mpr K.horizon_pos.le, le_rfl⟩
    rw [h0]
    refine ⟨hφ.2.2.1.le, hφ.2.2.2.le, ?_, ?_, fun t ht => ?_⟩
    · have : -B_s * (1 / n) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB_s_pos.le)
        h_step_pos.le
      linarith [hφ.2.1]
    · rw [hM₀_def]; exact le_max_left _ _
    · obtain ⟨θ, hθ, hθeq⟩ := hφ_ext_eq t ht
      rw [← hθeq]
      refine ⟨(hφ.1 θ hθ).2.1, ?_⟩
      calc (φ θ).2.1 = (φ_ext θ).2.1 := by rw [hφ_ext_on hθ]
        _ ≤ M_φ := hM_φ θ hθ.2
        _ ≤ M_i := by rw [hM_i_def]; exact le_max_right _ _
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    obtain ⟨hi_k, hr_k, hs_k, hN_k, hi_prev⟩ := ih hk_le
    set xk := eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))
    set bk := flow p K f_ext (eulerFun p K f_ext φ_ext n k) (k * ((1 : ℝ) / n))
    have hBs_le : B_s * (1 / n) ≤ 1 := by
      have h1 : B_s ≤ n :=
        (le_trans (by linarith) (le_trans (le_max_right (p.μ + p.δ + 1) (B_s + 1))
          (le_max_right _ _))).trans hn_ge.le
      rw [mul_one_div, div_le_one hn_pos]; exact h1
    have hxk_s_le : xk.1 ≤ M₀ + 1 := by linarith
    have hbk_nn : 0 ≤ bk := by
      dsimp [bk]; unfold flow
      refine mul_nonneg p.transmission_pos.le ?_
      rw [intervalIntegral.integral_of_le K.horizon_pos.le]
      refine setIntegral_nonneg measurableSet_Ioc fun τ hτ => ?_
      exact mul_nonneg (K.nonneg τ ⟨hτ.1.le, hτ.2⟩) (hf_ext_nn _)
    have hbk_le : bk ≤ p.β * B_f' := by
      dsimp [bk]; unfold flow
      refine mul_le_mul_of_nonneg_left ?_ p.transmission_pos.le
      have hle : ∫ τ in 0..K.h, K.density τ * f_ext (xk.1, (eulerFun p K f_ext φ_ext n k
          (k * ((1 : ℝ) / n) - τ)).2.1) ≤ ∫ τ in 0..K.h, K.density τ * B_f' := by
        refine intervalIntegral.integral_mono_on K.horizon_pos.le ?_ ?_ fun τ hτ => ?_
        · refine (K.continuousOn.mul ?_).intervalIntegrable_of_Icc K.horizon_pos.le
          refine hf_ext_cont.comp_continuousOn ?_
          exact continuousOn_const.prodMk
            ((continuous_fst.comp continuous_snd).comp
              ((eulerFun_continuous p K f_ext φ_ext hφ_ext_cont n k).comp
                (continuous_const.sub continuous_id))).continuousOn
        · exact (K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc
            K.horizon_pos.le
        · refine mul_le_mul_of_nonneg_left ?_ (K.nonneg τ hτ)
          have hi_τ := hi_prev (k * ((1 : ℝ) / n) - τ) (by linarith [hτ.1])
          by_cases hs_nn : 0 ≤ xk.1
          · exact hB_f_bound xk.1 ⟨hs_nn, hxk_s_le⟩ _ hi_τ
          · rw [hf_ext_def]
            dsimp
            rw [max_eq_right (le_of_not_ge hs_nn), hf.zero_left _ (le_max_right _ _)]
            exact hB_f_nn
      calc ∫ τ in 0..K.h, K.density τ * f_ext (xk.1, (eulerFun p K f_ext φ_ext n k
            (k * ((1 : ℝ) / n) - τ)).2.1)
          ≤ ∫ τ in 0..K.h, K.density τ * B_f' := hle
        _ = (∫ τ in 0..K.h, K.density τ) * B_f' := intervalIntegral.integral_mul_const _ _
        _ = B_f' := by rw [K.normalized, one_mul]
    have hsucc_eq : eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n)) =
        xk + ((1 : ℝ) / n) • field p xk bk := by
      have h_le : k * ((1 : ℝ) / n) ≤ ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / n) := by
        push_cast; nlinarith [h_step_pos]
      rw [eulerFun_step_eq p K f_ext φ_ext n k h_le]
      congr 2
      push_cast; ring
    have hi_succ : 0 ≤ (eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n))).2.1 := by
      rw [hsucc_eq]
      dsimp [field]
      nlinarith [mul_nonneg (sub_nonneg.mpr hμcg) hi_k, mul_nonneg h_step_pos.le hbk_nn,
        mul_nonneg h_step_pos.le (mul_nonneg p.relapse_nonneg hr_k)]
    have hr_succ : 0 ≤ (eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n))).2.2 := by
      rw [hsucc_eq]
      dsimp [field]
      nlinarith [mul_nonneg (sub_nonneg.mpr hμδ) hr_k,
        mul_nonneg h_step_pos.le (mul_nonneg p.recovery_pos.le hi_k)]
    have hs_succ : -B_s * ((1 : ℝ) / n) ≤
        (eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n))).1 := by
      rw [hsucc_eq]
      dsimp [field]
      by_cases hs_nn : 0 ≤ xk.1
      · have h_fld : -B_s ≤ p.Λ - p.μ * xk.1 - bk := by
          rw [hB_s_def]; nlinarith [p.recruitment_pos, p.death_pos]
        nlinarith [mul_le_mul_of_nonneg_left h_fld h_step_pos.le]
      · have hbk0 : bk = 0 := by
          dsimp [bk]; unfold flow
          have h0 : ∀ τ ∈ Ioc 0 K.h, K.density τ * f_ext (xk.1,
              (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n) - τ)).2.1) = 0 := fun τ _ => by
            rw [hf_ext_def]
            dsimp
            rw [max_eq_right (le_of_not_ge hs_nn), hf.zero_left _ (le_max_right _ _), mul_zero]
          rw [intervalIntegral.integral_of_le K.horizon_pos.le,
            setIntegral_eq_zero_of_forall_eq_zero h0, mul_zero]
        rw [hbk0, sub_zero]
        have h1 : 0 ≤ 1 - p.μ * (1 / n) := sub_nonneg.mpr hμ_le
        have h_term : (1 - p.μ * (1 / n)) * (-B_s * (1 / n)) ≥ -B_s * (1 / n) := by
          nlinarith [mul_nonneg (mul_nonneg p.death_pos.le h_step_pos.le)
            (mul_nonneg hB_s_pos.le h_step_pos.le)]
        nlinarith [mul_le_mul_of_nonneg_left hs_k h1, mul_pos p.recruitment_pos h_step_pos]
    have hN_succ : (eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n))).1 +
        (eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n))).2.1 +
        (eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n))).2.2 ≤ M₀ := by
      rw [hsucc_eq]
      dsimp [field]
      have hΛ : p.Λ ≤ p.μ * M₀ := by
        have hle : p.Λ / p.μ ≤ M₀ := by rw [hM₀_def]; exact le_max_right _ _
        have h := (div_le_iff₀ p.death_pos).mp hle
        linarith [mul_comm M₀ p.μ]
      have hc : 0 ≤ p.c * xk.2.1 := mul_nonneg p.diseaseDeath_nonneg hi_k
      have h1 : 0 ≤ 1 - p.μ * (1 / n) := sub_nonneg.mpr hμ_le
      nlinarith [mul_le_mul_of_nonneg_left hN_k h1, mul_le_mul_of_nonneg_left hΛ h_step_pos.le,
        mul_nonneg h_step_pos.le hc]
    refine ⟨hi_succ, hr_succ, hs_succ, hN_succ, fun t ht => ?_⟩
    by_cases htk : t ≤ k * ((1 : ℝ) / n)
    · rw [eulerFun_eq_of_le p K f_ext φ_ext n (Nat.le_succ k) htk]
      exact hi_prev t htk
    · have htk' : k * ((1 : ℝ) / n) ≤ t := le_of_not_ge htk
      rw [eulerFun_step_eq p K f_ext φ_ext n k htk']
      set θ := (t - k * ((1 : ℝ) / n)) / ((1 : ℝ) / n)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr htk') h_step_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one h_step_pos).mpr (by push_cast at ht; linarith)
      have heq_i : (xk + (t - k * ((1 : ℝ) / n)) • field p xk bk).2.1 =
          (1 - θ) * xk.2.1 + θ *
            (eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n))).2.1 := by
        rw [hsucc_eq]
        have h_dt : t - k * ((1 : ℝ) / n) = θ * ((1 : ℝ) / n) :=
          (div_mul_cancel₀ _ h_step_pos.ne').symm
        change xk.2.1 + (t - k * (1 / n)) * (field p xk bk).2.1 =
          (1 - θ) * xk.2.1 + θ * (xk.2.1 + (1 / n) * (field p xk bk).2.1)
        rw [h_dt]; ring
      rw [heq_i]
      set i_succ := (eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n))).2.1
      have hi_k_le : xk.2.1 ≤ M₀ + 1 := by linarith
      have hi_succ_le : i_succ ≤ M₀ + 1 := by dsimp [i_succ]; linarith
      have hi_succ' : 0 ≤ i_succ := hi_succ
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hi_k) (mul_nonneg hθ0 hi_succ')
      · calc (1 - θ) * xk.2.1 + θ * i_succ
            ≤ (1 - θ) * (M₀ + 1) + θ * (M₀ + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left hi_k_le (sub_nonneg.mpr hθ1))
                (mul_le_mul_of_nonneg_left hi_succ_le hθ0)
          _ = M₀ + 1 := by ring
          _ ≤ M_i := by rw [hM_i_def]; exact le_max_left _ _

private lemma eulerFun_lip (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (f_ext : ℝ × ℝ → ℝ) (hf_ext_def : f_ext = fun q => f (max q.1 0, max q.2 0))
    (hf_ext_cont : Continuous f_ext) (hf_ext_nn : ∀ q, 0 ≤ f_ext q)
    (φ_ext : ℝ → State) (hφ_ext_cont : Continuous φ_ext)
    (M₀ : ℝ) (hM₀_pos : 0 < M₀) (M_i : ℝ)
    (B_f' : ℝ) (hB_f_nn : 0 ≤ B_f')
    (hB_f_bound : ∀ s ∈ Icc (0 : ℝ) (M₀ + 1), ∀ i ∈ Icc (0 : ℝ) M_i, f_ext (s, i) ≤ B_f')
    (B_s : ℝ) (N₀ : ℕ) (hN₀ : max (p.μ + p.c + p.γ + 1) (max (p.μ + p.δ + 1) (B_s + 1)) < N₀)
    (hN₀_pos : 0 < N₀)
    (h_bounds : ∀ n ≥ N₀, ∀ k ≤ n,
      0 ≤ (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))).2.1 ∧
      0 ≤ (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))).2.2 ∧
      -B_s * ((1 : ℝ) / n) ≤ (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))).1 ∧
      (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))).1 +
        (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))).2.1 +
        (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))).2.2 ≤ M₀ ∧
      (∀ t ≤ k * ((1 : ℝ) / n), 0 ≤ (eulerFun p K f_ext φ_ext n k t).2.1 ∧
        (eulerFun p K f_ext φ_ext n k t).2.1 ≤ M_i))
    (L_v : ℝ) (hL_v_def : L_v = max (p.Λ + p.μ * (M₀ + 1) + p.β * B_f')
      (max (p.β * B_f' + (p.μ + p.c + p.γ) * (M₀ + 1) + p.δ * (M₀ + 1))
        (p.γ * (M₀ + 1) + (p.μ + p.δ) * (M₀ + 1)))) :
    ∀ n ≥ N₀, ∀ k ≤ n, ∀ s ∈ Icc (0 : ℝ) (k * ((1 : ℝ) / n)),
      ∀ t ∈ Icc (0 : ℝ) (k * ((1 : ℝ) / n)),
      dist (eulerFun p K f_ext φ_ext n k s) (eulerFun p K f_ext φ_ext n k t) ≤ L_v * dist s t := by
  intro n hn k hk
  have h_step_pos : (0 : ℝ) < 1 / n := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hN₀_pos hn)
    positivity
  induction k with
  | zero =>
    intro s hs t ht
    have hs0 : s = 0 := le_antisymm (by rw [Nat.cast_zero, zero_mul] at hs; exact hs.2) hs.1
    have ht0 : t = 0 := le_antisymm (by rw [Nat.cast_zero, zero_mul] at ht; exact ht.2) ht.1
    subst hs0; subst ht0
    rw [dist_self, dist_self, mul_zero]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have ih' := ih hk_le
    obtain ⟨hi_k, hr_k, hs_k, hN_k, hi_prev⟩ := h_bounds n hn k hk_le
    set xk := eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))
    set bk := flow p K f_ext (eulerFun p K f_ext φ_ext n k) (k * ((1 : ℝ) / n))
    have hxk_s_le : xk.1 ≤ M₀ + 1 := by linarith
    have hbk_nn : 0 ≤ bk := by
      dsimp [bk]; unfold flow
      refine mul_nonneg p.transmission_pos.le ?_
      rw [intervalIntegral.integral_of_le K.horizon_pos.le]
      exact setIntegral_nonneg measurableSet_Ioc fun τ hτ =>
        mul_nonneg (K.nonneg τ ⟨hτ.1.le, hτ.2⟩) (hf_ext_nn _)
    have hbk_le : bk ≤ p.β * B_f' := by
      dsimp [bk]; unfold flow
      refine mul_le_mul_of_nonneg_left ?_ p.transmission_pos.le
      have hle : ∫ τ in 0..K.h, K.density τ * f_ext (xk.1, (eulerFun p K f_ext φ_ext n k
          (k * ((1 : ℝ) / n) - τ)).2.1) ≤ ∫ τ in 0..K.h, K.density τ * B_f' := by
        refine intervalIntegral.integral_mono_on K.horizon_pos.le ?_ ?_ fun τ hτ => ?_
        · refine (K.continuousOn.mul ?_).intervalIntegrable_of_Icc K.horizon_pos.le
          refine hf_ext_cont.comp_continuousOn ?_
          exact continuousOn_const.prodMk
            ((continuous_fst.comp continuous_snd).comp
              ((eulerFun_continuous p K f_ext φ_ext hφ_ext_cont n k).comp
                (continuous_const.sub continuous_id))).continuousOn
        · exact (K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc
            K.horizon_pos.le
        · refine mul_le_mul_of_nonneg_left ?_ (K.nonneg τ hτ)
          have hi_τ := hi_prev (k * ((1 : ℝ) / n) - τ) (by linarith [hτ.1])
          by_cases hs_nn : 0 ≤ xk.1
          · exact hB_f_bound xk.1 ⟨hs_nn, hxk_s_le⟩ _ hi_τ
          · rw [hf_ext_def]
            dsimp
            rw [max_eq_right (le_of_not_ge hs_nn), hf.zero_left _ (le_max_right _ _)]
            exact hB_f_nn
      calc ∫ τ in 0..K.h, K.density τ * f_ext (xk.1, (eulerFun p K f_ext φ_ext n k
            (k * ((1 : ℝ) / n) - τ)).2.1)
          ≤ ∫ τ in 0..K.h, K.density τ * B_f' := hle
        _ = B_f' := by rw [intervalIntegral.integral_mul_const, K.normalized, one_mul]
    have h_neg1 : -1 ≤ xk.1 := by
      have : B_s * (1 / n) ≤ 1 := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hN₀_pos hn)
        have hn_ge : max (p.μ + p.c + p.γ + 1) (max (p.μ + p.δ + 1) (B_s + 1)) < n :=
          hN₀.trans_le (Nat.cast_le.mpr hn)
        have hBs_n : B_s ≤ n :=
          (le_trans (by linarith) (le_trans (le_max_right (p.μ + p.δ + 1) (B_s + 1))
            (le_max_right _ _))).trans hn_ge.le
        rw [mul_one_div, div_le_one hn_pos]; exact hBs_n
      linarith
    have hv_norm : ‖field p xk bk‖ ≤ L_v := by
      have h1 : |p.Λ - p.μ * xk.1 - bk| ≤ L_v := by
        have h_abs : |p.Λ - p.μ * xk.1 - bk| ≤ p.Λ + p.μ * (M₀ + 1) + p.β * B_f' := by
          rw [abs_le]
          have hs_ge1 : -(M₀ + 1) ≤ xk.1 := by linarith [hM₀_pos]
          constructor <;> nlinarith [p.recruitment_pos, p.death_pos, p.transmission_pos]
        exact h_abs.trans (by rw [hL_v_def]; exact le_max_left _ _)
      have h2 : |bk - (p.μ + p.c + p.γ) * xk.2.1 + p.δ * xk.2.2| ≤ L_v := by
        have h_abs : |bk - (p.μ + p.c + p.γ) * xk.2.1 + p.δ * xk.2.2| ≤
            p.β * B_f' + (p.μ + p.c + p.γ) * (M₀ + 1) + p.δ * (M₀ + 1) := by
          rw [abs_le]
          have hi_le : xk.2.1 ≤ M₀ + 1 := by linarith
          have hr_le : xk.2.2 ≤ M₀ + 1 := by linarith
          constructor <;> nlinarith [p.death_pos, p.diseaseDeath_nonneg, p.recovery_pos,
            p.relapse_nonneg]
        exact h_abs.trans (by rw [hL_v_def]; exact le_trans (le_max_left _ _) (le_max_right _ _))
      have h3 : |p.γ * xk.2.1 - (p.μ + p.δ) * xk.2.2| ≤ L_v := by
        have h_abs : |p.γ * xk.2.1 - (p.μ + p.δ) * xk.2.2| ≤
            p.γ * (M₀ + 1) + (p.μ + p.δ) * (M₀ + 1) := by
          rw [abs_le]
          have hi_le : xk.2.1 ≤ M₀ + 1 := by linarith
          have hr_le : xk.2.2 ≤ M₀ + 1 := by linarith
          constructor <;> nlinarith [p.death_pos, p.recovery_pos, p.relapse_nonneg]
        exact h_abs.trans (by rw [hL_v_def]; exact le_trans (le_max_right _ _) (le_max_right _ _))
      rw [Prod.norm_def, max_le_iff]
      refine ⟨h1, ?_⟩
      rw [Prod.norm_def, max_le_iff]
      exact ⟨h2, h3⟩
    have h_seg : ∀ a b : ℝ, k * ((1 : ℝ) / n) ≤ a → k * ((1 : ℝ) / n) ≤ b →
        dist (eulerFun p K f_ext φ_ext n (k + 1) a) (eulerFun p K f_ext φ_ext n (k + 1) b) ≤
          L_v * dist a b := by
      intro a b ha hb
      rw [eulerFun_step_eq p K f_ext φ_ext n k ha, eulerFun_step_eq p K f_ext φ_ext n k hb,
        dist_eq_norm]
      have hdiff : xk + (a - k * (1 / n)) • field p xk bk -
          (xk + (b - k * (1 / n)) • field p xk bk) = (a - b) • field p xk bk := by
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1; ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm L_v]
      exact mul_le_mul_of_nonneg_left hv_norm dist_nonneg
    intro s hs t ht
    by_cases hs_le : s ≤ k * ((1 : ℝ) / n) <;> by_cases ht_le : t ≤ k * ((1 : ℝ) / n)
    · rw [eulerFun_eq_of_le p K f_ext φ_ext n (Nat.le_succ k) hs_le,
        eulerFun_eq_of_le p K f_ext φ_ext n (Nat.le_succ k) ht_le]
      exact ih' s ⟨hs.1, hs_le⟩ t ⟨ht.1, ht_le⟩
    · have ht_ge : k * ((1 : ℝ) / n) ≤ t := le_of_not_ge ht_le
      have hmid : k * ((1 : ℝ) / n) ∈ Icc (0 : ℝ) (k * ((1 : ℝ) / n)) :=
        ⟨mul_nonneg (Nat.cast_nonneg k) h_step_pos.le, le_rfl⟩
      calc dist (eulerFun p K f_ext φ_ext n (k + 1) s) (eulerFun p K f_ext φ_ext n (k + 1) t)
          ≤ dist (eulerFun p K f_ext φ_ext n (k + 1) s)
              (eulerFun p K f_ext φ_ext n (k + 1) (k * (1 / n))) +
            dist (eulerFun p K f_ext φ_ext n (k + 1) (k * (1 / n)))
              (eulerFun p K f_ext φ_ext n (k + 1) t) := dist_triangle _ _ _
        _ ≤ L_v * dist s ((k : ℝ) * (1 / n)) + L_v * dist ((k : ℝ) * (1 / n)) t := by
            refine add_le_add ?_ (h_seg _ _ le_rfl ht_ge)
            rw [eulerFun_eq_of_le p K f_ext φ_ext n (Nat.le_succ k) hs_le,
              eulerFun_eq_of_le p K f_ext φ_ext n (Nat.le_succ k) le_rfl]
            exact ih' s ⟨hs.1, hs_le⟩ (k * (1 / n)) hmid
        _ = L_v * dist s t := by
            rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq,
              abs_of_nonpos (sub_nonpos.mpr hs_le), abs_of_nonpos (sub_nonpos.mpr ht_ge),
              abs_of_nonpos (sub_nonpos.mpr (hs_le.trans ht_ge))]
            ring
    · have hs_ge : k * ((1 : ℝ) / n) ≤ s := le_of_not_ge hs_le
      have hmid : k * ((1 : ℝ) / n) ∈ Icc (0 : ℝ) (k * ((1 : ℝ) / n)) :=
        ⟨mul_nonneg (Nat.cast_nonneg k) h_step_pos.le, le_rfl⟩
      calc dist (eulerFun p K f_ext φ_ext n (k + 1) s) (eulerFun p K f_ext φ_ext n (k + 1) t)
          ≤ dist (eulerFun p K f_ext φ_ext n (k + 1) s)
              (eulerFun p K f_ext φ_ext n (k + 1) (k * (1 / n))) +
            dist (eulerFun p K f_ext φ_ext n (k + 1) (k * (1 / n)))
              (eulerFun p K f_ext φ_ext n (k + 1) t) := dist_triangle _ _ _
        _ ≤ L_v * dist s ((k : ℝ) * (1 / n)) + L_v * dist ((k : ℝ) * (1 / n)) t := by
            refine add_le_add (h_seg _ _ hs_ge le_rfl) ?_
            rw [eulerFun_eq_of_le p K f_ext φ_ext n (Nat.le_succ k) le_rfl,
              eulerFun_eq_of_le p K f_ext φ_ext n (Nat.le_succ k) ht_le]
            exact ih' (k * (1 / n)) hmid t ⟨ht.1, ht_le⟩
        _ = L_v * dist s t := by
            rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq,
              abs_of_nonneg (sub_nonneg.mpr hs_ge), abs_of_nonneg (sub_nonneg.mpr ht_le),
              abs_of_nonneg (sub_nonneg.mpr (ht_le.trans hs_ge))]
            ring
    · exact h_seg s t (le_of_not_ge hs_le) (le_of_not_ge ht_le)

private lemma exists_on_unit (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (φ : ℝ → State) (hcont : ContinuousOn φ (Icc (-K.h) 0)) (hφ : AdmissibleHistory K φ) :
    ∃ x : ℝ → State, EqOn x φ (Icc (-K.h) 0) ∧ ContinuousOn x (Icc (-K.h) 1) ∧
      (∀ t ∈ Icc (-K.h) 1, 0 ≤ (x t).1 ∧ 0 ≤ (x t).2.1 ∧ 0 ≤ (x t).2.2) ∧
      (∀ t ∈ Icc 0 1, HasDerivWithinAt x (field p (x t) (flow p K f x t)) (Icc 0 1) t) := by
  let f_ext : ℝ × ℝ → ℝ := fun q => f (max q.1 0, max q.2 0)
  have hf_ext_cont : Continuous f_ext := by
    refine hf.continuousOn.comp_continuous
      ((continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const)) ?_
    intro q
    exact ⟨le_max_right _ _, le_max_right _ _⟩
  have hf_ext_nn : ∀ q, 0 ≤ f_ext q := fun q => hf.nonneg _ (le_max_right _ _) _ (le_max_right _ _)
  let φ_ext : ℝ → State := fun t => φ (max (-K.h) (min 0 t))
  have hφ_ext_cont : Continuous φ_ext := by
    refine hcont.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) fun t => ?_
    exact ⟨le_max_left _ _, max_le (neg_nonpos.mpr K.horizon_pos.le) (min_le_left _ _)⟩
  have hφ_ext_eq : ∀ t ≤ 0, φ_ext t ∈ φ '' Icc (-K.h) 0 := by
    intro t _
    refine ⟨max (-K.h) (min 0 t), ⟨le_max_left _ _,
      max_le (neg_nonpos.mpr K.horizon_pos.le) (min_le_left _ _)⟩, rfl⟩
  have hφ_ext_on : EqOn φ_ext φ (Icc (-K.h) 0) := by
    intro t ht
    dsimp [φ_ext]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hφ_bdd : ∃ M_φ : ℝ, 0 ≤ M_φ ∧ ∀ t ≤ 0, (φ_ext t).2.1 ≤ M_φ := by
    have hcomp : IsCompact ((fun y : State => y.2.1) '' (φ '' Icc (-K.h) 0)) :=
      (isCompact_Icc.image_of_continuousOn hcont).image (continuous_fst.comp continuous_snd)
    obtain ⟨M_φ, hM_φ⟩ := hcomp.bddAbove
    refine ⟨max M_φ 0, le_max_right _ _, fun t ht => ?_⟩
    exact (hM_φ (mem_image_of_mem _ (hφ_ext_eq t ht))).trans (le_max_left _ _)
  obtain ⟨M_φ, _, hM_φ⟩ := hφ_bdd
  let M₀ : ℝ := max ((φ 0).1 + (φ 0).2.1 + (φ 0).2.2) (p.Λ / p.μ)
  have hM₀_pos : 0 < M₀ :=
    lt_of_lt_of_le (div_pos p.recruitment_pos p.death_pos) (le_max_right _ _)
  let M_i : ℝ := max (M₀ + 1) M_φ
  have hbox_comp : IsCompact (Icc (0 : ℝ) (M₀ + 1) ×ˢ Icc (0 : ℝ) M_i) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨B_f, hB_f⟩ := (hbox_comp.image hf_ext_cont).bddAbove
  let B_f' : ℝ := max B_f 0
  have hB_f_nn : 0 ≤ B_f' := le_max_right _ _
  have hB_f_bound : ∀ s ∈ Icc (0 : ℝ) (M₀ + 1), ∀ i ∈ Icc (0 : ℝ) M_i, f_ext (s, i) ≤ B_f' := by
    intro s hs i hi
    exact (hB_f ⟨(s, i), ⟨hs, hi⟩, rfl⟩).trans (le_max_left _ _)
  let B_s : ℝ := p.Λ + p.μ * (M₀ + 1) + p.β * B_f'
  have hB_s_pos : 0 < B_s := by
    linarith [p.recruitment_pos, mul_pos p.death_pos (by linarith : 0 < M₀ + 1),
      mul_nonneg p.transmission_pos.le hB_f_nn]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (p.μ + p.c + p.γ + 1) (max (p.μ + p.δ + 1) (B_s + 1)))
  have hN₀_pos : 0 < N₀ := by
    have h1 : (1 : ℝ) < N₀ := by
      have h2 : (1 : ℝ) < p.μ + p.c + p.γ + 1 := by
        linarith [p.death_pos, p.diseaseDeath_nonneg, p.recovery_pos]
      exact h2.trans (lt_of_le_of_lt (le_max_left _ _) hN₀)
    exact Nat.cast_pos.mp (by linarith : (0 : ℝ) < N₀)
  have h_bounds := eulerFun_bounds p K f hf φ hφ f_ext rfl hf_ext_cont hf_ext_nn φ_ext hφ_ext_cont
    hφ_ext_eq hφ_ext_on M_φ hM_φ M₀ rfl M_i rfl B_f' hB_f_nn hB_f_bound B_s rfl hB_s_pos N₀ hN₀
    hN₀_pos
  let M_φ_norm : ℝ := sSup ((fun y : State => ‖y‖) '' (φ '' Icc (-K.h) 0))
  let L_v : ℝ := max (p.Λ + p.μ * (M₀ + 1) + p.β * B_f')
    (max (p.β * B_f' + (p.μ + p.c + p.γ) * (M₀ + 1) + p.δ * (M₀ + 1))
      (p.γ * (M₀ + 1) + (p.μ + p.δ) * (M₀ + 1)))
  have hL_v_pos : 0 < L_v := lt_of_lt_of_le hB_s_pos (le_max_left _ _)
  have h_lip_euler := eulerFun_lip p K f hf f_ext rfl hf_ext_cont hf_ext_nn φ_ext hφ_ext_cont
    M₀ hM₀_pos M_i B_f' hB_f_nn hB_f_bound B_s N₀ hN₀ hN₀_pos h_bounds L_v rfl
  have hM_φ_norm_bdd : ∀ t ∈ Icc (-K.h) 0, ‖φ t‖ ≤ M_φ_norm := by
    intro t ht
    have hcomp : IsCompact ((fun y : State => ‖y‖) '' (φ '' Icc (-K.h) 0)) :=
      (isCompact_Icc.image_of_continuousOn hcont).image continuous_norm
    exact le_csSup hcomp.bddAbove ⟨φ t, ⟨t, ht, rfl⟩, rfl⟩
  let x_seq : ℕ → ℝ → State := fun m => eulerFun p K f_ext φ_ext (m + N₀) (m + N₀)
  have hx_seq_cont : ∀ m, Continuous (x_seq m) :=
    fun m => eulerFun_continuous p K f_ext φ_ext hφ_ext_cont (m + N₀) (m + N₀)
  have hx_seq_on_hist : ∀ m, EqOn (x_seq m) φ (Icc (-K.h) 0) := by
    intro m t ht
    dsimp [x_seq]
    rw [eulerFun_eq_of_le p K f_ext φ_ext (m + N₀) (Nat.zero_le _) (by simpa using ht.2)]
    exact hφ_ext_on ht
  have hx_seq_lip : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (x_seq m s) (x_seq m t) ≤ L_v * dist s t := by
    intro m s hs t ht
    have hn_pos : (0 : ℝ) < (m + N₀ : ℕ) := Nat.cast_pos.mpr (by omega)
    have h1 : ((m + N₀ : ℕ) : ℝ) * ((1 : ℝ) / (m + N₀ : ℕ)) = 1 := by
      field_simp [hn_pos.ne']
    rw [← h1] at hs ht
    exact h_lip_euler (m + N₀) (Nat.le_add_left _ _) (m + N₀) le_rfl s hs t ht
  let S_int : Set ℝ := Icc (-K.h) 1
  have hS_comp : IsCompact S_int := isCompact_Icc
  let BF : ℕ → BoundedContinuousFunction S_int State := fun m =>
    BoundedContinuousFunction.mkOfCompact ⟨fun t => x_seq m t.1,
      (hx_seq_cont m).continuousOn.domRestrict⟩
  have hmemS : ∀ f ∈ Set.range BF, ∀ s : S_int,
      f s ∈ Metric.closedBall (0 : State) (max M_φ_norm (‖φ 0‖ + L_v)) := by
    rintro _ ⟨m, rfl⟩ ⟨t, ht⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖x_seq m t‖ ≤ _
    by_cases ht0 : t ≤ 0
    · rw [hx_seq_on_hist m ⟨ht.1, ht0⟩]
      exact (hM_φ_norm_bdd t ⟨ht.1, ht0⟩).trans (le_max_left _ _)
    · have ht0' : 0 ≤ t := le_of_not_ge ht0
      have h0 : x_seq m 0 = φ 0 := hx_seq_on_hist m ⟨neg_nonpos.mpr K.horizon_pos.le, le_rfl⟩
      have hd := hx_seq_lip m t ⟨ht0', ht.2⟩ 0 ⟨le_rfl, zero_le_one⟩
      rw [h0, dist_eq_norm] at hd
      have hnorm : ‖x_seq m t‖ ≤ ‖φ 0‖ + L_v * dist t 0 := by
        linarith [norm_le_norm_sub_add (x_seq m t) (φ 0)]
      have hdist : dist t 0 ≤ 1 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0']
        exact ht.2
      have h_mul : L_v * dist t 0 ≤ L_v := by
        simpa using mul_le_mul_of_nonneg_left hdist hL_v_pos.le
      exact le_trans (by linarith) (le_max_right M_φ_norm (‖φ 0‖ + L_v))
  have hequi : Equicontinuous (fun (f : Set.range BF) => (f : S_int → State)) := by
    intro ⟨s, hs⟩
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hφ_uc : UniformContinuousOn φ (Icc (-K.h) 0) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff] at hφ_uc
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hφ_uc (ε / 2) (half_pos hε)
    refine ⟨min δ₁ (ε / (2 * L_v)), lt_min hδ₁_pos (by positivity), ?_⟩
    rintro ⟨t, ht⟩ hst ⟨_, ⟨m, rfl⟩⟩
    rw [dist_comm] at hst
    change dist (x_seq m s) (x_seq m t) < ε
    have hst' : dist s t < min δ₁ (ε / (2 * L_v)) := hst
    by_cases hs0 : s ≤ 0 <;> by_cases ht0 : t ≤ 0
    · rw [hx_seq_on_hist m ⟨hs.1, hs0⟩, hx_seq_on_hist m ⟨ht.1, ht0⟩]
      exact (hδ₁ s ⟨hs.1, hs0⟩ t ⟨ht.1, ht0⟩ (hst'.trans_le (min_le_left _ _))).trans
        (half_lt_self hε)
    · have ht0' : 0 ≤ t := le_of_not_ge ht0
      have hs_dist : dist s 0 ≤ dist s t := by
        rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonpos hs0,
          abs_of_nonpos (sub_nonpos.mpr (hs0.trans ht0'))]
        linarith
      have ht_dist : dist 0 t ≤ dist s t := by
        rw [Real.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht0',
          abs_of_nonpos (sub_nonpos.mpr (hs0.trans ht0'))]
        linarith
      have h1 : dist (x_seq m s) (φ 0) < ε / 2 := by
        rw [hx_seq_on_hist m ⟨hs.1, hs0⟩]
        exact hδ₁ s ⟨hs.1, hs0⟩ 0 ⟨neg_nonpos.mpr K.horizon_pos.le, le_rfl⟩
          (hs_dist.trans_lt (hst'.trans_le (min_le_left _ _)))
      have h2 : dist (φ 0) (x_seq m t) < ε / 2 := by
        rw [← hx_seq_on_hist m ⟨neg_nonpos.mpr K.horizon_pos.le, le_rfl⟩]
        calc dist (x_seq m 0) (x_seq m t) ≤ L_v * dist 0 t :=
              hx_seq_lip m 0 ⟨le_rfl, zero_le_one⟩ t ⟨ht0', ht.2⟩
          _ ≤ L_v * dist s t := mul_le_mul_of_nonneg_left ht_dist hL_v_pos.le
          _ < L_v * (ε / (2 * L_v)) :=
              mul_lt_mul_of_pos_left (hst'.trans_le (min_le_right _ _)) hL_v_pos
          _ = ε / 2 := by field_simp [hL_v_pos.ne']
      exact (dist_triangle _ _ _).trans_lt (by linarith)
    · have hs0' : 0 ≤ s := le_of_not_ge hs0
      have hs_dist : dist s 0 ≤ dist s t := by
        rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hs0',
          abs_of_nonneg (sub_nonneg.mpr (ht0.trans hs0'))]
        linarith
      have ht_dist : dist 0 t ≤ dist s t := by
        rw [Real.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonpos ht0,
          abs_of_nonneg (sub_nonneg.mpr (ht0.trans hs0'))]
        linarith
      have h1 : dist (x_seq m s) (φ 0) < ε / 2 := by
        rw [← hx_seq_on_hist m ⟨neg_nonpos.mpr K.horizon_pos.le, le_rfl⟩]
        calc dist (x_seq m s) (x_seq m 0) ≤ L_v * dist s 0 :=
              hx_seq_lip m s ⟨hs0', hs.2⟩ 0 ⟨le_rfl, zero_le_one⟩
          _ ≤ L_v * dist s t := mul_le_mul_of_nonneg_left hs_dist hL_v_pos.le
          _ < L_v * (ε / (2 * L_v)) :=
              mul_lt_mul_of_pos_left (hst'.trans_le (min_le_right _ _)) hL_v_pos
          _ = ε / 2 := by field_simp [hL_v_pos.ne']
      have h2 : dist (φ 0) (x_seq m t) < ε / 2 := by
        rw [hx_seq_on_hist m ⟨ht.1, ht0⟩]
        exact hδ₁ 0 ⟨neg_nonpos.mpr K.horizon_pos.le, le_rfl⟩ t ⟨ht.1, ht0⟩
          (ht_dist.trans_lt (hst'.trans_le (min_le_left _ _)))
      exact (dist_triangle _ _ _).trans_lt (by linarith)
    · have hs0' : 0 ≤ s := le_of_not_ge hs0
      have ht0' : 0 ≤ t := le_of_not_ge ht0
      calc dist (x_seq m s) (x_seq m t) ≤ L_v * dist s t :=
            hx_seq_lip m s ⟨hs0', hs.2⟩ t ⟨ht0', ht.2⟩
        _ < L_v * (ε / (2 * L_v)) :=
            mul_lt_mul_of_pos_left (hst'.trans_le (min_le_right _ _)) hL_v_pos
        _ = ε / 2 := by field_simp [hL_v_pos.ne']
        _ < ε := half_lt_self hε
  have hClos : IsCompact (closure (Set.range BF)) :=
    BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : State) (max M_φ_norm (‖φ 0‖ + L_v)))
      (isCompact_closedBall _ _) (Set.range BF) (fun f x hf => hmemS f hf x) hequi
  obtain ⟨z, -, σ, hσ_mono, hσ_lim⟩ :=
    hClos.tendsto_subseq (fun m => subset_closure (Set.mem_range_self m))
  have hunif : TendstoUniformly (fun m => (BF (σ m) : S_int → State)) (⇑z) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hσ_lim
  have hle_int : -K.h ≤ 1 := by linarith [K.horizon_pos]
  let x : ℝ → State := fun t => z (Set.projIcc (-K.h) 1 hle_int t)
  have hx_cont : Continuous x := z.continuous.comp continuous_projIcc
  have hx_on_hist : EqOn x φ (Icc (-K.h) 0) := by
    intro t ht
    have htS : t ∈ S_int := ⟨ht.1, ht.2.trans zero_le_one⟩
    have hpt := hunif.tendsto_at ⟨t, htS⟩
    have hconst : ∀ m, (BF (σ m) : S_int → State) ⟨t, htS⟩ = φ t := fun m => hx_seq_on_hist (σ m) ht
    have heq : z ⟨t, htS⟩ = φ t := tendsto_nhds_unique hpt (by simp [hconst])
    dsimp [x]
    rw [Set.projIcc_of_mem hle_int htS, heq]
  have hx_nn : ∀ t ∈ Icc (-K.h) 1, 0 ≤ (x t).1 ∧ 0 ≤ (x t).2.1 ∧ 0 ≤ (x t).2.2 := by
    intro t ht
    have hpt := hunif.tendsto_at ⟨t, ht⟩
    have hxt : x t = z ⟨t, ht⟩ := by dsimp [x]; rw [Set.projIcc_of_mem hle_int ht]
    rw [hxt]
    have hpt_s : Tendsto (fun m => (x_seq (σ m) t).1) atTop (𝓝 (z ⟨t, ht⟩).1) :=
      continuous_fst.continuousAt.tendsto.comp hpt
    have hpt_i : Tendsto (fun m => (x_seq (σ m) t).2.1) atTop (𝓝 (z ⟨t, ht⟩).2.1) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hpt
    have hpt_r : Tendsto (fun m => (x_seq (σ m) t).2.2) atTop (𝓝 (z ⟨t, ht⟩).2.2) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hpt
    have h_step_nn : ∀ m (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        -B_s * ((1 : ℝ) / (m + N₀ : ℕ)) ≤ (x_seq m t).1 ∧
        0 ≤ (x_seq m t).2.1 ∧ 0 ≤ (x_seq m t).2.2 := by
      intro m t ht
      set n := m + N₀
      have hn : N₀ ≤ n := Nat.le_add_left _ _
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hN₀_pos hn)
      have h_step_pos : (0 : ℝ) < 1 / n := by positivity
      let k := min (Nat.floor (t * n)) (n - 1)
      have hk_lt : k < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (lt_of_lt_of_le hN₀_pos
        hn) one_pos)
      have hk_le : k * ((1 : ℝ) / n) ≤ t := by
        have hfl : (Nat.floor (t * n) : ℝ) ≤ t * n := Nat.floor_le (mul_nonneg ht.1 hn_pos.le)
        have h1 : (k : ℝ) ≤ Nat.floor (t * n) := Nat.cast_le.mpr (min_le_left _ _)
        calc (k : ℝ) * (1 / n) ≤ (Nat.floor (t * n) : ℝ) * (1 / n) :=
              mul_le_mul_of_nonneg_right h1 h_step_pos.le
          _ ≤ (t * n) * (1 / n) := mul_le_mul_of_nonneg_right hfl h_step_pos.le
          _ = t := by field_simp [hn_pos.ne']
      have hk_succ_ge : t ≤ ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / n) := by
        by_cases hfl : Nat.floor (t * n) ≤ n - 1
        · have hk_eq : k = Nat.floor (t * n) := min_eq_left hfl
          rw [hk_eq]
          have hlt : t * n < (Nat.floor (t * n) : ℝ) + 1 := by
            exact_mod_cast Nat.lt_succ_floor (t * n)
          have h2 : t ≤ ((Nat.floor (t * n) : ℝ) + 1) * (1 / n) := by
            rw [← div_eq_mul_one_div, le_div_iff₀ hn_pos]; linarith
          simpa [Nat.cast_add, Nat.cast_one] using h2
        · have hk_eq : k = n - 1 := min_eq_right (le_of_not_ge hfl)
          rw [hk_eq, Nat.sub_add_cancel (lt_of_lt_of_le hN₀_pos hn)]
          have h1 : (n : ℝ) * (1 / n) = 1 := by field_simp [hn_pos.ne']
          rw [h1]; exact ht.2
      have h_eq : x_seq m t = eulerFun p K f_ext φ_ext n (k + 1) t := by
        dsimp [x_seq]
        exact eulerFun_eq_of_le p K f_ext φ_ext n (Nat.succ_le_of_lt hk_lt) hk_succ_ge
      rw [h_eq, eulerFun_step_eq p K f_ext φ_ext n k hk_le]
      obtain ⟨hi_k, hr_k, hs_k, _, _⟩ := h_bounds n hn k hk_lt.le
      obtain ⟨hi_s, hr_s, hs_s, _, _⟩ := h_bounds n hn (k + 1) (Nat.succ_le_of_lt hk_lt)
      have hsucc_eq : eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n)) =
          eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n)) +
            ((1 : ℝ) / n) • field p (eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n)))
              (flow p K f_ext (eulerFun p K f_ext φ_ext n k) (k * ((1 : ℝ) / n))) := by
        have hle : k * ((1 : ℝ) / n) ≤ ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / n) := by
          push_cast; nlinarith [h_step_pos]
        rw [eulerFun_step_eq p K f_ext φ_ext n k hle]
        congr 2; push_cast; ring
      set θ := (t - k * ((1 : ℝ) / n)) / ((1 : ℝ) / n)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hk_le) h_step_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one h_step_pos).mpr (by push_cast at hk_succ_ge; linarith)
      have h_dt : t - k * ((1 : ℝ) / n) = θ * ((1 : ℝ) / n) :=
        (div_mul_cancel₀ _ h_step_pos.ne').symm
      set xk' := eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))
      set vk' := field p xk' (flow p K f_ext (eulerFun p K f_ext φ_ext n k) (k * ((1 : ℝ) / n)))
      have hcomb : xk' + (t - k * ((1 : ℝ) / n)) • vk' =
          (1 - θ) • xk' + θ • eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n)) := by
        rw [hsucc_eq, h_dt]
        ext <;> simp [smul_eq_mul] <;> ring
      rw [hcomb]
      refine ⟨?_, ?_, ?_⟩
      · change -B_s * (1 / n) ≤ (1 - θ) * xk'.1 + θ *
            (eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n))).1
        exact le_trans (by nlinarith : -B_s * (1 / n) ≤
            (1 - θ) * (-B_s * (1 / n)) + θ * (-B_s * (1 / n)))
          (add_le_add (mul_le_mul_of_nonneg_left hs_k (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left hs_s hθ0))
      · change 0 ≤ (1 - θ) * xk'.2.1 + θ *
            (eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n))).2.1
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hi_k) (mul_nonneg hθ0 hi_s)
      · change 0 ≤ (1 - θ) * xk'.2.2 + θ *
            (eulerFun p K f_ext φ_ext n (k + 1) ((k + 1 : ℕ) * ((1 : ℝ) / n))).2.2
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hr_k) (mul_nonneg hθ0 hr_s)
    by_cases ht0 : t ≤ 0
    · have hx_eq : z ⟨t, ht⟩ = φ t := by
        have := hx_on_hist ⟨ht.1, ht0⟩
        simpa [x, Set.projIcc_of_mem hle_int ht] using this
      rw [hx_eq]
      exact hφ.1 t ⟨ht.1, ht0⟩
    · have ht0' : 0 ≤ t := le_of_not_ge ht0
      have h_s_lim : Tendsto (fun m => -B_s * ((1 : ℝ) / (σ m + N₀ : ℕ))) atTop (𝓝 0) := by
        have h_inv : Tendsto (fun m => (1 : ℝ) / (σ m + N₀ : ℕ)) atTop (𝓝 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          exact tendsto_natCast_atTop_atTop.comp
            (tendsto_atTop_mono (fun m => Nat.le_add_right (σ m) N₀) hσ_mono.tendsto_atTop)
        simpa using (tendsto_const_nhds (x := -B_s)).mul h_inv
      refine ⟨?_, ?_, ?_⟩
      · exact le_of_tendsto_of_tendsto h_s_lim hpt_s
          (Eventually.of_forall fun m => (h_step_nn (σ m) t ⟨ht0', ht.2⟩).1)
      · exact ge_of_tendsto hpt_i
          (Eventually.of_forall fun m => (h_step_nn (σ m) t ⟨ht0', ht.2⟩).2.1)
      · exact ge_of_tendsto hpt_r
          (Eventually.of_forall fun m => (h_step_nn (σ m) t ⟨ht0', ht.2⟩).2.2)
  have hx_int : ∀ t ∈ Icc (0 : ℝ) 1,
      x t = φ 0 + ∫ u in (0 : ℝ)..t, field p (x u) (flow p K f x u) := by
    let stepVel : ℕ → ℝ → State := fun m u =>
      let n := m + N₀
      let k := min (Nat.floor (u * (n : ℝ))) (n - 1)
      let xk := x_seq m (k * ((1 : ℝ) / n))
      field p xk (flow p K f_ext (x_seq m) (k * ((1 : ℝ) / n)))
    have h_euler_int : ∀ m, ∀ k ≤ m + N₀, ∀ t ∈ Icc (0 : ℝ) (k * ((1 : ℝ) / (m + N₀ : ℕ))),
        IntervalIntegrable (stepVel m) volume (0 : ℝ) t ∧
        x_seq m t = φ 0 + ∫ u in (0 : ℝ)..t, stepVel m u := by
      intro m k hk t ht
      set n := m + N₀
      have hn : N₀ ≤ n := Nat.le_add_left _ _
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hN₀_pos hn)
      have h_step_pos : (0 : ℝ) < 1 / n := by positivity
      induction k generalizing t with
      | zero =>
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0
        refine ⟨IntervalIntegrable.refl, ?_⟩
        simp [hx_seq_on_hist m ⟨neg_nonpos.mpr K.horizon_pos.le, le_rfl⟩]
      | succ k ih =>
        have hk_le : k ≤ m + N₀ := Nat.le_of_succ_le hk
        by_cases htk : t ≤ k * ((1 : ℝ) / n)
        · exact ih t hk_le ⟨ht.1, htk⟩
        · have htk' : k * ((1 : ℝ) / n) ≤ t := le_of_not_ge htk
          obtain ⟨ih_int, ih_k⟩ := ih ((k : ℝ) * ((1 : ℝ) / (n : ℝ))) hk_le
            ⟨mul_nonneg (Nat.cast_nonneg k) h_step_pos.le, le_rfl⟩
          have h_eq : x_seq m t = eulerFun p K f_ext φ_ext n (k + 1) t := by
            dsimp [x_seq]
            exact eulerFun_eq_of_le p K f_ext φ_ext n hk ht.2
          have h_eq_k : x_seq m (k * ((1 : ℝ) / n)) =
              eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n)) := by
            dsimp [x_seq]
            exact eulerFun_eq_of_le p K f_ext φ_ext n hk_le le_rfl
          have h_flow_eq : flow p K f_ext (x_seq m) (k * ((1 : ℝ) / n)) =
              flow p K f_ext (eulerFun p K f_ext φ_ext n k) (k * ((1 : ℝ) / n)) := by
            unfold flow
            congr 1
            refine intervalIntegral.integral_congr fun τ hτ => ?_
            have hτ0 : 0 ≤ τ := by
              rw [uIcc_of_le K.horizon_pos.le] at hτ
              exact hτ.1
            have h_le_τ : k * ((1 : ℝ) / n) - τ ≤ k * ((1 : ℝ) / n) := by linarith
            rw [h_eq_k]
            dsimp [x_seq]
            rw [eulerFun_eq_of_le p K f_ext φ_ext n hk_le h_le_τ]
          have h_const_on : ∀ u ∈ Ioo (k * ((1 : ℝ) / n)) t,
              stepVel m u = field p (x_seq m (k * ((1 : ℝ) / n)))
                (flow p K f_ext (x_seq m) (k * ((1 : ℝ) / n))) := by
            intro u hu
            have hu_ge : k * ((1 : ℝ) / n) ≤ u := hu.1.le
            have hu_lt : u < ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / n) :=
              hu.2.trans_le (by simpa using ht.2)
            have hk_eq : min (Nat.floor (u * (n : ℝ))) (n - 1) = k := by
              have hfl_ge : k ≤ Nat.floor (u * (n : ℝ)) := by
                have hu_nn : 0 ≤ u * (n : ℝ) :=
                  mul_nonneg (le_trans (mul_nonneg (Nat.cast_nonneg k) h_step_pos.le) hu_ge)
                    hn_pos.le
                rw [Nat.le_floor_iff hu_nn]
                calc (k : ℝ) = k * (1 / n) * n := by field_simp [hn_pos.ne']
                  _ ≤ u * n := mul_le_mul_of_nonneg_right hu_ge hn_pos.le
              have hfl_lt : Nat.floor (u * (n : ℝ)) < k + 1 := by
                have hu_nn : 0 ≤ u * (n : ℝ) :=
                  mul_nonneg (le_trans (mul_nonneg (Nat.cast_nonneg k) h_step_pos.le) hu_ge)
                    hn_pos.le
                rw [Nat.floor_lt hu_nn]
                calc u * n < ((k + 1 : ℕ) : ℝ) * (1 / n) * n :=
                      mul_lt_mul_of_pos_right hu_lt hn_pos
                  _ = (k + 1 : ℕ) := by field_simp [hn_pos.ne']
              have hfl_eq : Nat.floor (u * (n : ℝ)) = k := Nat.eq_of_le_of_lt_succ hfl_ge hfl_lt
              rw [hfl_eq, min_eq_left (Nat.le_sub_one_of_lt hk)]
            dsimp [stepVel]
            rw [hk_eq]
          have h_ae : (fun _ => field p (x_seq m (k * ((1 : ℝ) / n)))
              (flow p K f_ext (x_seq m) (k * ((1 : ℝ) / n)))) =ᵐ[volume.restrict (uIoc (k * ((1 : ℝ)
                / n)) t)]
              stepVel m := by
            rw [EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
              MeasureTheory.ae_iff]
            have hsub : {u | ¬ (u ∈ uIoc (k * ((1 : ℝ) / n)) t →
                field p (x_seq m (k * ((1 : ℝ) / n)))
                  (flow p K f_ext (x_seq m) (k * ((1 : ℝ) / n))) = stepVel m u)} ⊆ {t} := by
              intro u hu
              simp only [mem_ofPred_eq, not_forall] at hu
              obtain ⟨hu2, hu1⟩ := hu
              rw [uIoc_of_le htk'] at hu2
              by_contra hut
              exact hu1 (h_const_on u ⟨hu2.1, lt_of_le_of_ne hu2.2 hut⟩).symm
            exact measure_mono_null hsub (measure_singleton t)
          have h_int_piece_able : IntervalIntegrable (stepVel m) volume (k * ((1 : ℝ) / n)) t :=
            (intervalIntegrable_const (c := field p (x_seq m (k * ((1 : ℝ) / n)))
              (flow p K f_ext (x_seq m) (k * ((1 : ℝ) / n))))).congr_ae h_ae
          have h_int_piece : ∫ u in (k * ((1 : ℝ) / n))..t, stepVel m u =
              (t - k * ((1 : ℝ) / n)) • field p (x_seq m (k * ((1 : ℝ) / n)))
                (flow p K f_ext (x_seq m) (k * ((1 : ℝ) / n))) := by
            rw [← intervalIntegral.integral_congr_ae
                ((ae_restrict_iff' measurableSet_uIoc).mp h_ae),
              intervalIntegral.integral_const]
          refine ⟨ih_int.trans h_int_piece_able, ?_⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals ih_int h_int_piece_able,
            h_int_piece, ← add_assoc, ← ih_k, h_eq, eulerFun_step_eq p K f_ext φ_ext n k htk',
            h_eq_k, h_flow_eq]
    intro t ht
    have h_step_lim : ∀ u ∈ Icc (0 : ℝ) 1,
        Tendsto (fun m => stepVel (σ m) u) atTop (𝓝 (field p (x u) (flow p K f x u))) := by
      intro u hu
      have h_grid : Tendsto (fun m => ((min (Nat.floor (u * ((σ m + N₀ : ℕ) : ℝ)))
          (σ m + N₀ - 1) : ℕ) : ℝ) * ((1 : ℝ) / (σ m + N₀ : ℕ))) atTop (𝓝 u) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
        refine ⟨M, fun m hm => ?_⟩
        set n := σ m + N₀
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hm_le : M ≤ σ m := hm.trans (hσ_mono.id_le m)
        have hn_gt : 1 / ε < n := by
          have : (M : ℝ) ≤ n := Nat.cast_le.mpr (hm_le.trans (Nat.le_add_right _ _))
          linarith
        have h_inv_lt : (1 : ℝ) / n < ε := (div_lt_comm₀ hε hn_pos).mp hn_gt
        let k := min (Nat.floor (u * (n : ℝ))) (n - 1)
        have hk_le : (k : ℝ) * (1 / n) ≤ u := by
          have hfl : (Nat.floor (u * n) : ℝ) ≤ u * n := Nat.floor_le (mul_nonneg hu.1 hn_pos.le)
          have h1 : (k : ℝ) ≤ Nat.floor (u * n) := Nat.cast_le.mpr (min_le_left _ _)
          calc (k : ℝ) * (1 / n) ≤ (Nat.floor (u * n) : ℝ) * (1 / n) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ (u * n) * (1 / n) := mul_le_mul_of_nonneg_right hfl (by positivity)
            _ = u := by field_simp [hn_pos.ne']
        have hu_le : u ≤ (k : ℝ) * (1 / n) + 1 / n := by
          by_cases hfl : Nat.floor (u * n) ≤ n - 1
          · have hk_eq : k = Nat.floor (u * n) := min_eq_left hfl
            rw [hk_eq]
            have hlt : u * n < (Nat.floor (u * n) : ℝ) + 1 := by
              exact_mod_cast Nat.lt_succ_floor (u * n)
            have h2 : u ≤ ((Nat.floor (u * n) : ℝ) + 1) * (1 / n) := by
              rw [← div_eq_mul_one_div, le_div_iff₀ hn_pos]; linarith
            linarith
          · have hk_eq : k = n - 1 := min_eq_right (le_of_not_ge hfl)
            have h1 : ((k : ℝ) + 1) * (1 / n) = 1 := by
              rw [hk_eq, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n)]
              field_simp [hn_pos.ne']
            linarith [hu.2]
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hk_le)]
        linarith
      have h_unif_x : TendstoUniformlyOn (fun m => x_seq (σ m)) x atTop S_int := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        rw [Metric.tendstoUniformly_iff] at hunif
        filter_upwards [hunif ε hε] with m hm t ht
        have h1 := hm ⟨t, ht⟩
        change dist (z ⟨t, ht⟩) (x_seq (σ m) t) < ε at h1
        rwa [show x t = z ⟨t, ht⟩ by dsimp [x]; rw [Set.projIcc_of_mem hle_int ht]]
      let t_m : ℕ → ℝ := fun m =>
        ((min (Nat.floor (u * ((σ m + N₀ : ℕ) : ℝ))) (σ m + N₀ - 1) : ℕ) : ℝ) *
          ((1 : ℝ) / (σ m + N₀ : ℕ))
      have ht_m_mem : ∀ m, t_m m ∈ Icc (0 : ℝ) 1 := by
        intro m
        set n := σ m + N₀
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        let k := min (Nat.floor (u * (n : ℝ))) (n - 1)
        have hk_le : k ≤ n := (min_le_right _ _).trans (Nat.sub_le _ _)
        refine ⟨mul_nonneg (Nat.cast_nonneg k) (by positivity), ?_⟩
        calc (k : ℝ) * (1 / n) ≤ (n : ℝ) * (1 / n) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) (by positivity)
          _ = 1 := by field_simp [hn_pos.ne']
      have hx_grid_lim : Tendsto (fun m => x_seq (σ m) (t_m m)) atTop (𝓝 (x u)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        rw [Metric.tendstoUniformlyOn_iff] at h_unif_x
        have h_cont_lim := (Metric.tendsto_atTop.mp (hx_cont.continuousAt.tendsto.comp h_grid))
          (ε / 2) (half_pos hε)
        obtain ⟨M₁, hM₁⟩ := (h_unif_x (ε / 2) (half_pos hε)).exists_forall_of_atTop
        obtain ⟨M₂, hM₂⟩ := h_cont_lim
        refine ⟨max M₁ M₂, fun m hm => ?_⟩
        have hm1 := hM₁ m (le_of_max_le_left hm) (t_m m)
          ⟨by linarith [K.horizon_pos, (ht_m_mem m).1], (ht_m_mem m).2⟩
        have hm2 := hM₂ m (le_of_max_le_right hm)
        rw [dist_comm] at hm1
        change dist (x (t_m m)) (x u) < ε / 2 at hm2
        exact (dist_triangle _ (x (t_m m)) _).trans_lt (by linarith)
      have h_flow_lim : Tendsto (fun m => flow p K f_ext (x_seq (σ m)) (t_m m)) atTop
          (𝓝 (flow p K f x u)) := by
        have h_eq_f : flow p K f x u = flow p K f_ext x u := by
          unfold flow
          congr 1
          refine intervalIntegral.integral_congr fun τ hτ => ?_
          have hτ' : τ ∈ Icc 0 K.h := uIcc_of_le K.horizon_pos.le ▸ hτ
          have hxu_nn := (hx_nn u ⟨by linarith [K.horizon_pos, hu.1], hu.2⟩).1
          have hxτ_nn := (hx_nn (u - τ) ⟨by linarith [hu.1, hτ'.2], by linarith [hu.2, hτ'.1]⟩).2.1
          dsimp [f_ext]
          rw [max_eq_left hxu_nn, max_eq_left hxτ_nn]
        rw [h_eq_f]
        unfold flow
        refine tendsto_const_nhds.mul ?_
        obtain ⟨B_g, hB_g⟩ := (isCompact_Icc.image_of_continuousOn K.continuousOn).bddAbove
        have h_pt_lim : ∀ τ ∈ Ioc (0 : ℝ) K.h,
            Tendsto (fun m => K.density τ * f_ext ((x_seq (σ m) (t_m m)).1,
              (x_seq (σ m) (t_m m - τ)).2.1)) atTop
              (𝓝 (K.density τ * f_ext ((x u).1, (x (u - τ)).2.1))) := by
          intro τ hτ
          have h_xτ : Tendsto (fun m => x_seq (σ m) (t_m m - τ)) atTop (𝓝 (x (u - τ))) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            rw [Metric.tendstoUniformlyOn_iff] at h_unif_x
            have h_cont_lim := (Metric.tendsto_atTop.mp
              (hx_cont.continuousAt.tendsto.comp (h_grid.sub_const τ))) (ε / 2) (half_pos hε)
            obtain ⟨M₁, hM₁⟩ := (h_unif_x (ε / 2) (half_pos hε)).exists_forall_of_atTop
            obtain ⟨M₂, hM₂⟩ := h_cont_lim
            refine ⟨max M₁ M₂, fun m hm => ?_⟩
            have hm1 := hM₁ m (le_of_max_le_left hm) (t_m m - τ)
              ⟨by linarith [(ht_m_mem m).1, hτ.2], by linarith [(ht_m_mem m).2, hτ.1]⟩
            have hm2 := hM₂ m (le_of_max_le_right hm)
            rw [dist_comm] at hm1
            change dist (x (t_m m - τ)) (x (u - τ)) < ε / 2 at hm2
            exact (dist_triangle _ (x (t_m m - τ)) _).trans_lt (by linarith)
          refine tendsto_const_nhds.mul (hf_ext_cont.continuousAt.tendsto.comp ?_)
          exact (continuous_fst.continuousAt.tendsto.comp hx_grid_lim).prodMk_nhds
            ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp h_xτ)
        have h_meas_m : ∀ m, AEStronglyMeasurable (fun τ => K.density τ *
            f_ext ((x_seq (σ m) (t_m m)).1, (x_seq (σ m) (t_m m - τ)).2.1))
            (volume.restrict (Ioc 0 K.h)) := by
          intro m
          have hcont_τ : ContinuousOn (fun τ => K.density τ *
              f_ext ((x_seq (σ m) (t_m m)).1, (x_seq (σ m) (t_m m - τ)).2.1)) (Icc 0 K.h) := by
            refine K.continuousOn.mul (hf_ext_cont.comp_continuousOn ?_)
            exact continuousOn_const.prodMk ((continuous_fst.comp continuous_snd).comp
              ((hx_seq_cont (σ m)).comp (continuous_const.sub continuous_id))).continuousOn
          exact (hcont_τ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        have h_dom_m : ∀ m, ∀ᵐ τ ∂volume.restrict (Ioc 0 K.h),
            ‖K.density τ * f_ext ((x_seq (σ m) (t_m m)).1,
              (x_seq (σ m) (t_m m - τ)).2.1)‖ ≤ max B_g 0 * B_f' := by
          intro m
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Eventually.of_forall fun τ hτ => ?_
          have hτ' : τ ∈ Icc 0 K.h := ⟨hτ.1.le, hτ.2⟩
          set n := σ m + N₀
          let k := min (Nat.floor (u * (n : ℝ))) (n - 1)
          have hk_lt : k < n := lt_of_le_of_lt (min_le_right _ _)
            (Nat.sub_lt (by omega) one_pos)
          have h_eq_k : x_seq (σ m) (t_m m) = eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n)) := by
            dsimp [x_seq, t_m]
            exact eulerFun_eq_of_le p K f_ext φ_ext n hk_lt.le le_rfl
          have h_eq_τ : x_seq (σ m) (t_m m - τ) =
              eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n) - τ) := by
            dsimp [x_seq, t_m]
            exact eulerFun_eq_of_le p K f_ext φ_ext n hk_lt.le (by linarith [hτ.1])
          obtain ⟨hi_k, hr_k, hs_k, hN_k, hi_prev⟩ := h_bounds n (Nat.le_add_left _ _) k hk_lt.le
          have hxk_le : (x_seq (σ m) (t_m m)).1 ≤ M₀ + 1 := by rw [h_eq_k]; linarith
          have hi_τ := hi_prev (k * ((1 : ℝ) / n) - τ) (by linarith [hτ.1])
          rw [← h_eq_τ] at hi_τ
          have hf_le : f_ext ((x_seq (σ m) (t_m m)).1, (x_seq (σ m) (t_m m - τ)).2.1) ≤ B_f' := by
            by_cases hs_nn : 0 ≤ (x_seq (σ m) (t_m m)).1
            · exact hB_f_bound _ ⟨hs_nn, hxk_le⟩ _ hi_τ
            · dsimp [f_ext]
              rw [max_eq_right (le_of_not_ge hs_nn), hf.zero_left _ (le_max_right _ _)]
              exact hB_f_nn
          have hg_le : K.density τ ≤ max B_g 0 :=
            (hB_g ⟨τ, hτ', rfl⟩).trans (le_max_left _ _)
          have h_prod_nn : 0 ≤ K.density τ * f_ext ((x_seq (σ m) (t_m m)).1,
              (x_seq (σ m) (t_m m - τ)).2.1) :=
            mul_nonneg (K.nonneg τ hτ') (hf_ext_nn _)
          rw [Real.norm_eq_abs, abs_of_nonneg h_prod_nn]
          exact mul_le_mul hg_le hf_le (hf_ext_nn _) (le_max_right _ _)
        simp_rw [intervalIntegral.integral_of_le K.horizon_pos.le]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun _ => max B_g 0 * B_f') h_meas_m (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          h_dom_m ?_
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall h_pt_lim
      have h_fld : Tendsto (fun m => stepVel (σ m) u) atTop
          (𝓝 (field p (x u) (flow p K f x u))) := by
        have h1 : Tendsto (fun m => x_seq (σ m) (t_m m)) atTop (𝓝 (x u)) := hx_grid_lim
        have h2 : Tendsto (fun m => flow p K f_ext (x_seq (σ m)) (t_m m)) atTop
            (𝓝 (flow p K f x u)) := h_flow_lim
        unfold stepVel field
        refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
        · exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul
            (continuous_fst.continuousAt.tendsto.comp h1))).sub h2)
        · exact ((h2.sub (tendsto_const_nhds.mul
            ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp h1))).add
            (tendsto_const_nhds.mul
              ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp h1)))
        · exact ((tendsto_const_nhds.mul
            ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp h1)).sub
            (tendsto_const_nhds.mul
              ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp h1)))
      exact h_fld
    have h_step_norm : ∀ m u, ‖stepVel m u‖ ≤ L_v := by
      intro m u
      set n := m + N₀
      have hn : N₀ ≤ n := Nat.le_add_left _ _
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hN₀_pos hn)
      have h_step_pos : (0 : ℝ) < 1 / n := by positivity
      let k := min (Nat.floor (u * (n : ℝ))) (n - 1)
      have hk_lt : k < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by omega) one_pos)
      have h_eq_k : x_seq m (k * ((1 : ℝ) / n)) =
          eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n)) := by
        dsimp [x_seq]
        exact eulerFun_eq_of_le p K f_ext φ_ext n hk_lt.le le_rfl
      have h_flow_eq : flow p K f_ext (x_seq m) (k * ((1 : ℝ) / n)) =
          flow p K f_ext (eulerFun p K f_ext φ_ext n k) (k * ((1 : ℝ) / n)) := by
        unfold flow
        congr 1
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [uIcc_of_le K.horizon_pos.le] at hτ
        rw [h_eq_k]
        dsimp [x_seq]
        rw [eulerFun_eq_of_le p K f_ext φ_ext n hk_lt.le (by linarith [hτ.1])]
      obtain ⟨hi_k, hr_k, hs_k, hN_k, hi_prev⟩ := h_bounds n hn k hk_lt.le
      set xk := eulerFun p K f_ext φ_ext n k (k * ((1 : ℝ) / n))
      set bk := flow p K f_ext (eulerFun p K f_ext φ_ext n k) (k * ((1 : ℝ) / n))
      have hxk_s_le : xk.1 ≤ M₀ + 1 := by linarith
      have hbk_nn : 0 ≤ bk := by
        dsimp [bk]; unfold flow
        refine mul_nonneg p.transmission_pos.le ?_
        rw [intervalIntegral.integral_of_le K.horizon_pos.le]
        exact setIntegral_nonneg measurableSet_Ioc fun τ hτ =>
          mul_nonneg (K.nonneg τ ⟨hτ.1.le, hτ.2⟩) (hf_ext_nn _)
      have hbk_le : bk ≤ p.β * B_f' := by
        dsimp [bk]; unfold flow
        refine mul_le_mul_of_nonneg_left ?_ p.transmission_pos.le
        have hle : ∫ τ in 0..K.h, K.density τ * f_ext (xk.1, (eulerFun p K f_ext φ_ext n k
            (k * ((1 : ℝ) / n) - τ)).2.1) ≤ ∫ τ in 0..K.h, K.density τ * B_f' := by
          refine intervalIntegral.integral_mono_on K.horizon_pos.le ?_ ?_ fun τ hτ => ?_
          · refine (K.continuousOn.mul ?_).intervalIntegrable_of_Icc K.horizon_pos.le
            refine hf_ext_cont.comp_continuousOn ?_
            exact continuousOn_const.prodMk
              ((continuous_fst.comp continuous_snd).comp
                ((eulerFun_continuous p K f_ext φ_ext hφ_ext_cont n k).comp
                  (continuous_const.sub continuous_id))).continuousOn
          · exact (K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc
              K.horizon_pos.le
          · refine mul_le_mul_of_nonneg_left ?_ (K.nonneg τ hτ)
            have hi_τ := hi_prev (k * ((1 : ℝ) / n) - τ) (by linarith [hτ.1])
            by_cases hs_nn : 0 ≤ xk.1
            · exact hB_f_bound xk.1 ⟨hs_nn, hxk_s_le⟩ _ hi_τ
            · dsimp [f_ext]
              rw [max_eq_right (le_of_not_ge hs_nn), hf.zero_left _ (le_max_right _ _)]
              exact hB_f_nn
        calc ∫ τ in 0..K.h, K.density τ * f_ext (xk.1, (eulerFun p K f_ext φ_ext n k
              (k * ((1 : ℝ) / n) - τ)).2.1)
            ≤ ∫ τ in 0..K.h, K.density τ * B_f' := hle
          _ = B_f' := by rw [intervalIntegral.integral_mul_const, K.normalized, one_mul]
      dsimp [stepVel]
      rw [h_eq_k, h_flow_eq]
      have h_neg1 : -1 ≤ xk.1 := by
        have : B_s * (1 / n) ≤ 1 := by
          have hn_ge : max (p.μ + p.c + p.γ + 1) (max (p.μ + p.δ + 1) (B_s + 1)) < n :=
            hN₀.trans_le (Nat.cast_le.mpr hn)
          have hBs_n : B_s ≤ n :=
            (le_trans (by linarith) (le_trans (le_max_right (p.μ + p.δ + 1) (B_s + 1))
              (le_max_right _ _))).trans hn_ge.le
          rw [mul_one_div, div_le_one hn_pos]; exact hBs_n
        linarith
      have hi_le : xk.2.1 ≤ M₀ + 1 := by linarith
      have hr_le : xk.2.2 ≤ M₀ + 1 := by linarith
      have h1 : |p.Λ - p.μ * xk.1 - bk| ≤ L_v := by
        have h_abs : |p.Λ - p.μ * xk.1 - bk| ≤ p.Λ + p.μ * (M₀ + 1) + p.β * B_f' := by
          rw [abs_le]
          have hs_ge1 : -(M₀ + 1) ≤ xk.1 := by linarith [hM₀_pos]
          have ha : p.μ * xk.1 ≤ p.μ * (M₀ + 1) := mul_le_mul_of_nonneg_left hxk_s_le p.death_pos.le
          have hb : -(p.μ * (M₀ + 1)) ≤ p.μ * xk.1 := by
            linarith [mul_le_mul_of_nonneg_left hs_ge1 p.death_pos.le]
          constructor <;> linarith [p.recruitment_pos]
        exact h_abs.trans (le_max_left _ _)
      have h2 : |bk - (p.μ + p.c + p.γ) * xk.2.1 + p.δ * xk.2.2| ≤ L_v := by
        have h_abs : |bk - (p.μ + p.c + p.γ) * xk.2.1 + p.δ * xk.2.2| ≤
            p.β * B_f' + (p.μ + p.c + p.γ) * (M₀ + 1) + p.δ * (M₀ + 1) := by
          rw [abs_le]
          have hμcg_nn : 0 ≤ p.μ + p.c + p.γ := by
            linarith [p.death_pos, p.diseaseDeath_nonneg, p.recovery_pos]
          have ha : (p.μ + p.c + p.γ) * xk.2.1 ≤ (p.μ + p.c + p.γ) * (M₀ + 1) :=
            mul_le_mul_of_nonneg_left hi_le hμcg_nn
          have hb : 0 ≤ (p.μ + p.c + p.γ) * xk.2.1 := mul_nonneg hμcg_nn hi_k
          have hc : p.δ * xk.2.2 ≤ p.δ * (M₀ + 1) := mul_le_mul_of_nonneg_left hr_le
            p.relapse_nonneg
          have hd : 0 ≤ p.δ * xk.2.2 := mul_nonneg p.relapse_nonneg hr_k
          constructor <;> linarith
        exact h_abs.trans (le_trans (le_max_left _ _) (le_max_right _ _))
      have h3 : |p.γ * xk.2.1 - (p.μ + p.δ) * xk.2.2| ≤ L_v := by
        have h_abs : |p.γ * xk.2.1 - (p.μ + p.δ) * xk.2.2| ≤
            p.γ * (M₀ + 1) + (p.μ + p.δ) * (M₀ + 1) := by
          rw [abs_le]
          have ha : p.γ * xk.2.1 ≤ p.γ * (M₀ + 1) := mul_le_mul_of_nonneg_left hi_le
            p.recovery_pos.le
          have hb : 0 ≤ p.γ * xk.2.1 := mul_nonneg p.recovery_pos.le hi_k
          have hμδ_nn : 0 ≤ p.μ + p.δ := by linarith [p.death_pos, p.relapse_nonneg]
          have hc : (p.μ + p.δ) * xk.2.2 ≤ (p.μ + p.δ) * (M₀ + 1) :=
            mul_le_mul_of_nonneg_left hr_le hμδ_nn
          have hd : 0 ≤ (p.μ + p.δ) * xk.2.2 := mul_nonneg hμδ_nn hr_k
          constructor <;> linarith
        exact h_abs.trans (le_trans (le_max_right _ _) (le_max_right _ _))
      rw [Prod.norm_def, max_le_iff]
      refine ⟨h1, ?_⟩
      rw [Prod.norm_def, max_le_iff]
      exact ⟨h2, h3⟩
    have h_int_lim : Tendsto (fun m => φ 0 + ∫ u in (0 : ℝ)..t, stepVel (σ m) u) atTop
        (𝓝 (φ 0 + ∫ u in (0 : ℝ)..t, field p (x u) (flow p K f x u))) := by
      refine tendsto_const_nhds.add ?_
      simp_rw [intervalIntegral.integral_of_le ht.1]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => L_v)
        (fun m => ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun m => by
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact Eventually.of_forall fun _ _ => h_step_norm (σ m) _) ?_
      · have hn_pos : (0 : ℝ) < (σ m + N₀ : ℕ) := Nat.cast_pos.mpr (by omega)
        have h1 : ((σ m + N₀ : ℕ) : ℝ) * ((1 : ℝ) / (σ m + N₀ : ℕ)) = 1 := by
          field_simp [hn_pos.ne']
        exact ((h_euler_int (σ m) (σ m + N₀) le_rfl t ⟨ht.1, by rw [h1]; exact
          ht.2⟩).1).1.aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun u hu => h_step_lim u ⟨hu.1.le, hu.2.trans ht.2⟩
    have h_seq_lim : Tendsto (fun m => x_seq (σ m) t) atTop (𝓝 (x t)) := by
      have htS : t ∈ S_int := ⟨by linarith [K.horizon_pos, ht.1], ht.2⟩
      have hpt := hunif.tendsto_at ⟨t, htS⟩
      rwa [show z ⟨t, htS⟩ = x t by dsimp [x]; rw [Set.projIcc_of_mem hle_int htS]] at hpt
    have h_eq_m : ∀ m, x_seq (σ m) t = φ 0 + ∫ u in (0 : ℝ)..t, stepVel (σ m) u := by
      intro m
      have hn_pos : (0 : ℝ) < (σ m + N₀ : ℕ) := Nat.cast_pos.mpr (by omega)
      have h1 : ((σ m + N₀ : ℕ) : ℝ) * ((1 : ℝ) / (σ m + N₀ : ℕ)) = 1 := by
        field_simp [hn_pos.ne']
      exact (h_euler_int (σ m) (σ m + N₀) le_rfl t ⟨ht.1, by rw [h1]; exact ht.2⟩).2
    exact tendsto_nhds_unique h_seq_lim (by simpa [h_eq_m] using h_int_lim)
  refine ⟨x, hx_on_hist, hx_cont.continuousOn, hx_nn, fun t ht => ?_⟩
  let F_ext : ℝ → State := fun u => field p (x u) (flow p K f_ext x u)
  have h_F_cont : Continuous F_ext := by
    have h_fl : Continuous (fun u => flow p K f_ext x u) := by
      unfold flow
      refine continuous_const.mul ?_
      let G : ℝ × ℝ → ℝ := fun q => K.density q.2 * f_ext ((x q.1).1, (x (q.1 - q.2)).2.1)
      have hG_cont : ContinuousOn G (univ ×ˢ Icc 0 K.h) := by
        refine (K.continuousOn.comp continuous_snd.continuousOn
          (fun q (hq : q ∈ univ ×ˢ Icc 0 K.h) => hq.2)).mul ?_
        refine hf_ext_cont.comp_continuousOn ?_
        exact ((continuous_fst.comp (hx_cont.comp continuous_fst)).prodMk
          ((continuous_fst.comp continuous_snd).comp
            (hx_cont.comp (continuous_fst.sub continuous_snd)))).continuousOn
      rw [continuous_iff_continuousAt]
      intro u
      have hG_uc : UniformContinuousOn G (Icc (u - 1) (u + 1) ×ˢ Icc 0 K.h) :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
          (hG_cont.mono (Set.prod_mono (subset_univ _) le_rfl))
      rw [Metric.continuousAt_iff]
      intro ε hε
      rw [Metric.uniformContinuousOn_iff] at hG_uc
      obtain ⟨δ, hδ_pos, hδ⟩ := hG_uc (ε / (2 * K.h)) (div_pos hε (mul_pos two_pos K.horizon_pos))
      refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun {v} hv => ?_⟩
      have hv_mem : v ∈ Icc (u - 1) (u + 1) := by
        rw [Real.dist_eq, abs_lt] at hv
        exact ⟨by linarith [hv.1, min_le_right δ 1], by linarith [hv.2, min_le_right δ 1]⟩
      have hu_mem : u ∈ Icc (u - 1) (u + 1) := ⟨by linarith, by linarith⟩
      have hG_int : ∀ w, IntervalIntegrable (fun τ => G (w, τ)) volume 0 K.h := fun w =>
        (hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun τ hτ => ⟨mem_univ _, hτ⟩)).intervalIntegrable_of_Icc K.horizon_pos.le
      rw [Real.dist_eq, show (∫ τ in (0 : ℝ)..K.h, K.density τ * f_ext ((x v).1, (x (v - τ)).2.1)) -
          (∫ τ in (0 : ℝ)..K.h, K.density τ * f_ext ((x u).1, (x (u - τ)).2.1)) =
          ∫ τ in (0 : ℝ)..K.h, G (v, τ) - G (u, τ) from
        (intervalIntegral.integral_sub (hG_int v) (hG_int u)).symm]
      have h_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun τ => G (v, τ) - G (u, τ)) (a := (0 : ℝ))
        (b := K.h) (C := ε / (2 * K.h)) fun τ hτ => by
        rw [uIoc_of_le K.horizon_pos.le] at hτ
        have hτ' : τ ∈ Icc 0 K.h := ⟨hτ.1.le, hτ.2⟩
        have hd_prod : dist (v, τ) (u, τ) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨hv.trans_le (min_le_left _ _), by simpa using hδ_pos⟩
        simpa [Real.dist_eq] using (hδ (v, τ) ⟨hv_mem, hτ'⟩ (u, τ) ⟨hu_mem, hτ'⟩ hd_prod).le
      rw [Real.norm_eq_abs] at h_le
      calc |∫ τ in (0 : ℝ)..K.h, G (v, τ) - G (u, τ)|
          ≤ ε / (2 * K.h) * |K.h - 0| := h_le
        _ = ε / 2 := by
            rw [sub_zero, abs_of_pos K.horizon_pos]
            field_simp [K.horizon_pos.ne']
        _ < ε := half_lt_self hε
    unfold F_ext field
    refine ((continuous_const.sub (continuous_const.mul (continuous_fst.comp hx_cont))).sub
      h_fl).prodMk
      (((h_fl.sub (continuous_const.mul ((continuous_fst.comp continuous_snd).comp hx_cont))).add
        (continuous_const.mul ((continuous_snd.comp continuous_snd).comp hx_cont))).prodMk
        ((continuous_const.mul ((continuous_fst.comp continuous_snd).comp hx_cont)).sub
          (continuous_const.mul ((continuous_snd.comp continuous_snd).comp hx_cont))))
  have h_F_eq : ∀ u ∈ Icc (0 : ℝ) 1, F_ext u = field p (x u) (flow p K f x u) := by
    intro u hu
    dsimp [F_ext]
    congr 1
    unfold flow
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    have hτ' : τ ∈ Icc 0 K.h := uIcc_of_le K.horizon_pos.le ▸ hτ
    have hxu := (hx_nn u ⟨by linarith [K.horizon_pos, hu.1], hu.2⟩).1
    have hxτ := (hx_nn (u - τ) ⟨by linarith [hu.1, hτ'.2], by linarith [hu.2, hτ'.1]⟩).2.1
    dsimp [f_ext]
    rw [max_eq_left hxu, max_eq_left hxτ]
  have hx_int_ext : ∀ u ∈ Icc (0 : ℝ) 1, x u = φ 0 + ∫ v in (0 : ℝ)..u, F_ext v := by
    intro u hu
    rw [hx_int u hu]
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    have hv' : v ∈ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le hu.1] at hv
      exact ⟨hv.1, hv.2.trans hu.2⟩
    exact (h_F_eq v hv').symm
  have h_deriv_at :=
    (intervalIntegral.integral_hasDerivAt_right (h_F_cont.intervalIntegrable 0 t)
      h_F_cont.stronglyMeasurable.stronglyMeasurableAtFilter h_F_cont.continuousAt).const_add (φ 0)
  rw [h_F_eq t ht] at h_deriv_at
  exact h_deriv_at.hasDerivWithinAt.congr (fun u hu => hx_int_ext u hu) (hx_int_ext t ht)

private lemma pos_on_Icc (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (x : ℝ → State) (hcont : ContinuousOn x (Icc (-K.h) 1)) (hφ : AdmissibleHistory K x)
    (hnn : ∀ t ∈ Icc (-K.h) 1, 0 ≤ (x t).1 ∧ 0 ≤ (x t).2.1 ∧ 0 ≤ (x t).2.2)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt x (field p (x t) (flow p K f x t)) (Icc 0 1) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 < (x t).1 ∧ 0 < (x t).2.1 ∧ 0 < (x t).2.2 := by
  have h_deriv_ico : ∀ u ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt x (field p (x u) (flow p K f x u)) (Ici 0) u := by
    intro u hu
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] u := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio 1, Iio_mem_nhds hu.2, fun v hv => ⟨hv.2, hv.1.le⟩⟩
    exact (hderiv u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin hmem
  have hi_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (x t).2.1 := by
    intro t ht
    have hb := le_gronwallBound_of_liminf_deriv_right_le
      (f := fun u => -(x u).2.1) (f' := fun u => -(field p (x u) (flow p K f x u)).2.1)
      (δ := -(x 0).2.1) (K := -(p.μ + p.c + p.γ)) (ε := 0)
      (fun u hu => (((continuous_fst.comp continuous_snd).continuousWithinAt.comp
        ((hcont u ⟨by linarith [K.horizon_pos, hu.1], hu.2⟩).mono
          (Icc_subset_Icc_left (neg_nonpos.mpr K.horizon_pos.le))) (mapsTo_univ _ _))).neg)
      (fun u hu _ hr => by
        have hd := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u
          (h_deriv_ico u hu)
        exact (hd.neg.mono (Ici_subset_Ici.2 hu.1)).liminf_right_slope_le hr)
      le_rfl (fun u hu => by
        have hu_nn := hnn u ⟨by linarith [K.horizon_pos, hu.1], hu.2.le⟩
        have hflow : 0 ≤ flow p K f x u := flow_nonneg hf hu_nn.1 fun τ hτ =>
          (hnn (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2.1
        have hr_nn : 0 ≤ p.δ * (x u).2.2 := mul_nonneg p.relapse_nonneg hu_nn.2.2
        dsimp [field]; linarith) t ht
    rw [gronwallBound_ε0, sub_zero] at hb
    nlinarith [mul_pos hφ.2.2.1 (Real.exp_pos (-(p.μ + p.c + p.γ) * t))]
  have hr_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (x t).2.2 := by
    intro t ht
    have hb := le_gronwallBound_of_liminf_deriv_right_le
      (f := fun u => -(x u).2.2) (f' := fun u => -(field p (x u) (flow p K f x u)).2.2)
      (δ := -(x 0).2.2) (K := -(p.μ + p.δ)) (ε := 0)
      (fun u hu => (((continuous_snd.comp continuous_snd).continuousWithinAt.comp
        ((hcont u ⟨by linarith [K.horizon_pos, hu.1], hu.2⟩).mono
          (Icc_subset_Icc_left (neg_nonpos.mpr K.horizon_pos.le))) (mapsTo_univ _ _))).neg)
      (fun u hu _ hr => by
        have hd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u
          (h_deriv_ico u hu)
        exact (hd.neg.mono (Ici_subset_Ici.2 hu.1)).liminf_right_slope_le hr)
      le_rfl (fun u hu => by
        have hu_nn := hnn u ⟨by linarith [K.horizon_pos, hu.1], hu.2.le⟩
        have hi_nn : 0 ≤ p.γ * (x u).2.1 := mul_nonneg p.recovery_pos.le hu_nn.2.1
        dsimp [field]; linarith) t ht
    rw [gronwallBound_ε0, sub_zero] at hb
    nlinarith [mul_pos hφ.2.2.2 (Real.exp_pos (-(p.μ + p.δ) * t))]
  have hs_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (x t).1 := by
    intro t ht
    by_contra hs_le
    have hs0 : (x t).1 = 0 :=
      le_antisymm (le_of_not_gt hs_le) (hnn t ⟨by linarith [K.horizon_pos, ht.1], ht.2⟩).1
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (fun h => by rw [← h] at hs0; linarith [hφ.2.1])
    have hflow0 : flow p K f x t = 0 := flow_eq_zero_of_s_eq_zero hf hs0 fun τ hτ =>
      (hnn (t - τ) ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩).2.1
    have hs_deriv : HasDerivWithinAt (fun u => (x u).1) p.Λ (Icc 0 1) t :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
        (hderiv t ht)).congr_deriv (by simp [field, hs0, hflow0])
    have hs_iic : HasDerivWithinAt (fun u => (x u).1) p.Λ (Iic t) t := by
      have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Iic t] t := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Ioi 0, Ioi_mem_nhds ht_pos, fun v hv => ⟨hv.1.le, hv.2.trans ht.2⟩⟩
      exact hs_deriv.mono_of_mem_nhdsWithin hmem
    have hlim : Tendsto (fun u => ((x u).1 - (x t).1) / (u - t)) (𝓝[<] t) (𝓝 p.Λ) :=
      ((hasDerivWithinAt_iff_tendsto_slope.mp hs_iic).mono_left
        (nhdsWithin_mono t fun u (hu : u ∈ Iio t) => ⟨hu.le, hu.ne⟩)).congr
        (fun u => by simp [slope_def_field])
    have hIoo : Ioo 0 t ∈ 𝓝[<] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Ioi 0, Ioi_mem_nhds ht_pos, fun u hu => ⟨hu.1, hu.2⟩⟩
    have h1 : ∀ᶠ u in 𝓝[<] t, p.Λ / 2 < ((x u).1 - (x t).1) / (u - t) :=
      hlim (Ioi_mem_nhds (half_lt_self p.recruitment_pos))
    obtain ⟨u, hu_pos, hu_Ioo⟩ := (h1.and hIoo).exists
    have hdiv : 0 < ((x u).1 - (x t).1) / (u - t) := by
      have hp : 0 < p.Λ / 2 := half_pos p.recruitment_pos
      linarith
    have hut : u - t < 0 := sub_neg.mpr hu_Ioo.2
    have hsub : (x u).1 - (x t).1 < 0 := by
      nlinarith [div_mul_cancel₀ ((x u).1 - (x t).1) hut.ne]
    have hu_nn := (hnn u ⟨by linarith [K.horizon_pos, hu_Ioo.1], hu_Ioo.2.le.trans ht.2⟩).1
    linarith [hs0]
  intro t ht
  exact ⟨hs_pos t ht, hi_pos t ht, hr_pos t ht⟩

private structure PartialSol (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (φ : ℝ → State) (N : ℕ) where
  x : ℝ → State
  eq_hist : EqOn x φ (Icc (-K.h) 0)
  cont : ContinuousOn x (Icc (-K.h) N)
  nonneg : ∀ t ∈ Icc (-K.h) (N : ℝ), 0 ≤ (x t).1 ∧ 0 ≤ (x t).2.1 ∧ 0 ≤ (x t).2.2
  pos_end : 0 < (x N).1 ∧ 0 < (x N).2.1 ∧ 0 < (x N).2.2
  deriv : ∀ t ∈ Icc (0 : ℝ) N, HasDerivWithinAt x (field p (x t) (flow p K f x t)) (Icc 0 N) t

private noncomputable def buildPartialSol (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) (φ : ℝ → State) (hcont : ContinuousOn φ (Icc (-K.h) 0))
    (hφ : AdmissibleHistory K φ) : ∀ N : ℕ, PartialSol p K f φ N
  | 0 =>
    { x := φ
      eq_hist := fun _ _ => rfl
      cont := by simpa using hcont
      nonneg := fun t ht => by
        simp only [Nat.cast_zero] at ht
        simpa [Prod.le_def] using hφ.1 t ht
      pos_end := by simpa using hφ.2
      deriv := fun t ht => by
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0
        rw [Nat.cast_zero, Icc_self, hasDerivWithinAt_iff_tendsto_slope]
        simp }
  | N + 1 =>
    let prev := buildPartialSol p K f hf φ hcont hφ N
    let φ_N : ℝ → State := fun θ => prev.x (N + θ)
    have hcont_N : ContinuousOn φ_N (Icc (-K.h) 0) := by
      refine prev.cont.comp (continuous_const.add continuous_id).continuousOn fun θ hθ => ?_
      exact ⟨by linarith [hθ.1, Nat.cast_nonneg (α := ℝ) N], by linarith [hθ.2]⟩
    have hφ_N : AdmissibleHistory K φ_N :=
      ⟨fun θ hθ => prev.nonneg (N + θ)
        ⟨by linarith [hθ.1, Nat.cast_nonneg (α := ℝ) N], by linarith [hθ.2]⟩,
        by simpa [φ_N] using prev.pos_end⟩
    let hex := exists_on_unit p K f hf φ_N hcont_N hφ_N
    let y := Classical.choose hex
    let hy := Classical.choose_spec hex
    let x_next : ℝ → State := fun t => if t ≤ N then prev.x t else y (t - N)
    have hx_le : ∀ t ≤ (N : ℝ), x_next t = prev.x t := fun t ht => by dsimp [x_next]; split_ifs; rfl
    have hx_ge : ∀ t ≥ (N : ℝ), x_next t = y (t - N) := by
      intro t ht
      dsimp [x_next]
      split_ifs with h
      · have heq : t = N := le_antisymm h ht
        subst heq
        rw [sub_self]
        dsimp [y]
        rw [hy.1 ⟨neg_nonpos.mpr K.horizon_pos.le, le_rfl⟩]
        dsimp [φ_N]
        simp
      · rfl
    have hx_cont : ContinuousOn x_next (Icc (-K.h) ((N + 1 : ℕ) : ℝ)) := by
      have h1 : ContinuousOn x_next (Icc (-K.h) N) :=
        prev.cont.congr fun t ht => hx_le t ht.2
      have h2 : ContinuousOn x_next (Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) := by
        refine (hy.2.1.comp (continuous_id.sub continuous_const).continuousOn ?_).congr
          fun t ht => hx_ge t ht.1
        intro t ht
        push_cast at ht
        simp only [Pi.sub_apply, id_eq]
        exact ⟨by linarith [K.horizon_pos, ht.1], by linarith [ht.2]⟩
      have hu : Icc (-K.h) ((N + 1 : ℕ) : ℝ) = Icc (-K.h) N ∪ Icc (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
        (Icc_union_Icc_eq_Icc (by linarith [K.horizon_pos, Nat.cast_nonneg (α := ℝ) N])
          (by push_cast; linarith)).symm
      rw [hu]
      exact ContinuousOn.union_of_isClosed h1 h2 isClosed_Icc isClosed_Icc
    have hx_nn : ∀ t ∈ Icc (-K.h) ((N + 1 : ℕ) : ℝ),
        0 ≤ (x_next t).1 ∧ 0 ≤ (x_next t).2.1 ∧ 0 ≤ (x_next t).2.2 := by
      intro t ht
      by_cases h : t ≤ N
      · rw [hx_le t h]
        exact prev.nonneg t ⟨ht.1, h⟩
      · have hge : (N : ℝ) ≤ t := le_of_not_ge h
        rw [hx_ge t hge]
        push_cast at ht
        exact hy.2.2.1 (t - N) ⟨by linarith [K.horizon_pos], by linarith [ht.2]⟩
    have hφ_y : AdmissibleHistory K y :=
      ⟨fun θ hθ => hy.2.2.1 θ ⟨hθ.1, hθ.2.trans zero_le_one⟩, by
        dsimp [y]
        rw [hy.1 ⟨neg_nonpos.mpr K.horizon_pos.le, le_rfl⟩]
        simpa [φ_N] using prev.pos_end⟩
    have hx_pos1 : 0 < (y 1).1 ∧ 0 < (y 1).2.1 ∧ 0 < (y 1).2.2 :=
      pos_on_Icc p K f hf y hy.2.1 hφ_y hy.2.2.1 hy.2.2.2 1 ⟨zero_le_one, le_rfl⟩
    have h_flow_prev : ∀ t ∈ Icc (0 : ℝ) N, flow p K f x_next t = flow p K f prev.x t := by
      intro t ht
      unfold flow
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτ' : τ ∈ Icc 0 K.h := uIcc_of_le K.horizon_pos.le ▸ hτ
      rw [hx_le t ht.2, hx_le (t - τ) (by linarith [ht.2, hτ'.1])]
    have h_flow_y : ∀ t ∈ Icc (N : ℝ) ((N + 1 : ℕ) : ℝ),
        flow p K f x_next t = flow p K f y (t - N) := by
      intro t ht
      unfold flow
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτ' : τ ∈ Icc 0 K.h := uIcc_of_le K.horizon_pos.le ▸ hτ
      rw [hx_ge t ht.1]
      congr 2
      by_cases hτ_le : N ≤ t - τ
      · rw [hx_ge (t - τ) hτ_le, show t - τ - (N : ℝ) = t - N - τ by ring]
      · have hlt : t - τ ≤ N := le_of_not_ge hτ_le
        rw [hx_le (t - τ) hlt]
        have hmem : t - τ - N ∈ Icc (-K.h) 0 := by
          have : (N : ℝ) ≤ t := ht.1
          exact ⟨by linarith [hτ'.2], by linarith [hlt]⟩
        rw [show t - (N : ℝ) - τ = t - τ - N by ring]
        change ((y (t - ↑N)).1, (prev.x (t - τ)).2.1) =
          ((y (t - ↑N)).1, (Classical.choose hex (t - τ - ↑N)).2.1)
        rw [hy.1 hmem]
        dsimp [φ_N]
        rw [show (N : ℝ) + (t - τ - N) = t - τ by ring]
    { x := x_next
      eq_hist := fun t ht => (hx_le t (ht.2.trans (Nat.cast_nonneg N))).trans (prev.eq_hist ht)
      cont := hx_cont
      nonneg := hx_nn
      pos_end := by
        rw [hx_ge ((N + 1 : ℕ) : ℝ) (by push_cast; linarith)]
        simpa [Nat.cast_add, Nat.cast_one] using hx_pos1
      deriv := fun t ht => by
        have h1 : t ∈ Icc (0 : ℝ) N → HasDerivWithinAt x_next
            (field p (x_next t) (flow p K f x_next t)) (Icc 0 N) t := fun ht1 => by
          have hd := (prev.deriv t ht1).congr (fun u hu => hx_le u hu.2) (hx_le t ht1.2)
          rwa [← h_flow_prev t ht1, ← hx_le t ht1.2] at hd
        have h2 : t ∈ Icc (N : ℝ) ((N + 1 : ℕ) : ℝ) → HasDerivWithinAt x_next
            (field p (x_next t) (flow p K f x_next t)) (Icc N ((N + 1 : ℕ) : ℝ)) t := fun ht2 => by
          have ht2' : t - N ∈ Icc (0 : ℝ) 1 := by
            push_cast at ht2; exact ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
          have hd_y := hy.2.2.2 (t - N) ht2'
          have hd_sub : HasDerivWithinAt (fun u => y (u - N))
              (field p (y (t - N)) (flow p K f y (t - N))) (Icc N ((N + 1 : ℕ) : ℝ)) t := by
            have hd_shift : HasDerivWithinAt (fun u => u - (N : ℝ)) 1
                (Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) t :=
              (hasDerivWithinAt_id t _).sub_const _
            have h_maps : MapsTo (fun u => u - (N : ℝ)) (Icc (N : ℝ) ((N + 1 : ℕ) : ℝ))
                (Icc 0 1) := fun u hu => by
              push_cast at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
            have hcomp := hd_y.scomp t hd_shift h_maps
            rw [one_smul] at hcomp
            push_cast at hcomp ⊢
            exact hcomp
          have hd_c := hd_sub.congr (fun u hu => hx_ge u hu.1) (hx_ge t ht2.1)
          rwa [← h_flow_y t ht2, ← hx_ge t ht2.1] at hd_c
        have hu : Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ) =
            Icc (0 : ℝ) N ∪ Icc (N : ℝ) ((N + 1 : ℕ) : ℝ) := by
          have h_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact (Icc_union_Icc_eq_Icc (Nat.cast_nonneg N) h_le).symm
        rw [hu]
        by_cases hle : t ≤ N
        · by_cases hge : (N : ℝ) ≤ t
          · exact (h1 ⟨ht.1, hle⟩).union (h2 ⟨hge, ht.2⟩)
          · have hmem : Icc (0 : ℝ) N ∈
                𝓝[Icc (0 : ℝ) N ∪ Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)] t := by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Iio N, Iio_mem_nhds (lt_of_not_ge hge), fun u hu => by
                rcases hu.2 with hu1 | hu2
                · exact hu1
                · exact absurd (hu2.1.trans_lt hu.1) (lt_irrefl _)⟩
            exact (h1 ⟨ht.1, hle⟩).mono_of_mem_nhdsWithin hmem
        · have hge : (N : ℝ) ≤ t := le_of_not_ge hle
          have hmem : Icc (N : ℝ) ((N + 1 : ℕ) : ℝ) ∈
              𝓝[Icc (0 : ℝ) N ∪ Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)] t := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Ioi N, Ioi_mem_nhds (lt_of_not_ge hle), fun u hu => by
              rcases hu.2 with hu1 | hu2
              · exact absurd (hu.1.trans_le hu1.2) (lt_irrefl _)
              · exact hu2⟩
          exact (h2 ⟨hge, ht.2⟩).mono_of_mem_nhdsWithin hmem }

private lemma buildPartialSol_eq_of_le (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) (φ : ℝ → State) (hcont : ContinuousOn φ (Icc (-K.h) 0))
    (hφ : AdmissibleHistory K φ) {N M : ℕ} (hNM : N ≤ M) {t : ℝ} (ht : t ≤ N) :
    (buildPartialSol p K f hf φ hcont hφ M).x t =
      (buildPartialSol p K f hf φ hcont hφ N).x t := by
  induction M with
  | zero =>
    obtain rfl : N = 0 := Nat.le_zero.mp hNM
    rfl
  | succ M ih =>
    rcases eq_or_lt_of_le hNM with rfl | hlt
    · rfl
    · have hNM' : N ≤ M := Nat.lt_succ_iff.mp hlt
      have htM : t ≤ M := ht.trans (Nat.cast_le.mpr hNM')
      dsimp [buildPartialSol]
      split_ifs
      exact ih hNM'

end GlobalExistence

/-- Let $f$ be an incidence function (`IsIncidence`: the source's hypotheses (H1)–(H3), $C^1$ on the
open quadrant and continuous on the closed nonnegative quadrant), and let the delay kernel
(`Kernel`) have horizon $h$. Every history $\varphi$ on $[-h, 0]$ that is continuous, componentwise
nonnegative, and strictly positive in all three compartments at $0$ (`AdmissibleHistory`) extends,
for every choice of the model's rates (`Rates`), to a solution for all $t \ge 0$ of the SIRI system
with distributed delay and relapse (`IsSolution`; equation (1) of the source) that agrees with
$\varphi$ on $[-h, 0]$.

Source: Elazzouzi et al. (2019), §§2–3 and the proof of Theorem 1. -/
public theorem global_existence (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (φ : ℝ → State) (hcont : ContinuousOn φ (Icc (-K.h) 0)) (hφ : AdmissibleHistory K φ) :
    ∃ x : ℝ → State, EqOn x φ (Icc (-K.h) 0) ∧ IsSolution p K f x := by
  let X := buildPartialSol p K f hf φ hcont hφ
  let x : ℝ → State := fun t => (X (Nat.ceil (max t 0) + 1)).x t
  have hx_eq : ∀ N : ℕ, ∀ t ≤ (N : ℝ), x t = (X N).x t := by
    intro N t ht
    let M := Nat.ceil (max t 0) + 1
    have htM : t ≤ M := by
      have h1 : t ≤ max t 0 := le_max_left _ _
      have h2 : max t 0 ≤ Nat.ceil (max t 0) := Nat.le_ceil _
      dsimp [M]; push_cast; linarith
    by_cases hNM : N ≤ M
    · exact buildPartialSol_eq_of_le p K f hf φ hcont hφ hNM ht
    · exact (buildPartialSol_eq_of_le p K f hf φ hcont hφ (Nat.le_of_not_ge hNM) htM).symm
  refine ⟨x, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · rw [hx_eq 0 t (by simpa using ht.2)]
    exact (X 0).eq_hist ht
  · intro t ht
    let N := Nat.ceil (max t 0) + 1
    have htN : t < N := by
      have h1 : t ≤ max t 0 := le_max_left _ _
      have h2 : max t 0 ≤ Nat.ceil (max t 0) := Nat.le_ceil _
      dsimp [N]; push_cast; linarith
    have hmem : Icc (-K.h) (N : ℝ) ∈ 𝓝[Ici (-K.h)] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio N, Iio_mem_nhds htN, fun u hu => ⟨hu.2, hu.1.le⟩⟩
    have hcontN : ContinuousWithinAt (X N).x (Ici (-K.h)) t :=
      ((X N).cont t ⟨ht, htN.le⟩).mono_of_mem_nhdsWithin hmem
    refine hcontN.congr_of_eventuallyEq ?_ (hx_eq N t htN.le)
    filter_upwards [hmem] with u hu
    exact hx_eq N u hu.2
  · let N := Nat.ceil (max t 0) + 1
    have htN : t < N := by
      have h1 : t ≤ max t 0 := le_max_left _ _
      have h2 : max t 0 ≤ Nat.ceil (max t 0) := Nat.le_ceil _
      dsimp [N]; push_cast; linarith
    have hmem : Icc (0 : ℝ) N ∈ 𝓝[Ici (0 : ℝ)] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio N, Iio_mem_nhds htN, fun u hu => ⟨hu.2, hu.1.le⟩⟩
    have hdN : HasDerivWithinAt (X N).x (field p ((X N).x t) (flow p K f (X N).x t))
        (Ici 0) t :=
      ((X N).deriv t ⟨ht, htN.le⟩).mono_of_mem_nhdsWithin hmem
    have h_flow : flow p K f x t = flow p K f (X N).x t := by
      unfold flow
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτ' : τ ∈ Icc 0 K.h := uIcc_of_le K.horizon_pos.le ▸ hτ
      rw [hx_eq N t htN.le, hx_eq N (t - τ) (by linarith [htN, hτ'.1])]
    rw [h_flow, hx_eq N t htN.le]
    refine hdN.congr_of_eventuallyEq ?_ (hx_eq N t htN.le)
    filter_upwards [hmem] with u hu
    exact hx_eq N u hu.2

section DFEStability

private noncomputable def lyapDFE (p : Rates) (K : Kernel) (c : ℝ) (x : ℝ → State) (t : ℝ) :
    ℝ :=
  (x t).2.1 + (p.δ / (p.μ + p.δ)) * (x t).2.2 +
    c * ∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t - τ)..t, (x u).2.1

private lemma flow_integrand_continuousOn (_p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) (x : ℝ → State) {t₂ : ℝ}
    (hcont : ContinuousOn x (Icc (-K.h) t₂))
    (hnn : ∀ w ∈ Icc (-K.h) t₂, 0 ≤ (x w).1 ∧ 0 ≤ (x w).2.1)
    (u : ℝ) (hu : u ∈ Icc 0 t₂) :
    ContinuousOn (fun τ => K.density τ * f ((x u).1, (x (u - τ)).2.1)) (Icc 0 K.h) := by
  refine K.continuousOn.mul (hf.continuousOn.comp (continuousOn_const.prodMk ?_) fun τ hτ => ?_)
  · have h_sub : ContinuousOn (fun τ => u - τ) (Icc 0 K.h) :=
      continuousOn_const.sub continuousOn_id
    exact continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
      (hcont.comp h_sub fun τ hτ => ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩)
      (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
  · exact ⟨(hnn u ⟨by linarith [K.horizon_pos, hu.1], hu.2⟩).1,
      (hnn (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2⟩

private lemma intervalIntegral_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc a b ×ˢ Icc c d)) :
    (∫ y in c..d, ∫ x in a..b, F x y) = ∫ x in a..b, ∫ y in c..d, F x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have h_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact (MeasureTheory.integral_integral_swap h_int).symm

private lemma flow_continuousOn_Icc (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (x : ℝ → State) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (_ht₁₂ : t₁ ≤ t₂)
    (hcont : ContinuousOn x (Icc (-K.h) t₂))
    (hnn : ∀ u ∈ Icc (-K.h) t₂, 0 ≤ (x u).1 ∧ 0 ≤ (x u).2.1) :
    ContinuousOn (fun u => flow p K f x u) (Icc t₁ t₂) := by
  unfold flow
  refine continuousOn_const.mul ?_
  let G : ℝ × ℝ → ℝ := fun q => K.density q.2 * f ((x q.1).1, (x (q.1 - q.2)).2.1)
  have hG_cont : ContinuousOn G (Icc t₁ t₂ ×ˢ Icc 0 K.h) := by
    refine (K.continuousOn.comp continuous_snd.continuousOn
      (fun q (hq : q ∈ Icc t₁ t₂ ×ˢ Icc 0 K.h) => hq.2)).mul ?_
    have h_sub : ContinuousOn (fun q : ℝ × ℝ => q.1 - q.2) (Icc t₁ t₂ ×ˢ Icc 0 K.h) :=
      continuousOn_fst.sub continuousOn_snd
    refine hf.continuousOn.comp ?_ fun q (hq : q ∈ Icc t₁ t₂ ×ˢ Icc 0 K.h) => ?_
    · refine (continuous_fst.continuousOn.comp (hcont.comp continuousOn_fst
          fun q (hq : q ∈ Icc t₁ t₂ ×ˢ Icc 0 K.h) =>
            ⟨by linarith [K.horizon_pos, ht₁, hq.1.1], hq.1.2⟩) (fun _ _ => mem_univ _)).prodMk
        (continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
          (hcont.comp h_sub fun q (hq : q ∈ Icc t₁ t₂ ×ˢ Icc 0 K.h) =>
            ⟨by linarith [ht₁, hq.1.1, hq.2.2], by linarith [hq.1.2, hq.2.1]⟩)
          (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _))
    · exact ⟨(hnn q.1 ⟨by linarith [K.horizon_pos, ht₁, hq.1.1], hq.1.2⟩).1,
        (hnn (q.1 - q.2) ⟨by linarith [ht₁, hq.1.1, hq.2.2],
          by linarith [hq.1.2, hq.2.1]⟩).2⟩
  have hG_uc : UniformContinuousOn G (Icc t₁ t₂ ×ˢ Icc 0 K.h) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG_cont
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  rw [Metric.uniformContinuousOn_iff] at hG_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hG_uc (ε / (2 * K.h)) (div_pos hε (mul_pos two_pos K.horizon_pos))
  refine ⟨δ, hδ_pos, fun v hv hvu => ?_⟩
  have hG_int : ∀ w ∈ Icc t₁ t₂, IntervalIntegrable (fun τ => G (w, τ)) volume 0 K.h := fun w hw =>
    (hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun τ hτ => ⟨hw, hτ⟩)).intervalIntegrable_of_Icc K.horizon_pos.le
  rw [Real.dist_eq, show (∫ τ in (0 : ℝ)..K.h, K.density τ * f ((x v).1, (x (v - τ)).2.1)) -
      (∫ τ in (0 : ℝ)..K.h, K.density τ * f ((x u).1, (x (u - τ)).2.1)) =
      ∫ τ in (0 : ℝ)..K.h, G (v, τ) - G (u, τ) from
    (intervalIntegral.integral_sub (hG_int v hv) (hG_int u hu)).symm]
  have h_le := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun τ => G (v, τ) - G (u, τ)) (a := (0 : ℝ)) (b := K.h) (C := ε / (2 * K.h))
    fun τ hτ => by
      rw [uIoc_of_le K.horizon_pos.le] at hτ
      have hτ' : τ ∈ Icc 0 K.h := ⟨hτ.1.le, hτ.2⟩
      have hd_prod : dist (v, τ) (u, τ) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hvu, by simpa using hδ_pos⟩
      simpa [Real.dist_eq] using (hδ (v, τ) ⟨hv, hτ'⟩ (u, τ) ⟨hu, hτ'⟩ hd_prod).le
  rw [Real.norm_eq_abs] at h_le
  calc |∫ τ in (0 : ℝ)..K.h, G (v, τ) - G (u, τ)|
      ≤ ε / (2 * K.h) * |K.h - 0| := h_le
    _ = ε / 2 := by rw [sub_zero, abs_of_pos K.horizon_pos]; field_simp [K.horizon_pos.ne']
    _ < ε := half_lt_self hε

private lemma lyapDFE_diff (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f) (c : ℝ)
    (x : ℝ → State) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hcont : ContinuousOn x (Icc (-K.h) t₂))
    (hnn : ∀ u ∈ Icc (-K.h) t₂, 0 ≤ (x u).1 ∧ 0 ≤ (x u).2.1)
    (hderiv : ∀ u ∈ Icc t₁ t₂, HasDerivWithinAt x (field p (x u) (flow p K f x u)) (Icc t₁ t₂) u) :
    lyapDFE p K c x t₂ - lyapDFE p K c x t₁ =
      ∫ u in t₁..t₂, (flow p K f x u - removal p * (x u).2.1 +
        c * ((x u).2.1 - ∫ τ in (0 : ℝ)..K.h, K.density τ * (x (u - τ)).2.1)) := by
  have h_sub_icc : Icc t₁ t₂ ⊆ Icc (-K.h) t₂ :=
    Icc_subset_Icc_left (by linarith [K.horizon_pos])
  have h_cont_i : ContinuousOn (fun u => (x u).2.1) (Icc (-K.h) t₂) :=
    (continuous_fst.comp continuous_snd).continuousOn.comp hcont (mapsTo_univ _ _)
  have h_cont_r : ContinuousOn (fun u => (x u).2.2) (Icc (-K.h) t₂) :=
    (continuous_snd.comp continuous_snd).continuousOn.comp hcont (mapsTo_univ _ _)
  have h_flow_cont := flow_continuousOn_Icc p K f hf x ht₁ ht₁₂ hcont hnn
  have h_fld2_cont : ContinuousOn (fun u => (field p (x u) (flow p K f x u)).2.1) (Icc t₁ t₂) := by
    unfold field
    exact (h_flow_cont.sub (continuousOn_const.mul (h_cont_i.mono h_sub_icc))).add
      (continuousOn_const.mul (h_cont_r.mono h_sub_icc))
  have h_fld3_cont : ContinuousOn (fun u => (field p (x u) (flow p K f x u)).2.2) (Icc t₁ t₂) := by
    unfold field
    exact (continuousOn_const.mul (h_cont_i.mono h_sub_icc)).sub
      (continuousOn_const.mul (h_cont_r.mono h_sub_icc))
  have h_i_diff : (x t₂).2.1 - (x t₁).2.1 =
      ∫ u in t₁..t₂, (field p (x u) (flow p K f x u)).2.1 := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ (h_cont_i.mono h_sub_icc)
      (fun u hu => ?_) (h_fld2_cont.intervalIntegrable_of_Icc ht₁₂)).symm
    have hmem : Icc t₁ t₂ ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u
      ((hderiv u ⟨hu.1.le, hu.2.le⟩).hasDerivAt hmem)
  have h_r_diff : (p.δ / (p.μ + p.δ)) * ((x t₂).2.2 - (x t₁).2.2) =
      ∫ u in t₁..t₂, (p.δ / (p.μ + p.δ)) * (field p (x u) (flow p K f x u)).2.2 := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ (h_cont_r.mono h_sub_icc)
      (fun u hu => ?_) (h_fld3_cont.intervalIntegrable_of_Icc ht₁₂)).symm
    have hmem : Icc t₁ t₂ ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u
      ((hderiv u ⟨hu.1.le, hu.2.le⟩).hasDerivAt hmem)
  have h_d_pt : ∀ τ ∈ Icc (0 : ℝ) K.h,
      (∫ u in (t₂ - τ)..t₂, (x u).2.1) - (∫ u in (t₁ - τ)..t₁, (x u).2.1) =
        ∫ u in t₁..t₂, ((x u).2.1 - (x (u - τ)).2.1) := by
    intro τ hτ
    have h_int_big : IntervalIntegrable (fun u => (x u).2.1) volume (t₁ - τ) t₂ := by
      refine (h_cont_i.mono (Icc_subset_Icc_left (by linarith [ht₁,
        hτ.2]))).intervalIntegrable_of_Icc
        (by linarith [ht₁₂, hτ.1])
    have h1 : (∫ u in (t₁ - τ)..t₁, (x u).2.1) + (∫ u in t₁..t₂, (x u).2.1) =
        ∫ u in (t₁ - τ)..t₂, (x u).2.1 := by
      refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
      · refine h_int_big.mono_set ?_
        rw [uIcc_of_le (by linarith [hτ.1]), uIcc_of_le (by linarith [ht₁₂, hτ.1])]
        exact Icc_subset_Icc_right (by linarith [ht₁₂])
      · refine h_int_big.mono_set ?_
        rw [uIcc_of_le ht₁₂, uIcc_of_le (by linarith [ht₁₂, hτ.1])]
        exact Icc_subset_Icc_left (by linarith [hτ.1])
    have h2 : (∫ u in (t₁ - τ)..(t₂ - τ), (x u).2.1) + (∫ u in (t₂ - τ)..t₂, (x u).2.1) =
        ∫ u in (t₁ - τ)..t₂, (x u).2.1 := by
      refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
      · refine h_int_big.mono_set ?_
        rw [uIcc_of_le (by linarith [ht₁₂]), uIcc_of_le (by linarith [ht₁₂, hτ.1])]
        exact Icc_subset_Icc_right (by linarith [hτ.1])
      · refine h_int_big.mono_set ?_
        rw [uIcc_of_le (by linarith [hτ.1]), uIcc_of_le (by linarith [ht₁₂, hτ.1])]
        exact Icc_subset_Icc_left (by linarith [ht₁₂])
    have h3 : (∫ u in (t₁ - τ)..(t₂ - τ), (x u).2.1) = ∫ u in t₁..t₂, (x (u - τ)).2.1 := by
      simpa using (intervalIntegral.integral_comp_sub_right (fun u => (x u).2.1) τ (a := t₁)
        (b := t₂)).symm
    have h_int_u : IntervalIntegrable (fun u => (x u).2.1) volume t₁ t₂ :=
      (h_cont_i.mono h_sub_icc).intervalIntegrable_of_Icc ht₁₂
    have h_int_uτ : IntervalIntegrable (fun u => (x (u - τ)).2.1) volume t₁ t₂ := by
      have h_sub : ContinuousOn (fun u => u - τ) (Icc t₁ t₂) :=
        continuousOn_id.sub continuousOn_const
      refine (h_cont_i.comp h_sub fun u hu => ⟨by linarith [ht₁, hu.1, hτ.2],
        by linarith [hu.2, hτ.1]⟩).intervalIntegrable_of_Icc ht₁₂
    rw [intervalIntegral.integral_sub h_int_u h_int_uτ, ← h3]
    linarith
  let H : ℝ × ℝ → ℝ := fun q => K.density q.2 * ((x q.1).2.1 - (x (q.1 - q.2)).2.1)
  have hH_cont : ContinuousOn H (Icc t₁ t₂ ×ˢ Icc 0 K.h) := by
    refine (K.continuousOn.comp continuous_snd.continuousOn
      (fun q (hq : q ∈ Icc t₁ t₂ ×ˢ Icc 0 K.h) => hq.2)).mul ?_
    refine (h_cont_i.comp continuous_fst.continuousOn
      (fun q (hq : q ∈ Icc t₁ t₂ ×ˢ Icc 0 K.h) => h_sub_icc hq.1)).sub ?_
    exact h_cont_i.comp (continuous_fst.sub continuous_snd).continuousOn
      fun q hq => ⟨by linarith [ht₁, hq.1.1, hq.2.2], by linarith [hq.1.2, hq.2.1]⟩
  have hH_int : IntegrableOn H (Icc t₁ t₂ ×ˢ Icc 0 K.h) :=
    hH_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h_swap : (∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in t₁..t₂, ((x u).2.1 - (x (u - τ)).2.1)) =
      ∫ u in t₁..t₂, ((x u).2.1 - ∫ τ in (0 : ℝ)..K.h, K.density τ * (x (u - τ)).2.1) := by
    have h_mul : ∀ τ ∈ Icc (0 : ℝ) K.h,
        K.density τ * (∫ u in t₁..t₂, ((x u).2.1 - (x (u - τ)).2.1)) =
          ∫ u in t₁..t₂, H (u, τ) := fun τ _ => by
      rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr fun τ hτ => h_mul τ (uIcc_of_le K.horizon_pos.le ▸ hτ)]
    rw [intervalIntegral_swap ht₁₂ K.horizon_pos.le hH_cont]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' : u ∈ Icc t₁ t₂ := uIcc_of_le ht₁₂ ▸ hu
    have h_int1 : IntervalIntegrable (fun τ => K.density τ * (x u).2.1) volume 0 K.h :=
      (K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc K.horizon_pos.le
    have h_int2 : IntervalIntegrable (fun τ => K.density τ * (x (u - τ)).2.1) volume 0 K.h := by
      have h_sub : ContinuousOn (fun τ => u - τ) (Icc 0 K.h) :=
        continuousOn_const.sub continuousOn_id
      exact (K.continuousOn.mul (h_cont_i.comp h_sub fun τ hτ =>
        ⟨by linarith [ht₁, hu'.1, hτ.2], by linarith [hu'.2, hτ.1]⟩)).intervalIntegrable_of_Icc
        K.horizon_pos.le
    simp_rw [H, mul_sub]
    rw [intervalIntegral.integral_sub h_int1 h_int2, intervalIntegral.integral_mul_const,
      K.normalized, one_mul]
  have h_d_diff : (∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t₂ - τ)..t₂, (x u).2.1) -
      (∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t₁ - τ)..t₁, (x u).2.1) =
      ∫ u in t₁..t₂, ((x u).2.1 - ∫ τ in (0 : ℝ)..K.h, K.density τ * (x (u - τ)).2.1) := by
    have h_int_t : ∀ t ∈ Icc t₁ t₂, IntervalIntegrable
        (fun τ => K.density τ * ∫ u in (t - τ)..t, (x u).2.1) volume 0 K.h := fun t ht => by
      refine (K.continuousOn.mul ?_).intervalIntegrable_of_Icc K.horizon_pos.le
      -- continuity of `τ ↦ ∫ u in (t - τ)..t, (x u).2.1`
      let I_x := fun s => ∫ u in (-K.h)..s, (x u).2.1
      have hI_cont : ContinuousOn I_x (Icc (-K.h) t₂) := by
        -- `I_x` is continuous on `[-K.h, t₂]` by uniform bound on `(x u).2.1`
        obtain ⟨M_i, hM_i⟩ := (isCompact_Icc.image_of_continuousOn h_cont_i).bddAbove
        let M' := max M_i 0
        rw [Metric.continuousOn_iff]
        intro s hs ε hε
        refine ⟨ε / (M' + 1), div_pos hε (by linarith [le_max_right M_i 0]), fun w hw hws => ?_⟩
        have h_int_sw : IntervalIntegrable (fun u => (x u).2.1) volume s w :=
          (h_cont_i.mono (uIcc_subset_Icc hs hw)).intervalIntegrable
        have h_sub_eq : I_x w - I_x s = ∫ u in s..w, (x u).2.1 := by
          have h1 : IntervalIntegrable (fun u => (x u).2.1) volume (-K.h) s :=
            (h_cont_i.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
          linarith [intervalIntegral.integral_add_adjacent_intervals h1 h_int_sw]
        rw [Real.dist_eq, h_sub_eq]
        have h_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := w)
          (C := M') fun u hu => by
          have hu' : u ∈ Icc (-K.h) t₂ := uIcc_subset_Icc hs hw (uIoc_subset_uIcc hu)
          have hnn_u := (hnn u hu').2
          rw [Real.norm_eq_abs, abs_of_nonneg hnn_u]
          exact (hM_i ⟨u, hu', rfl⟩).trans (le_max_left _ _)
        rw [Real.norm_eq_abs, ← Real.dist_eq] at h_le
        calc |∫ u in s..w, (x u).2.1| ≤ M' * dist w s := h_le
          _ ≤ M' * (ε / (M' + 1)) := mul_le_mul_of_nonneg_left hws.le (le_max_right _ _)
          _ < ε := by
              have hM'_nn : 0 ≤ M' := le_max_right _ _
              rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
              nlinarith
      have h_eq_I : ∀ τ ∈ Icc (0 : ℝ) K.h, (∫ u in (t - τ)..t, (x u).2.1) = I_x t - I_x (t - τ) :=
        by
        intro τ hτ
        have h1 : IntervalIntegrable (fun u => (x u).2.1) volume (-K.h) (t - τ) :=
          (h_cont_i.mono (Icc_subset_Icc_right (by linarith [ht.2,
            hτ.1]))).intervalIntegrable_of_Icc
            (by linarith [ht₁, ht.1, hτ.2])
        have h2 : IntervalIntegrable (fun u => (x u).2.1) volume (t - τ) t :=
          (h_cont_i.mono (Icc_subset_Icc (by linarith [ht₁, ht.1, hτ.2])
            ht.2)).intervalIntegrable_of_Icc (by linarith [hτ.1])
        have h3 := intervalIntegral.integral_add_adjacent_intervals h1 h2
        linarith
      have h_sub : ContinuousOn (fun τ => t - τ) (Icc 0 K.h) :=
        continuousOn_const.sub continuousOn_id
      have hg_cont : ContinuousOn (fun τ => I_x t - I_x (t - τ)) (Icc 0 K.h) :=
        continuousOn_const.sub (hI_cont.comp h_sub fun τ hτ =>
          ⟨by linarith [ht₁, ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩)
      refine ContinuousOn.congr hg_cont ?_
      intro τ hτ
      exact h_eq_I τ hτ
    rw [← intervalIntegral.integral_sub (h_int_t t₂ ⟨ht₁₂, le_rfl⟩) (h_int_t t₁ ⟨le_rfl, ht₁₂⟩)]
    rw [← h_swap]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    have hτ' : τ ∈ Icc 0 K.h := uIcc_of_le K.horizon_pos.le ▸ hτ
    rw [← mul_sub, h_d_pt τ hτ']
  have h_all_eq : lyapDFE p K c x t₂ - lyapDFE p K c x t₁ =
      ((x t₂).2.1 - (x t₁).2.1) + (p.δ / (p.μ + p.δ)) * ((x t₂).2.2 - (x t₁).2.2) +
        c * ((∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t₂ - τ)..t₂, (x u).2.1) -
          (∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t₁ - τ)..t₁, (x u).2.1)) := by
    dsimp [lyapDFE]; ring
  rw [h_all_eq, h_i_diff, h_r_diff, h_d_diff, ← intervalIntegral.integral_const_mul]
  have h_int1 : IntervalIntegrable (fun u => (field p (x u) (flow p K f x u)).2.1) volume t₁ t₂ :=
    h_fld2_cont.intervalIntegrable_of_Icc ht₁₂
  have h_int2 : IntervalIntegrable (fun u => (p.δ / (p.μ + p.δ)) *
      (field p (x u) (flow p K f x u)).2.2) volume t₁ t₂ :=
    (continuousOn_const.mul h_fld3_cont).intervalIntegrable_of_Icc ht₁₂
  have h_int3 : IntervalIntegrable (fun u => c * ((x u).2.1 -
      ∫ τ in (0 : ℝ)..K.h, K.density τ * (x (u - τ)).2.1)) volume t₁ t₂ := by
    refine (continuousOn_const.mul ((h_cont_i.mono h_sub_icc).sub ?_)).intervalIntegrable_of_Icc
      ht₁₂
    -- continuity of `u ↦ ∫ τ in 0..K.h, K.density τ * (x (u - τ)).2.1`
    let H₂ : ℝ × ℝ → ℝ := fun q => K.density q.2 * (x (q.1 - q.2)).2.1
    have hH₂_cont : ContinuousOn H₂ (Icc t₁ t₂ ×ˢ Icc 0 K.h) :=
      (K.continuousOn.comp continuous_snd.continuousOn
        (fun q (hq : q ∈ Icc t₁ t₂ ×ˢ Icc 0 K.h) => hq.2)).mul
        (h_cont_i.comp (continuous_fst.sub continuous_snd).continuousOn
          fun q (hq : q ∈ Icc t₁ t₂ ×ˢ Icc 0 K.h) =>
            ⟨by linarith [ht₁, hq.1.1, hq.2.2], by linarith [hq.1.2, hq.2.1]⟩)
    have hH₂_uc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH₂_cont
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    rw [Metric.uniformContinuousOn_iff] at hH₂_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hH₂_uc (ε / (2 * K.h)) (div_pos hε (mul_pos two_pos K.horizon_pos))
    refine ⟨δ, hδ_pos, fun v hv hvu => ?_⟩
    have h_int_w : ∀ w ∈ Icc t₁ t₂, IntervalIntegrable (fun τ => H₂ (w, τ)) volume 0 K.h :=
      fun w hw => (hH₂_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ => ⟨hw, hτ⟩).intervalIntegrable_of_Icc K.horizon_pos.le
    rw [Real.dist_eq, show (∫ τ in (0 : ℝ)..K.h, K.density τ * (x (v - τ)).2.1) -
        (∫ τ in (0 : ℝ)..K.h, K.density τ * (x (u - τ)).2.1) =
        ∫ τ in (0 : ℝ)..K.h, H₂ (v, τ) - H₂ (u, τ) from
      (intervalIntegral.integral_sub (h_int_w v hv) (h_int_w u hu)).symm]
    have h_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun τ => H₂ (v, τ) - H₂ (u, τ)) (a := (0 : ℝ)) (b := K.h) (C := ε / (2 * K.h))
      fun τ hτ => by
        rw [uIoc_of_le K.horizon_pos.le] at hτ
        have hτ' : τ ∈ Icc 0 K.h := ⟨hτ.1.le, hτ.2⟩
        have hd_prod : dist (v, τ) (u, τ) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨hvu, by simpa using hδ_pos⟩
        simpa [Real.dist_eq] using (hδ (v, τ) ⟨hv, hτ'⟩ (u, τ) ⟨hu, hτ'⟩ hd_prod).le
    rw [Real.norm_eq_abs] at h_le
    calc |∫ τ in (0 : ℝ)..K.h, H₂ (v, τ) - H₂ (u, τ)|
        ≤ ε / (2 * K.h) * |K.h - 0| := h_le
      _ = ε / 2 := by rw [sub_zero, abs_of_pos K.horizon_pos]; field_simp [K.horizon_pos.ne']
      _ < ε := half_lt_self hε
  rw [← intervalIntegral.integral_add h_int1 h_int2,
    ← intervalIntegral.integral_add (h_int1.add h_int2) h_int3]
  refine intervalIntegral.integral_congr fun u _ => ?_
  dsimp [field, removal]
  have hμδ : p.μ + p.δ ≠ 0 := (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).ne'
  field_simp [hμδ]
  ring

private lemma linear_damping_abs {a M t₀ t : ℝ} {y b : ℝ → ℝ}
    (ha : 0 < a) (_hM : 0 ≤ M) (ht : t₀ ≤ t)
    (hy_cont : ContinuousOn y (Icc t₀ t)) (hb_cont : ContinuousOn b (Icc t₀ t))
    (hy_deriv : ∀ u ∈ Icc t₀ t, HasDerivWithinAt y (b u - a * y u) (Icc t₀ t) u)
    (hb_bd : ∀ u ∈ Icc t₀ t, |b u| ≤ M) :
    |y t| ≤ |y t₀| * Real.exp (-a * (t - t₀)) + (M / a) * (1 - Real.exp (-a * (t - t₀))) := by
  let z : ℝ → ℝ := fun u => y u * Real.exp (a * u)
  have h_exp_cont : Continuous (fun u : ℝ => Real.exp (a * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hz_cont : ContinuousOn z (Icc t₀ t) :=
    hy_cont.mul h_exp_cont.continuousOn
  have hz_deriv : ∀ u ∈ Ioo t₀ t, HasDerivAt z (b u * Real.exp (a * u)) u := by
    intro u hu
    have hy' : HasDerivAt y (b u - a * y u) u :=
      (hy_deriv u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    have he' : HasDerivAt (fun v => Real.exp (a * v)) (a * Real.exp (a * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul a).exp
    convert hy'.mul he' using 1
    ring
  have h_int_cont : ContinuousOn (fun u => b u * Real.exp (a * u)) (Icc t₀ t) :=
    hb_cont.mul h_exp_cont.continuousOn
  have hz_eq : z t - z t₀ = ∫ u in t₀..t, b u * Real.exp (a * u) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hz_cont hz_deriv
      (h_int_cont.intervalIntegrable_of_Icc ht)).symm
  have h_norm : ‖∫ u in t₀..t, b u * Real.exp (a * u)‖ ≤ ∫ u in t₀..t, M * Real.exp (a * u) := by
    calc ‖∫ u in t₀..t, b u * Real.exp (a * u)‖
        ≤ ∫ u in t₀..t, ‖b u * Real.exp (a * u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ u in t₀..t, M * Real.exp (a * u) := by
          refine intervalIntegral.integral_mono_on ht
            (h_int_cont.norm.intervalIntegrable_of_Icc ht)
            ((continuousOn_const.mul h_exp_cont.continuousOn).intervalIntegrable_of_Icc ht)
            fun u hu => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hb_bd u hu) (Real.exp_pos _).le
  have h_exp_int : (∫ u in t₀..t, M * Real.exp (a * u)) =
      (M / a) * (Real.exp (a * t) - Real.exp (a * t₀)) := by
    have h_ant : ∀ u ∈ Ioo t₀ t, HasDerivAt (fun v => (M / a) * Real.exp (a * v))
        (M * Real.exp (a * u)) u := fun u _ => by
      have h1 : HasDerivAt (fun v => Real.exp (a * v)) (a * Real.exp (a * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul a).exp
      convert h1.const_mul (M / a) using 1
      field_simp [ha.ne']
    have h_cont_g : ContinuousOn (fun v => (M / a) * Real.exp (a * v)) (Icc t₀ t) :=
      continuousOn_const.mul h_exp_cont.continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht h_cont_g h_ant
      ((continuousOn_const.mul h_exp_cont.continuousOn).intervalIntegrable_of_Icc ht)]
    ring
  rw [← hz_eq, Real.norm_eq_abs, h_exp_int] at h_norm
  have h_exp_t : 0 < Real.exp (a * t) := Real.exp_pos _
  have h_div : |z t - z t₀| / Real.exp (a * t) ≤
      ((M / a) * (Real.exp (a * t) - Real.exp (a * t₀))) / Real.exp (a * t) :=
    div_le_div_of_nonneg_right h_norm h_exp_t.le
  have h_lhs : |z t - z t₀| / Real.exp (a * t) = |y t - y t₀ * Real.exp (-a * (t - t₀))| := by
    rw [← abs_of_pos h_exp_t, ← abs_div]
    congr 1
    dsimp [z]
    rw [sub_div, mul_div_cancel_right₀ _ h_exp_t.ne', mul_div_assoc, ← Real.exp_sub]
    ring_nf
  have h_rhs : ((M / a) * (Real.exp (a * t) - Real.exp (a * t₀))) / Real.exp (a * t) =
      (M / a) * (1 - Real.exp (-a * (t - t₀))) := by
    rw [mul_div_assoc, sub_div, div_self h_exp_t.ne', ← Real.exp_sub]
    ring_nf
  rw [h_lhs, h_rhs] at h_div
  have h_tri : |y t| - |y t₀ * Real.exp (-a * (t - t₀))| ≤
      |y t - y t₀ * Real.exp (-a * (t - t₀))| := abs_sub_abs_le_abs_sub _ _
  have h_abs_exp : |y t₀ * Real.exp (-a * (t - t₀))| = |y t₀| * Real.exp (-a * (t - t₀)) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  linarith

private lemma lyapDFE_nonneg (p : Rates) (K : Kernel) {c : ℝ} (hc : 0 ≤ c) {x : ℝ → State}
    {t : ℝ} (ht : 0 ≤ t) (hnn : ∀ u ∈ Icc (-K.h) t, 0 ≤ (x u).2.1 ∧ 0 ≤ (x u).2.2) :
    0 ≤ lyapDFE p K c x t := by
  have h1 : 0 ≤ (x t).2.1 := (hnn t ⟨by linarith [K.horizon_pos], le_rfl⟩).1
  have h2 : 0 ≤ (p.δ / (p.μ + p.δ)) * (x t).2.2 :=
    mul_nonneg (div_nonneg p.relapse_nonneg (add_pos_of_pos_of_nonneg p.death_pos
      p.relapse_nonneg).le) (hnn t ⟨by linarith [K.horizon_pos], le_rfl⟩).2
  have h3 : 0 ≤ c * ∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t - τ)..t, (x u).2.1 := by
    refine mul_nonneg hc (intervalIntegral.integral_nonneg K.horizon_pos.le fun τ hτ => ?_)
    refine mul_nonneg (K.nonneg τ hτ) (intervalIntegral.integral_nonneg (by linarith [hτ.1])
      fun u hu => (hnn u ⟨by linarith [ht, hu.1, hτ.2], by linarith [hu.2]⟩).1)
  dsimp [lyapDFE]
  linarith

private lemma delay_inner_continuousOn (K : Kernel) {x : ℝ → State} {t₀ t : ℝ}
    (_ht₀ : 0 ≤ t₀) (hcont : ContinuousOn x (Icc (-K.h) t₀)) (ht : t ∈ Icc 0 t₀) :
    ContinuousOn (fun τ => ∫ u in (t - τ)..t, (x u).2.1) (Icc 0 K.h) := by
  have h_cont_i : ContinuousOn (fun u => (x u).2.1) (Icc (-K.h) t₀) :=
    continuous_fst.continuousOn.comp
      (continuous_snd.continuousOn.comp hcont (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
  let I_x : ℝ → ℝ := fun s => ∫ u in (-K.h)..s, (x u).2.1
  have hI_cont : ContinuousOn I_x (Icc (-K.h) t₀) := by
    obtain ⟨M_i, hM_i⟩ :=
      (isCompact_Icc.image_of_continuousOn h_cont_i.abs).bddAbove
    let M' := max M_i 0
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    refine ⟨ε / (M' + 1), div_pos hε (by linarith [le_max_right M_i 0]), fun w hw hws => ?_⟩
    have h_int_sw : IntervalIntegrable (fun u => (x u).2.1) volume s w :=
      (h_cont_i.mono (uIcc_subset_Icc hs hw)).intervalIntegrable
    have h_sub_eq : I_x w - I_x s = ∫ u in s..w, (x u).2.1 := by
      have h1 : IntervalIntegrable (fun u => (x u).2.1) volume (-K.h) s :=
        (h_cont_i.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h_int_sw]
    rw [Real.dist_eq, h_sub_eq]
    have h_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := w)
      (C := M') fun u hu => by
      have hu' : u ∈ Icc (-K.h) t₀ := uIcc_subset_Icc hs hw (uIoc_subset_uIcc hu)
      rw [Real.norm_eq_abs]
      exact (hM_i ⟨u, hu', rfl⟩).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, ← Real.dist_eq] at h_le
    calc |∫ u in s..w, (x u).2.1| ≤ M' * dist w s := h_le
      _ ≤ M' * (ε / (M' + 1)) := mul_le_mul_of_nonneg_left hws.le (le_max_right _ _)
      _ < ε := by
          have hM'_nn : 0 ≤ M' := le_max_right _ _
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  have h_eq_I : ∀ τ ∈ Icc (0 : ℝ) K.h, (∫ u in (t - τ)..t, (x u).2.1) = I_x t - I_x (t - τ) := by
    intro τ hτ
    have h1 : IntervalIntegrable (fun u => (x u).2.1) volume (-K.h) (t - τ) :=
      (h_cont_i.mono (Icc_subset_Icc_right
        (by linarith [ht.2, hτ.1]))).intervalIntegrable_of_Icc (by linarith [ht.1, hτ.2])
    have h2 : IntervalIntegrable (fun u => (x u).2.1) volume (t - τ) t :=
      (h_cont_i.mono (Icc_subset_Icc (by linarith [ht.1, hτ.2])
        ht.2)).intervalIntegrable_of_Icc (by linarith [hτ.1])
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have h_sub : ContinuousOn (fun τ => t - τ) (Icc 0 K.h) :=
    continuousOn_const.sub continuousOn_id
  have hg_cont : ContinuousOn (fun τ => I_x t - I_x (t - τ)) (Icc 0 K.h) :=
    continuousOn_const.sub (hI_cont.comp h_sub fun τ hτ =>
      ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩)
  refine ContinuousOn.congr hg_cont ?_
  intro τ hτ
  exact h_eq_I τ hτ

private lemma lyapDFE_le_initial_bound (p : Rates) (K : Kernel) {c : ℝ} (hc : 0 ≤ c)
    {x : ℝ → State} {η : ℝ} (hη : 0 ≤ η) (hcont : ContinuousOn x (Icc (-K.h) 0))
    (hbd : ∀ u ∈ Icc (-K.h) 0,
      0 ≤ (x u).2.1 ∧ (x u).2.1 ≤ η ∧ 0 ≤ (x u).2.2 ∧ (x u).2.2 ≤ η) :
    lyapDFE p K c x 0 ≤ (1 + p.δ / (p.μ + p.δ) + c * K.h) * η := by
  have h1 : (x 0).2.1 ≤ η := (hbd 0 ⟨by linarith [K.horizon_pos], le_rfl⟩).2.1
  have h2 : (p.δ / (p.μ + p.δ)) * (x 0).2.2 ≤ (p.δ / (p.μ + p.δ)) * η :=
    mul_le_mul_of_nonneg_left (hbd 0 ⟨by linarith [K.horizon_pos], le_rfl⟩).2.2.2
      (div_nonneg p.relapse_nonneg (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).le)
  have h_cont_i : ContinuousOn (fun u => (x u).2.1) (Icc (-K.h) 0) :=
    continuous_fst.continuousOn.comp
      (continuous_snd.continuousOn.comp hcont (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
  have h_inner_cont : ContinuousOn (fun τ => ∫ u in (0 - τ)..(0 : ℝ), (x u).2.1) (Icc 0 K.h) :=
    delay_inner_continuousOn K le_rfl hcont ⟨le_rfl, le_rfl⟩
  have h3 : ∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (0 - τ)..(0 : ℝ), (x u).2.1 ≤ K.h * η := by
    calc ∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (0 - τ)..(0 : ℝ), (x u).2.1
        ≤ ∫ τ in (0 : ℝ)..K.h, K.density τ * (K.h * η) := by
          refine intervalIntegral.integral_mono_on K.horizon_pos.le
            ((K.continuousOn.mul h_inner_cont).intervalIntegrable_of_Icc K.horizon_pos.le)
            ((K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc K.horizon_pos.le)
            fun τ hτ => mul_le_mul_of_nonneg_left ?_ (K.nonneg τ hτ)
          calc ∫ u in (0 - τ)..(0 : ℝ), (x u).2.1
              ≤ ∫ _ in (0 - τ)..(0 : ℝ), η := by
                refine intervalIntegral.integral_mono_on (by linarith [hτ.1])
                  ((h_cont_i.mono fun u (hu : u ∈ Icc (0 - τ) 0) =>
                    ⟨by linarith [hu.1, hτ.2], hu.2⟩).intervalIntegrable_of_Icc
                    (by linarith [hτ.1]))
                  (continuousOn_const.intervalIntegrable_of_Icc (by linarith [hτ.1]))
                  fun u hu => (hbd u ⟨by linarith [hu.1, hτ.2], hu.2⟩).2.1
            _ = τ * η := by simp [intervalIntegral.integral_const]
            _ ≤ K.h * η := mul_le_mul_of_nonneg_right hτ.2 hη
      _ = K.h * η := by
          rw [intervalIntegral.integral_mul_const, K.normalized, one_mul]
  dsimp [lyapDFE]
  nlinarith

private lemma dfe_instability_of_gt (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) (hR : 1 < reproductionNumber p f)
    (hGAS : GloballyAsymptoticallyStable p K f (diseaseFree p)) : False := by
  let s₀ : ℝ := p.Λ / p.μ
  have hs₀ : 0 < s₀ := div_pos p.recruitment_pos p.death_pos
  have hk : 0 < removal p := removal_pos p
  have hR' : removal p < p.β * sSup ((fun i => f (s₀, i) / i) '' Ioi 0) := by
    have h1 := hR
    dsimp [reproductionNumber, diseaseFree] at h1
    rw [derivWithin_eq_sSup hf hs₀.le, one_lt_div hk] at h1
    exact h1
  have h_sup_lt : removal p / p.β < sSup ((fun i => f (s₀, i) / i) '' Ioi 0) := by
    rwa [div_lt_iff₀' p.transmission_pos]
  obtain ⟨_, ⟨i₀, hi₀, rfl⟩, hi₀_gt⟩ := exists_lt_of_lt_csSup
    ((nonempty_Ioi : (Ioi (0 : ℝ)).Nonempty).image _) h_sup_lt
  have h_beta_gt : removal p < p.β * (f (s₀, i₀) / i₀) := by
    rwa [div_lt_iff₀' p.transmission_pos] at hi₀_gt
  let ε₀ : ℝ := (p.β * (f (s₀, i₀) / i₀) - removal p) / 2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have h_cont_s : ContinuousWithinAt (fun s => f (s, i₀)) (Ici 0) s₀ :=
    (hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, hi₀.le⟩) s₀ hs₀.le
  rw [Metric.continuousWithinAt_iff] at h_cont_s
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := h_cont_s (ε₀ * i₀ / p.β)
    (div_pos (mul_pos hε₀ hi₀) p.transmission_pos)
  let ε : ℝ := min (δ₁ / 2) (min i₀ (s₀ / 2))
  have hε : 0 < ε := lt_min (half_pos hδ₁) (lt_min hi₀ (half_pos hs₀))
  obtain ⟨η, hη, hη_spec⟩ := hGAS.1 ε hε
  let η' : ℝ := min (η / 4) (min (s₀ / 8) (ε / 2))
  have hη' : 0 < η' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  let φ : ℝ → State := fun _ => (s₀ - 3 * η', η', η')
  have hφ_cont : ContinuousOn φ (Icc (-K.h) 0) := continuousOn_const
  have hφ_s : 0 < (φ 0).1 := by
    have : η' ≤ s₀ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [φ]; linarith
  have hφ_adm : AdmissibleHistory K φ :=
    ⟨fun _ _ => ⟨hφ_s.le, hη'.le, hη'.le⟩, hφ_s, hη', hη'⟩
  have hφ_sum : (φ 0).1 + (φ 0).2.1 + (φ 0).2.2 < s₀ := by
    dsimp [φ]; linarith
  obtain ⟨x, hx_eq, hx_sol⟩ := global_existence p K f hf φ hφ_cont hφ_adm
  have hx_adm : AdmissibleHistory K x := ⟨fun u hu => by
    rw [hx_eq hu]
    exact ⟨hφ_s.le, hη'.le, hη'.le⟩, by
    simpa [hx_eq (show (0 : ℝ) ∈ Icc (-K.h) 0 from ⟨by linarith [K.horizon_pos], le_rfl⟩)]
      using hφ_s, by
    simpa [hx_eq (show (0 : ℝ) ∈ Icc (-K.h) 0 from ⟨by linarith [K.horizon_pos], le_rfl⟩)]
      using hη', by
    simpa [hx_eq (show (0 : ℝ) ∈ Icc (-K.h) 0 from ⟨by linarith [K.horizon_pos], le_rfl⟩)]
      using hη'⟩
  have hx_int : InteriorSolution p K f x := ⟨hx_sol, hx_adm, by
    simpa [hx_eq (show (0 : ℝ) ∈ Icc (-K.h) 0 from ⟨by linarith [K.horizon_pos], le_rfl⟩)]
      using hφ_sum⟩
  have hx_close0 : ∀ u ∈ Icc (-K.h) 0, dist (x u) (diseaseFree p) < η := by
    intro u hu
    rw [hx_eq hu]
    dsimp [φ, diseaseFree]
    have hη'_4 : η' ≤ η / 4 := min_le_left _ _
    simp only [Prod.dist_eq, Real.dist_eq]
    rw [max_lt_iff, max_lt_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [sub_zero, abs_of_pos hη']; linarith
    · rw [sub_zero, abs_of_pos hη']; linarith
  have hx_stay : ∀ t ≥ 0, dist (x t) (diseaseFree p) < ε := hη_spec x hx_int hx_close0
  have hx_inv : ∀ t ≥ -K.h, 0 ≤ (x t).1 ∧ 0 ≤ (x t).2.1 ∧ 0 ≤ (x t).2.2 ∧
      (t ≥ 0 → (x t).1 + (x t).2.1 + (x t).2.2 ≤ s₀) := by
    intro t ht
    by_cases ht0 : 0 ≤ t
    · have hpi := positive_invariant p K f hf x hx_sol hx_adm t ht0
      exact ⟨hpi.1.le, hpi.2.1.le, hpi.2.2.1.le, fun _ =>
        hpi.2.2.2 (by simpa [hx_eq (show (0 : ℝ) ∈ Icc (-K.h) 0 from
          ⟨by linarith [K.horizon_pos], le_rfl⟩)] using hφ_sum.le)⟩
    · have hu : t ∈ Icc (-K.h) 0 := ⟨ht, le_of_not_ge ht0⟩
      rw [hx_eq hu]
      exact ⟨hφ_s.le, hη'.le, hη'.le, fun h => False.elim (ht0 h)⟩
  let c : ℝ := removal p + ε₀
  have hc : 0 ≤ c := by linarith
  have hV0_pos : 0 < lyapDFE p K c x 0 := by
    have h1 : 0 < (x 0).2.1 := by
      rw [hx_eq (show (0 : ℝ) ∈ Icc (-K.h) 0 from ⟨by linarith [K.horizon_pos], le_rfl⟩)]
      exact hη'
    have h2 : 0 ≤ (p.δ / (p.μ + p.δ)) * (x 0).2.2 := mul_nonneg (div_nonneg p.relapse_nonneg
      (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).le)
      (hx_inv 0 (by linarith [K.horizon_pos])).2.2.1
    have h3 : 0 ≤ c * ∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (0 - τ)..(0 : ℝ), (x u).2.1 := by
      refine mul_nonneg hc (intervalIntegral.integral_nonneg K.horizon_pos.le fun τ hτ => ?_)
      refine mul_nonneg (K.nonneg τ hτ) (intervalIntegral.integral_nonneg (by linarith [hτ.1])
        fun u hu => (hx_inv u (by linarith [hu.1, hτ.2])).2.1)
    dsimp [lyapDFE]; linarith
  have hV_mono : ∀ t ≥ 0, lyapDFE p K c x 0 ≤ lyapDFE p K c x t := by
    intro t ht
    have h_diff := lyapDFE_diff p K f hf c x le_rfl ht
      (hx_sol.1.mono Icc_subset_Ici_self)
      (fun u hu => ⟨(hx_inv u hu.1).1, (hx_inv u hu.1).2.1⟩)
      (fun u hu => (hx_sol.2 u hu.1).mono Icc_subset_Ici_self)
    have h_int_nn : 0 ≤ ∫ u in (0 : ℝ)..t, (flow p K f x u - removal p * (x u).2.1 +
        c * ((x u).2.1 - ∫ τ in (0 : ℝ)..K.h, K.density τ * (x (u - τ)).2.1)) := by
      refine intervalIntegral.integral_nonneg ht fun u hu => ?_
      have hu_stay := hx_stay u hu.1
      have h_s_gt : s₀ - δ₁ < (x u).1 := by
        have h_dist_s : |(x u).1 - s₀| < ε := by
          simpa [Prod.dist_eq, Real.dist_eq, diseaseFree] using (max_lt_iff.mp hu_stay).1
        have hε_δ : ε ≤ δ₁ / 2 := min_le_left _ _
        linarith [abs_sub_lt_iff.mp h_dist_s]
      have h_s_nn : 0 ≤ (x u).1 := (hx_inv u (by linarith [hu.1, K.horizon_pos])).1
      have h_pt_le : ∀ τ ∈ Icc (0 : ℝ) K.h,
          c * (x (u - τ)).2.1 ≤ p.β * f ((x u).1, (x (u - τ)).2.1) := by
        intro τ hτ
        have hi_nn : 0 ≤ (x (u - τ)).2.1 :=
          (hx_inv (u - τ) (by linarith [hu.1, hτ.2])).2.1
        rcases eq_or_lt_of_le hi_nn with hi0 | hi_pos
        · rw [← hi0, mul_zero, hf.zero_right _ h_s_nn, mul_zero]
        · have hi_le_i₀ : (x (u - τ)).2.1 ≤ i₀ := by
            have hε_i : ε ≤ i₀ := (min_le_right _ _).trans (min_le_left _ _)
            by_cases huτ : 0 ≤ u - τ
            · have h_d := hx_stay (u - τ) huτ
              have h_di : |(x (u - τ)).2.1| < ε := by
                simpa [Prod.dist_eq, Real.dist_eq, diseaseFree] using
                  (max_lt_iff.mp (max_lt_iff.mp h_d).2).1
              linarith [abs_lt.mp h_di]
            · rw [hx_eq (show u - τ ∈ Icc (-K.h) 0 from ⟨by linarith [hu.1, hτ.2],
                le_of_not_ge huτ⟩)]
              have hη'_ε : η' ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
              dsimp [φ]; linarith
          have h_f_s : removal p + ε₀ ≤ p.β * (f ((x u).1, i₀) / i₀) := by
            have h_dist_s : dist (x u).1 s₀ < δ₁ := by
              have h1 : |(x u).1 - s₀| < ε := by
                simpa [Prod.dist_eq, Real.dist_eq, diseaseFree] using (max_lt_iff.mp hu_stay).1
              have hε_δ : ε ≤ δ₁ / 2 := min_le_left _ _
              rw [Real.dist_eq]; linarith [abs_lt.mp h1]
            have h_f_diff := hδ₁_spec h_s_nn h_dist_s
            rw [Real.dist_eq] at h_f_diff
            have h_f_low : f (s₀, i₀) - ε₀ * i₀ / p.β < f ((x u).1, i₀) := by
              linarith [abs_lt.mp h_f_diff]
            have h_mul : p.β * (f (s₀, i₀) - ε₀ * i₀ / p.β) < p.β * f ((x u).1, i₀) :=
              mul_lt_mul_of_pos_left h_f_low p.transmission_pos
            have h_eq1 : p.β * (f (s₀, i₀) - ε₀ * i₀ / p.β) = p.β * f (s₀, i₀) - ε₀ * i₀ := by
              field_simp [p.transmission_pos.ne']
            rw [h_eq1] at h_mul
            have h_eq2 : p.β * f (s₀, i₀) = (removal p + 2 * ε₀) * i₀ := by
              dsimp [ε₀]; field_simp [hi₀.ne']; ring
            rw [h_eq2] at h_mul
            rw [← mul_div_assoc, le_div_iff₀ hi₀]
            linarith
          have h_anti := hf.ratio_anti (x u).1 h_s_nn hi_pos hi₀ hi_le_i₀
          have h_c_le : c ≤ p.β * (f ((x u).1, (x (u - τ)).2.1) / (x (u - τ)).2.1) :=
            h_f_s.trans (mul_le_mul_of_nonneg_left h_anti p.transmission_pos.le)
          rw [← mul_div_assoc, le_div_iff₀ hi_pos] at h_c_le
          exact h_c_le
      have h_flow_ge : c * ∫ τ in (0 : ℝ)..K.h, K.density τ * (x (u - τ)).2.1 ≤
          flow p K f x u := by
        rw [← intervalIntegral.integral_const_mul]
        dsimp [flow]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on K.horizon_pos.le ?_ ?_ fun τ hτ => ?_
        · have h_cont_i : ContinuousOn (fun τ => (x (u - τ)).2.1) (Icc 0 K.h) :=
            (continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
              (hx_sol.1.comp (continuousOn_const.sub continuousOn_id)
                fun τ hτ => Set.mem_Ici.mpr (by linarith [hu.1, hτ.2]))
              (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _))
          exact (continuousOn_const.mul (K.continuousOn.mul h_cont_i)).intervalIntegrable_of_Icc
            K.horizon_pos.le
        · exact (continuousOn_const.mul (flow_integrand_continuousOn p K f hf x
            (hx_sol.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1]))
            (fun w hw => ⟨(hx_inv w (by linarith [hw.1])).1,
              (hx_inv w (by linarith [hw.1])).2.1⟩)
            u ⟨hu.1, le_rfl⟩)).intervalIntegrable_of_Icc K.horizon_pos.le
        · rw [mul_left_comm c, mul_left_comm p.β]
          exact mul_le_mul_of_nonneg_left (h_pt_le τ hτ) (K.nonneg τ hτ)
      have hi_u : 0 ≤ (x u).2.1 := (hx_inv u (by linarith [hu.1, K.horizon_pos])).2.1
      have h_c_diff : c - removal p = ε₀ := by dsimp [c]; ring
      nlinarith
    linarith
  -- Now contradict `Tendsto x atTop (𝓝 (diseaseFree p))`
  have h_lim := hGAS.2 x hx_int
  rw [Metric.tendsto_atTop] at h_lim
  let δ_t : ℝ := lyapDFE p K c x 0 / (2 * (1 + p.δ / (p.μ + p.δ) + c * K.h + 1))
  have hδ_t : 0 < δ_t := div_pos hV0_pos (mul_pos two_pos (by
    have h_rel : 0 ≤ p.δ / (p.μ + p.δ) := div_nonneg p.relapse_nonneg
      (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).le
    have h_ck : 0 ≤ c * K.h := mul_nonneg hc K.horizon_pos.le
    linarith))
  obtain ⟨T, hT⟩ := h_lim δ_t hδ_t
  let T' := max T 0 + K.h
  have hT'_ge : 0 ≤ T' := by linarith [le_max_right T 0, K.horizon_pos]
  have hV_le_T' : lyapDFE p K c x T' ≤ (1 + p.δ / (p.μ + p.δ) + c * K.h) * δ_t := by
    let y : ℝ → State := fun u => x (T' + u)
    have hy_cont : ContinuousOn y (Icc (-K.h) 0) :=
      hx_sol.1.comp (continuousOn_const.add continuousOn_id)
        fun u hu => Set.mem_Ici.mpr (by linarith [le_max_right T 0, hu.1])
    have hy_bd : ∀ u ∈ Icc (-K.h) 0,
        0 ≤ (y u).2.1 ∧ (y u).2.1 ≤ δ_t ∧ 0 ≤ (y u).2.2 ∧ (y u).2.2 ≤ δ_t := by
      intro u hu
      have h_ge_T : T ≤ T' + u := by linarith [le_max_left T 0, hu.1]
      have h_ge_0 : -K.h ≤ T' + u := by linarith [le_max_right T 0, hu.1, K.horizon_pos]
      have h_inv := hx_inv (T' + u) h_ge_0
      have h_d := hT (T' + u) h_ge_T
      simp only [Prod.dist_eq, Real.dist_eq, diseaseFree] at h_d
      have hi_lt : |(x (T' + u)).2.1| < δ_t := by simpa using (max_lt_iff.mp (max_lt_iff.mp
        h_d).2).1
      have hr_lt : |(x (T' + u)).2.2| < δ_t := by simpa using (max_lt_iff.mp (max_lt_iff.mp
        h_d).2).2
      exact ⟨h_inv.2.1, (le_abs_self _).trans hi_lt.le, h_inv.2.2.1, (le_abs_self _).trans hr_lt.le⟩
    have h_eq_lyap : lyapDFE p K c x T' = lyapDFE p K c y 0 := by
      dsimp [lyapDFE, y]
      rw [add_zero]
      congr 2
      refine intervalIntegral.integral_congr fun τ _ => ?_
      congr 1
      simpa [sub_eq_neg_add, add_comm] using
        (intervalIntegral.integral_comp_add_left (fun u => (x u).2.1) T'
          (a := 0 - τ) (b := 0)).symm
    rw [h_eq_lyap]
    exact lyapDFE_le_initial_bound p K hc hδ_t.le hy_cont hy_bd
  have h_small : (1 + p.δ / (p.μ + p.δ) + c * K.h) * δ_t < lyapDFE p K c x 0 := by
    have h_den : 0 < 1 + p.δ / (p.μ + p.δ) + c * K.h + 1 := by
      have h_rel : 0 ≤ p.δ / (p.μ + p.δ) := div_nonneg p.relapse_nonneg
        (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).le
      have h_ck : 0 ≤ c * K.h := mul_nonneg hc K.horizon_pos.le
      linarith
    dsimp [δ_t]
    rw [mul_div_assoc', div_lt_iff₀ (mul_pos two_pos h_den)]
    nlinarith
  linarith [hV_mono T' hT'_ge]

private lemma lyapDFE_antitone_of_le_one (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) (hR : reproductionNumber p f ≤ 1)
    {x : ℝ → State} (hx : InteriorSolution p K f x) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    lyapDFE p K (removal p) x t₂ ≤ lyapDFE p K (removal p) x t₁ := by
  let s₀ : ℝ := p.Λ / p.μ
  have hs₀ : 0 < s₀ := div_pos p.recruitment_pos p.death_pos
  have h_inv : ∀ u ≥ -K.h, 0 ≤ (x u).1 ∧ 0 ≤ (x u).2.1 ∧ 0 ≤ (x u).2.2 ∧
      (u ≥ 0 → (x u).1 + (x u).2.1 + (x u).2.2 ≤ s₀) := by
    intro u hu
    by_cases hu0 : 0 ≤ u
    · have hpi := positive_invariant p K f hf x hx.1 hx.2.1 u hu0
      exact ⟨hpi.1.le, hpi.2.1.le, hpi.2.2.1.le, fun _ => hpi.2.2.2 hx.2.2.le⟩
    · have h_adm := hx.2.1.1 u ⟨hu, le_of_not_ge hu0⟩
      exact ⟨h_adm.1, h_adm.2.1, h_adm.2.2, fun h => False.elim (hu0 h)⟩
  have h_diff := lyapDFE_diff p K f hf (removal p) x ht₁ ht₁₂
    (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith [K.horizon_pos]))))
    (fun u hu => ⟨(h_inv u hu.1).1, (h_inv u hu.1).2.1⟩)
    (fun u hu => (hx.1.2 u (ht₁.trans hu.1)).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr
      ht₁)))
  have hR_mul : p.β * sSup ((fun i => f (s₀, i) / i) '' Ioi 0) ≤ removal p := by
    have h1 := hR
    dsimp [reproductionNumber, diseaseFree] at h1
    rw [derivWithin_eq_sSup hf hs₀.le, div_le_one (removal_pos p)] at h1
    exact h1
  have h_int_np : ∫ u in t₁..t₂, (flow p K f x u - removal p * (x u).2.1 +
      removal p * ((x u).2.1 - ∫ τ in (0 : ℝ)..K.h, K.density τ * (x (u - τ)).2.1)) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg ht₁₂ fun u hu => ?_
    rw [neg_nonneg]
    have h_s_nn : 0 ≤ (x u).1 := (h_inv u (by linarith [ht₁, hu.1, K.horizon_pos])).1
    have h_s_le : (x u).1 ≤ s₀ := by
      have hsum := (h_inv u (by linarith [ht₁, hu.1, K.horizon_pos])).2.2.2 (by linarith [ht₁,
        hu.1])
      linarith [(h_inv u (by linarith [ht₁, hu.1, K.horizon_pos])).2.1,
        (h_inv u (by linarith [ht₁, hu.1, K.horizon_pos])).2.2.1]
    have h_flow_le : flow p K f x u ≤
        removal p * ∫ τ in (0 : ℝ)..K.h, K.density τ * (x (u - τ)).2.1 := by
      dsimp [flow]
      rw [← intervalIntegral.integral_const_mul (μ := volume),
      ← intervalIntegral.integral_const_mul (μ := volume)]
      refine intervalIntegral.integral_mono_on K.horizon_pos.le ?_ ?_ fun τ hτ => ?_
      · exact (continuousOn_const.mul (flow_integrand_continuousOn p K f hf x
          (hx.1.1.mono (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr (by linarith [K.horizon_pos]))))
          (fun w hw => ⟨(h_inv w hw.1).1, (h_inv w hw.1).2.1⟩)
          u ⟨by linarith [ht₁, hu.1], le_rfl⟩)).intervalIntegrable_of_Icc K.horizon_pos.le
      · have h_cont_i : ContinuousOn (fun τ => (x (u - τ)).2.1) (Icc 0 K.h) :=
          continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
            (hx.1.1.comp (continuousOn_const.sub continuousOn_id)
              fun τ hτ => Set.mem_Ici.mpr (by linarith [ht₁, hu.1, hτ.2]))
            (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
        exact (continuousOn_const.mul (K.continuousOn.mul h_cont_i)).intervalIntegrable_of_Icc
          K.horizon_pos.le
      · rw [mul_left_comm p.β, mul_left_comm (removal p)]
        refine mul_le_mul_of_nonneg_left ?_ (K.nonneg τ hτ)
        have hi_nn : 0 ≤ (x (u - τ)).2.1 := (h_inv (u - τ) (by linarith [ht₁, hu.1, hτ.2])).2.1
        rcases eq_or_lt_of_le hi_nn with hi0 | hi_pos
        · rw [← hi0, hf.zero_right _ h_s_nn, mul_zero, mul_zero]
        · have h_f_s : f ((x u).1, (x (u - τ)).2.1) ≤ f (s₀, (x (u - τ)).2.1) :=
            (hf.susceptible _ hi_pos).monotoneOn h_s_nn hs₀.le h_s_le
          have h_rat : f (s₀, (x (u - τ)).2.1) / (x (u - τ)).2.1 ≤
              sSup ((fun i => f (s₀, i) / i) '' Ioi 0) :=
            le_csSup (hf.ratio_bdd s₀ hs₀.le) ⟨_, hi_pos, rfl⟩
          have h_mul : p.β * (f (s₀, (x (u - τ)).2.1) / (x (u - τ)).2.1) ≤ removal p :=
            (mul_le_mul_of_nonneg_left h_rat p.transmission_pos.le).trans hR_mul
          rw [← mul_div_assoc, div_le_iff₀ hi_pos] at h_mul
          exact (mul_le_mul_of_nonneg_left h_f_s p.transmission_pos.le).trans h_mul
    linarith
  linarith

private lemma dfe_lyapunov_stable (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) (hR : reproductionNumber p f ≤ 1) :
    ∀ ε > 0, ∃ η > 0, ∀ x, InteriorSolution p K f x →
      (∀ t ∈ Icc (-K.h) 0, dist (x t) (diseaseFree p) < η) →
      ∀ t ≥ 0, dist (x t) (diseaseFree p) < ε := by
  intro ε hε
  let s₀ : ℝ := p.Λ / p.μ
  have hk_nn : 0 ≤ removal p := (removal_pos p).le
  let C_V : ℝ := 1 + p.δ / (p.μ + p.δ) + removal p * K.h
  have hC_V : 0 < C_V := by
    have h1 : 0 ≤ p.δ / (p.μ + p.δ) := div_nonneg p.relapse_nonneg
      (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).le
    have h2 : 0 ≤ removal p * K.h := mul_nonneg hk_nn K.horizon_pos.le
    dsimp [C_V]; linarith
  let C_r : ℝ := 1 + (p.γ / (p.μ + p.δ)) * C_V
  let C_N : ℝ := 3 + (p.c / p.μ) * C_V
  let C_s : ℝ := C_N + C_V + C_r
  have hC_s : 0 < C_s := by
    have h1 : 0 ≤ p.γ / (p.μ + p.δ) := div_nonneg p.recovery_pos.le
      (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).le
    have h2 : 0 ≤ p.c / p.μ := div_nonneg p.diseaseDeath_nonneg p.death_pos.le
    dsimp [C_s, C_N, C_r]; positivity
  refine ⟨ε / (C_s + 1), div_pos hε (by linarith), fun x hx hclose t ht => ?_⟩
  let η : ℝ := ε / (C_s + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hV0_le : lyapDFE p K (removal p) x 0 ≤ C_V * η := by
    refine lyapDFE_le_initial_bound p K hk_nn hη.le
      (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith [K.horizon_pos]))))
      fun u hu => ?_
    have h_adm := hx.2.1.1 u hu
    have h_d := hclose u hu
    simp only [Prod.dist_eq, Real.dist_eq, diseaseFree] at h_d
    have hi_lt : |(x u).2.1| < η := by simpa using (max_lt_iff.mp (max_lt_iff.mp h_d).2).1
    have hr_lt : |(x u).2.2| < η := by simpa using (max_lt_iff.mp (max_lt_iff.mp h_d).2).2
    exact ⟨h_adm.2.1, (le_abs_self _).trans hi_lt.le, h_adm.2.2, (le_abs_self _).trans hr_lt.le⟩
  have h_inv : ∀ u ≥ -K.h, 0 ≤ (x u).1 ∧ 0 ≤ (x u).2.1 ∧ 0 ≤ (x u).2.2 ∧
      (u ≥ 0 → (x u).1 + (x u).2.1 + (x u).2.2 ≤ s₀) := by
    intro u hu
    by_cases hu0 : 0 ≤ u
    · have hpi := positive_invariant p K f hf x hx.1 hx.2.1 u hu0
      exact ⟨hpi.1.le, hpi.2.1.le, hpi.2.2.1.le, fun _ => hpi.2.2.2 hx.2.2.le⟩
    · have h_adm := hx.2.1.1 u ⟨hu, le_of_not_ge hu0⟩
      exact ⟨h_adm.1, h_adm.2.1, h_adm.2.2, fun h => False.elim (hu0 h)⟩
  have hi_le : ∀ u ≥ 0, (x u).2.1 ≤ C_V * η := by
    intro u hu
    have hVu := lyapDFE_antitone_of_le_one p K f hf hR hx le_rfl hu
    have h_rel : 0 ≤ (p.δ / (p.μ + p.δ)) * (x u).2.2 := mul_nonneg (div_nonneg p.relapse_nonneg
      (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).le)
      (h_inv u (by linarith [K.horizon_pos])).2.2.1
    have h_del : 0 ≤ removal p * ∫ τ in (0 : ℝ)..K.h,
        K.density τ * ∫ v in (u - τ)..u, (x v).2.1 := by
      refine mul_nonneg hk_nn (intervalIntegral.integral_nonneg K.horizon_pos.le fun τ hτ => ?_)
      refine mul_nonneg (K.nonneg τ hτ) (intervalIntegral.integral_nonneg (by linarith [hτ.1])
        fun v hv => (h_inv v (by linarith [hu, hv.1, hτ.2])).2.1)
    have h_eq : (x u).2.1 ≤ lyapDFE p K (removal p) x u := by dsimp [lyapDFE]; linarith
    linarith
  have hr_le : (x t).2.2 ≤ C_r * η := by
    have hr_cont : ContinuousOn (fun u => (x u).2.2) (Icc 0 t) :=
      continuous_snd.continuousOn.comp (continuous_snd.continuousOn.comp
        (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith [K.horizon_pos]))))
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
    have hb_cont : ContinuousOn (fun u => p.γ * (x u).2.1) (Icc 0 t) :=
      continuousOn_const.mul (continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
        (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith [K.horizon_pos]))))
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _))
    have h_ex : 0 < p.μ + p.δ := add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg
    have hr_deriv : ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun v => (x v).2.2)
        (p.γ * (x u).2.1 - (p.μ + p.δ) * (x u).2.2) (Icc 0 t) u := by
      intro u hu
      have h_dx : HasDerivWithinAt x (field p (x u) (flow p K f x u)) (Icc 0 t) u :=
        (hx.1.2 u hu.1).mono Icc_subset_Ici_self
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u h_dx
    have h_damp := linear_damping_abs h_ex (mul_nonneg p.recovery_pos.le
      (mul_nonneg hC_V.le hη.le)) ht hr_cont hb_cont hr_deriv (fun u hu => by
        rw [abs_mul, abs_of_pos p.recovery_pos, abs_of_nonneg (h_inv u
          (by linarith [hu.1, K.horizon_pos])).2.1]
        exact mul_le_mul_of_nonneg_left (hi_le u hu.1) p.recovery_pos.le)
    have h_r0 : |(x 0).2.2| < η := by
      have h_d := hclose 0 ⟨by linarith [K.horizon_pos], le_rfl⟩
      simpa [Prod.dist_eq, Real.dist_eq, diseaseFree] using (max_lt_iff.mp (max_lt_iff.mp h_d).2).2
    have h_exp_le : Real.exp (-(p.μ + p.δ) * (t - 0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [h_ex, ht])
    have h_exp_nn : 0 ≤ Real.exp (-(p.μ + p.δ) * (t - 0)) := (Real.exp_pos _).le
    have h_rt_abs : |(x t).2.2| ≤ |(x 0).2.2| * 1 + (p.γ * (C_V * η) / (p.μ + p.δ)) * 1 := by
      refine h_damp.trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left h_exp_le (abs_nonneg _)
      · refine mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (mul_nonneg p.recovery_pos.le
          (mul_nonneg hC_V.le hη.le)) h_ex.le)
    have h_rt_nn : 0 ≤ (x t).2.2 := (h_inv t (by linarith [K.horizon_pos])).2.2.1
    rw [abs_of_nonneg h_rt_nn] at h_rt_abs
    have h_eq_cr : C_r * η = η + p.γ * (C_V * η) / (p.μ + p.δ) := by dsimp [C_r]; ring
    linarith
  have hN_le : s₀ - ((x t).1 + (x t).2.1 + (x t).2.2) ≤ C_N * η := by
    let y : ℝ → ℝ := fun u => s₀ - ((x u).1 + (x u).2.1 + (x u).2.2)
    have hy_cont : ContinuousOn y (Icc 0 t) := by
      have hx_c : ContinuousOn x (Icc 0 t) := hx.1.1.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr (neg_nonpos.mpr K.horizon_pos.le)))
      exact continuousOn_const.sub (((continuous_fst.continuousOn.comp hx_c (fun _ _ => mem_univ
        _)).add
        (continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp hx_c
          (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _))).add
        (continuous_snd.continuousOn.comp (continuous_snd.continuousOn.comp hx_c
          (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)))
    have hb_cont : ContinuousOn (fun u => p.c * (x u).2.1) (Icc 0 t) :=
      continuousOn_const.mul (continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
        (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith [K.horizon_pos]))))
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _))
    have hy_deriv : ∀ u ∈ Icc 0 t, HasDerivWithinAt y
        (p.c * (x u).2.1 - p.μ * y u) (Icc 0 t) u := by
      intro u hu
      have h_dx : HasDerivWithinAt x (field p (x u) (flow p K f x u)) (Icc 0 t) u :=
        (hx.1.2 u hu.1).mono Icc_subset_Ici_self
      have hd1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt u h_dx
      have hd2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u h_dx
      have hd3 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u h_dx
      have hd_sum := (hasDerivWithinAt_const u (Icc 0 t) s₀).sub ((hd1.add hd2).add hd3)
      exact hd_sum.congr_deriv (by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd']
        dsimp [y, field, s₀]
        field_simp [p.death_pos.ne']; ring)
    have h_damp := linear_damping_abs p.death_pos (mul_nonneg p.diseaseDeath_nonneg
      (mul_nonneg hC_V.le hη.le)) ht hy_cont hb_cont hy_deriv (fun u hu => by
        rw [abs_mul, abs_of_nonneg p.diseaseDeath_nonneg, abs_of_nonneg (h_inv u
          (by linarith [hu.1, K.horizon_pos])).2.1]
        exact mul_le_mul_of_nonneg_left (hi_le u hu.1) p.diseaseDeath_nonneg)
    have h_y0 : |y 0| ≤ 3 * η := by
      have h_d := hclose 0 ⟨by linarith [K.horizon_pos], le_rfl⟩
      simp only [Prod.dist_eq, Real.dist_eq, diseaseFree] at h_d
      have hs_lt : |(x 0).1 - s₀| < η := by simpa using (max_lt_iff.mp h_d).1
      have hi_lt : |(x 0).2.1| < η := by simpa using (max_lt_iff.mp (max_lt_iff.mp h_d).2).1
      have hr_lt : |(x 0).2.2| < η := by simpa using (max_lt_iff.mp (max_lt_iff.mp h_d).2).2
      have hy0_eq : y 0 = (s₀ - (x 0).1) - (x 0).2.1 - (x 0).2.2 := by dsimp [y]; ring
      rw [hy0_eq]
      calc |(s₀ - (x 0).1) - (x 0).2.1 - (x 0).2.2|
          ≤ |s₀ - (x 0).1| + |(x 0).2.1| + |(x 0).2.2| := by
            linarith [abs_sub ((s₀ - (x 0).1) - (x 0).2.1) (x 0).2.2,
              abs_sub (s₀ - (x 0).1) (x 0).2.1]
        _ ≤ 3 * η := by rw [abs_sub_comm]; linarith
    have h_exp_le : Real.exp (-p.μ * (t - 0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [p.death_pos, ht])
    have h_exp_nn : 0 ≤ Real.exp (-p.μ * (t - 0)) := (Real.exp_pos _).le
    have h_yt_abs : |y t| ≤ 3 * η * 1 + (p.c * (C_V * η) / p.μ) * 1 := by
      refine h_damp.trans (add_le_add ?_ ?_)
      · exact mul_le_mul h_y0 h_exp_le h_exp_nn (by linarith)
      · exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (mul_nonneg p.diseaseDeath_nonneg
          (mul_nonneg hC_V.le hη.le)) p.death_pos.le)
    have h_eq_cn : C_N * η = 3 * η + p.c * (C_V * η) / p.μ := by dsimp [C_N]; ring
    exact (le_abs_self (y t)).trans (by linarith)
  have h_inv_t := h_inv t (by linarith [K.horizon_pos])
  have h_sum_t : (x t).1 + (x t).2.1 + (x t).2.2 ≤ s₀ := h_inv_t.2.2.2 ht
  have hs_abs : |(x t).1 - s₀| ≤ C_s * η := by
    have h_s_le : (x t).1 ≤ s₀ := by linarith [h_inv_t.2.1, h_inv_t.2.2.1]
    rw [abs_of_nonpos (by linarith)]
    have hi_t := hi_le t ht
    have h_eq_cs : C_s * η = C_N * η + C_V * η + C_r * η := by dsimp [C_s]; ring
    linarith
  have hi_abs : |(x t).2.1 - 0| ≤ C_s * η := by
    rw [sub_zero, abs_of_nonneg h_inv_t.2.1]
    have h_eq_cs : C_s * η = C_N * η + C_V * η + C_r * η := by dsimp [C_s]; ring
    have h1 : 0 ≤ C_N * η := mul_nonneg (by
      dsimp [C_N]; exact add_nonneg (by norm_num) (mul_nonneg (div_nonneg p.diseaseDeath_nonneg
        p.death_pos.le) hC_V.le)) hη.le
    have h2 : 0 ≤ C_r * η := mul_nonneg (by
      dsimp [C_r]; exact add_nonneg zero_le_one (mul_nonneg (div_nonneg p.recovery_pos.le
        (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).le) hC_V.le)) hη.le
    linarith [hi_le t ht]
  have hr_abs : |(x t).2.2 - 0| ≤ C_s * η := by
    rw [sub_zero, abs_of_nonneg h_inv_t.2.2.1]
    have h_eq_cs : C_s * η = C_N * η + C_V * η + C_r * η := by dsimp [C_s]; ring
    have h1 : 0 ≤ C_N * η := mul_nonneg (by
      dsimp [C_N]; exact add_nonneg (by norm_num) (mul_nonneg (div_nonneg p.diseaseDeath_nonneg
        p.death_pos.le) hC_V.le)) hη.le
    have h2 : 0 ≤ C_V * η := mul_nonneg hC_V.le hη.le
    linarith
  have h_cs_lt : C_s * η < ε := by
    dsimp [η]; rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  simp only [Prod.dist_eq, Real.dist_eq, diseaseFree]
  rw [max_lt_iff, max_lt_iff]
  exact ⟨hs_abs.trans_lt h_cs_lt, hi_abs.trans_lt h_cs_lt, hr_abs.trans_lt h_cs_lt⟩

private lemma omega_limit_shift (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    {x : ℝ → State} (hx : InteriorSolution p K f x) :
    ∃ (y : ℝ → State) (φ : ℕ → ℕ), StrictMono φ ∧
      ContinuousOn y (Icc (-K.h) (2 * K.h + 1)) ∧
      (∀ u ∈ Icc (-K.h) (2 * K.h + 1),
        0 ≤ (y u).1 ∧ 0 ≤ (y u).2.1 ∧ 0 ≤ (y u).2.2 ∧
        (y u).1 + (y u).2.1 + (y u).2.2 ≤ p.Λ / p.μ) ∧
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ u ∈ Icc (-K.h) (2 * K.h + 1),
        dist (x (↑(φ n) + 2 * K.h + u)) (y u) < ε) ∧
      (∀ u ∈ Icc 0 (2 * K.h + 1),
        HasDerivWithinAt y (field p (y u) (flow p K f y u)) (Icc 0 (2 * K.h + 1)) u) := by
  let s₀ : ℝ := p.Λ / p.μ
  have hs₀ : 0 < s₀ := div_pos p.recruitment_pos p.death_pos
  let α := Icc (-K.h) (2 * K.h + 1)
  have : CompactSpace α := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set State := Icc 0 s₀ ×ˢ (Icc 0 s₀ ×ˢ Icc 0 s₀)
  have hS_cpt : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hx_S : ∀ t ≥ 0, x t ∈ S := by
    intro t ht
    have hpi := positive_invariant p K f hf x hx.1 hx.2.1 t ht
    have hsum := hpi.2.2.2 hx.2.2.le
    exact ⟨⟨hpi.1.le, by linarith [hpi.2.1, hpi.2.2.1]⟩,
      ⟨hpi.2.1.le, by linarith [hpi.1, hpi.2.2.1]⟩,
      ⟨hpi.2.2.1.le, by linarith [hpi.1, hpi.2.1]⟩⟩
  obtain ⟨M_f, hM_f⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (hf.continuousOn.mono (prod_mono Icc_subset_Ici_self Icc_subset_Ici_self))
  let M_f' : ℝ := max M_f 0
  have hM_f' : 0 ≤ M_f' := le_max_right _ _
  have h_ex_nn : 0 ≤ p.μ + p.δ := add_nonneg p.death_pos.le p.relapse_nonneg
  have h_ex_i_nn : 0 ≤ p.μ + p.c + p.γ :=
    add_nonneg (add_nonneg p.death_pos.le p.diseaseDeath_nonneg) p.recovery_pos.le
  have h_flow_bd : ∀ v ≥ K.h, |flow p K f x v| ≤ p.β * M_f' := by
    intro v hv
    have hv0 : 0 ≤ v := by linarith [K.horizon_pos]
    have hv_S := hx_S v hv0
    have h_fl_nn : 0 ≤ flow p K f x v := by
      refine mul_nonneg p.transmission_pos.le (intervalIntegral.integral_nonneg K.horizon_pos.le
        fun τ hτ => mul_nonneg (K.nonneg τ hτ) (hf.nonneg _ hv_S.1.1 _ ?_))
      exact (hx_S (v - τ) (by linarith [hv, hτ.2])).2.1.1
    rw [abs_of_nonneg h_fl_nn]
    dsimp [flow]
    have h_int_fl : ∫ τ in (0 : ℝ)..K.h, K.density τ * f ((x v).1, (x (v - τ)).2.1) ≤
        ∫ τ in (0 : ℝ)..K.h, K.density τ * M_f' := by
      refine intervalIntegral.integral_mono_on K.horizon_pos.le ?_
        ((K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc K.horizon_pos.le)
        fun τ hτ => mul_le_mul_of_nonneg_left ?_ (K.nonneg τ hτ)
      · exact (flow_integrand_continuousOn p K f hf x
          (hx.1.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1]))
          (fun w hw => by
            by_cases hw0 : 0 ≤ w
            · exact ⟨(hx_S w hw0).1.1, (hx_S w hw0).2.1.1⟩
            · have ha := hx.2.1.1 w ⟨by linarith [hw.1], le_of_not_ge hw0⟩
              exact ⟨ha.1, ha.2.1⟩)
          v ⟨hv0, le_rfl⟩).intervalIntegrable_of_Icc K.horizon_pos.le
      · exact (hM_f ⟨((x v).1, (x (v - τ)).2.1),
          ⟨hv_S.1, (hx_S (v - τ) (by linarith [hv, hτ.2])).2.1⟩, rfl⟩).trans (le_max_left _ _)
    have h_eq_mf : ∫ τ in (0 : ℝ)..K.h, K.density τ * M_f' = M_f' := by
      rw [intervalIntegral.integral_mul_const, K.normalized, one_mul]
    rw [h_eq_mf] at h_int_fl
    exact mul_le_mul_of_nonneg_left h_int_fl p.transmission_pos.le
  let M_fld : ℝ := max (p.Λ + p.μ * s₀ + p.β * M_f')
    (max (p.β * M_f' + (p.μ + p.c + p.γ) * s₀ + p.δ * s₀) (p.γ * s₀ + (p.μ + p.δ) * s₀))
  have hM_fld : 0 ≤ M_fld := by
    have h1 : 0 ≤ p.Λ + p.μ * s₀ + p.β * M_f' :=
      add_nonneg (add_nonneg p.recruitment_pos.le (mul_nonneg p.death_pos.le hs₀.le))
        (mul_nonneg p.transmission_pos.le hM_f')
    exact h1.trans (le_max_left _ _)
  have h_fld_bd : ∀ v ≥ K.h, ‖field p (x v) (flow p K f x v)‖ ≤ M_fld := by
    intro v hv
    have hv_S := hx_S v (by linarith [K.horizon_pos])
    have hfb := h_flow_bd v hv
    have h1 : |p.Λ - p.μ * (x v).1 - flow p K f x v| ≤ p.Λ + p.μ * s₀ + p.β * M_f' := by
      have h_s1 : |p.μ * (x v).1| ≤ p.μ * s₀ := by
        rw [abs_of_nonneg (mul_nonneg p.death_pos.le hv_S.1.1)]
        exact mul_le_mul_of_nonneg_left hv_S.1.2 p.death_pos.le
      calc |p.Λ - p.μ * (x v).1 - flow p K f x v|
          ≤ |p.Λ - p.μ * (x v).1| + |flow p K f x v| := abs_sub _ _
        _ ≤ |p.Λ| + |p.μ * (x v).1| + |flow p K f x v| := by linarith [abs_sub p.Λ (p.μ * (x v).1)]
        _ ≤ p.Λ + p.μ * s₀ + p.β * M_f' := by rw [abs_of_pos p.recruitment_pos]; linarith
    have h2 : |flow p K f x v - (p.μ + p.c + p.γ) * (x v).2.1 + p.δ * (x v).2.2| ≤
        p.β * M_f' + (p.μ + p.c + p.γ) * s₀ + p.δ * s₀ := by
      have h_i1 : |(p.μ + p.c + p.γ) * (x v).2.1| ≤ (p.μ + p.c + p.γ) * s₀ := by
        rw [abs_of_nonneg (mul_nonneg h_ex_i_nn hv_S.2.1.1)]
        exact mul_le_mul_of_nonneg_left hv_S.2.1.2 h_ex_i_nn
      have h_r1 : |p.δ * (x v).2.2| ≤ p.δ * s₀ := by
        rw [abs_of_nonneg (mul_nonneg p.relapse_nonneg hv_S.2.2.1)]
        exact mul_le_mul_of_nonneg_left hv_S.2.2.2 p.relapse_nonneg
      calc |flow p K f x v - (p.μ + p.c + p.γ) * (x v).2.1 + p.δ * (x v).2.2|
          ≤ |flow p K f x v - (p.μ + p.c + p.γ) * (x v).2.1| + |p.δ * (x v).2.2| := abs_add_le _ _
        _ ≤ |flow p K f x v| + |(p.μ + p.c + p.γ) * (x v).2.1| + |p.δ * (x v).2.2| := by
            linarith [abs_sub (flow p K f x v) ((p.μ + p.c + p.γ) * (x v).2.1)]
        _ ≤ p.β * M_f' + (p.μ + p.c + p.γ) * s₀ + p.δ * s₀ := by linarith
    have h3 : |p.γ * (x v).2.1 - (p.μ + p.δ) * (x v).2.2| ≤ p.γ * s₀ + (p.μ + p.δ) * s₀ := by
      have h_i1 : |p.γ * (x v).2.1| ≤ p.γ * s₀ := by
        rw [abs_of_nonneg (mul_nonneg p.recovery_pos.le hv_S.2.1.1)]
        exact mul_le_mul_of_nonneg_left hv_S.2.1.2 p.recovery_pos.le
      have h_r1 : |(p.μ + p.δ) * (x v).2.2| ≤ (p.μ + p.δ) * s₀ := by
        rw [abs_of_nonneg (mul_nonneg h_ex_nn hv_S.2.2.1)]
        exact mul_le_mul_of_nonneg_left hv_S.2.2.2 h_ex_nn
      calc |p.γ * (x v).2.1 - (p.μ + p.δ) * (x v).2.2|
          ≤ |p.γ * (x v).2.1| + |(p.μ + p.δ) * (x v).2.2| := abs_sub _ _
        _ ≤ p.γ * s₀ + (p.μ + p.δ) * s₀ := by linarith
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (h1.trans (le_max_left _ _))
      (max_le (h2.trans ((le_max_left _ _).trans (le_max_right _ _)))
        (h3.trans ((le_max_right _ _).trans (le_max_right _ _))))
  let y_cm : ℕ → C(α, State) := fun n =>
    ⟨fun u => x (↑n + 2 * K.h + (u : ℝ)), by
      have h_add : ContinuousOn (fun u : ℝ => ↑n + 2 * K.h + u) α :=
        continuousOn_const.add continuousOn_id
      exact (hx.1.1.comp h_add fun u hu => by
        dsimp [α] at hu
        exact Set.mem_Ici.mpr
          (by linarith [hu.1, K.horizon_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ ↑n)])).comp_continuous
        continuous_subtype_val fun u => u.2⟩
  let y_bcf : ℕ → BoundedContinuousFunction α State :=
    fun n => BoundedContinuousFunction.mkOfCompact (y_cm n)
  have h_mem : ∀ g ∈ Set.range y_bcf, ∀ u : α, g u ∈ S := by
    rintro _ ⟨n, rfl⟩ u
    exact hx_S (↑n + 2 * K.h + (u : ℝ)) (by linarith [u.2.1, K.horizon_pos])
  have h_lip : ∀ n : ℕ, ∀ u₁ u₂ : α, dist (y_bcf n u₁) (y_bcf n u₂) ≤ M_fld * dist u₁ u₂ := by
    intro n
    suffices h_le : ∀ u₁ u₂ : α, (u₁ : ℝ) ≤ (u₂ : ℝ) →
        dist (y_bcf n u₁) (y_bcf n u₂) ≤ M_fld * dist u₁ u₂ by
      intro u₁ u₂
      rcases le_total (u₁ : ℝ) (u₂ : ℝ) with h | h
      · exact h_le u₁ u₂ h
      · rw [dist_comm, dist_comm u₁ u₂]
        exact h_le u₂ u₁ h
    intro u₁ u₂ h_le
    let a : ℝ := ↑n + 2 * K.h + (u₁ : ℝ)
    let b : ℝ := ↑n + 2 * K.h + (u₂ : ℝ)
    have ha0 : 0 ≤ a := by dsimp [a]; linarith [u₁.2.1, K.horizon_pos]
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have h_flow_c : ContinuousOn (fun v => flow p K f x v) (Icc a b) :=
      flow_continuousOn_Icc p K f hf x ha0 hab
        (hx.1.1.mono Icc_subset_Ici_self)
        (fun w hw => by
          by_cases hw0 : 0 ≤ w
          · exact ⟨(hx_S w hw0).1.1, (hx_S w hw0).2.1.1⟩
          · have ha_w := hx.2.1.1 w ⟨hw.1, le_of_not_ge hw0⟩
            exact ⟨ha_w.1, ha_w.2.1⟩)
    have h_fld_c : ContinuousOn (fun v => field p (x v) (flow p K f x v)) (Icc a b) := by
      have hx_c : ContinuousOn x (Icc a b) := hx.1.1.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr (neg_nonpos.mpr K.horizon_pos.le |>.trans ha0)))
      have h1 := continuous_fst.continuousOn.comp hx_c (fun _ _ => mem_univ _)
      have h2 := continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp hx_c
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
      have h3 := continuous_snd.continuousOn.comp (continuous_snd.continuousOn.comp hx_c
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
      exact ((continuousOn_const.sub (continuousOn_const.mul h1)).sub h_flow_c).prodMk
        (((h_flow_c.sub (continuousOn_const.mul h2)).add (continuousOn_const.mul h3)).prodMk
          ((continuousOn_const.mul h2).sub (continuousOn_const.mul h3)))
    have h_eq : x b - x a = ∫ v in a..b, field p (x v) (flow p K f x v) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (hx.1.1.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr ((neg_nonpos.mpr K.horizon_pos.le).trans ha0))))
        (fun v hv => (hx.1.2 v (ha0.trans hv.1.le)).hasDerivAt
          (Filter.mem_of_superset (Icc_mem_nhds hv.1 hv.2)
            (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha0))))
        (h_fld_c.intervalIntegrable_of_Icc hab)).symm
    have h_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := M_fld) fun v hv => by
        rw [uIoc_of_le hab] at hv
        exact h_fld_bd v (by dsimp [a] at hv; linarith [hv.1, u₁.2.1, K.horizon_pos])
    rw [← h_eq] at h_norm
    change dist (x a) (x b) ≤ M_fld * dist u₁ u₂
    rw [dist_comm (x a) (x b), dist_eq_norm, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (by linarith), neg_sub]
    calc ‖x b - x a‖ ≤ M_fld * |b - a| := h_norm
      _ = M_fld * ((u₂ : ℝ) - (u₁ : ℝ)) := by
          dsimp [a, b]; rw [abs_of_nonneg (by linarith)]; ring_nf
  have h_eq : Equicontinuous (fun (g : Set.range y_bcf) => (g : α → State)) := by
    intro u₁ s hs
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_uniformity_dist.mp hs
    refine Metric.mem_nhds_iff.mpr
      ⟨ε / (M_fld + 1), div_pos hε (by linarith), fun u₂ hu g => hεs ?_⟩
    rcases g with ⟨_, ⟨n, rfl⟩⟩
    rw [dist_comm]
    have hu' : dist u₁ u₂ < ε / (M_fld + 1) := by simpa [dist_comm] using Metric.mem_ball.mp hu
    calc dist (y_bcf n u₂) (y_bcf n u₁) ≤ M_fld * dist u₂ u₁ := h_lip n u₂ u₁
      _ ≤ M_fld * (ε / (M_fld + 1)) :=
        mul_le_mul_of_nonneg_left (by simpa [dist_comm] using hu'.le) hM_fld
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have h_cpt := BoundedContinuousFunction.arzela_ascoli S hS_cpt (Set.range y_bcf)
    (fun g u hg => h_mem g hg u) h_eq
  obtain ⟨y₀, hy₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    h_cpt.isSeqCompact (fun n => subset_closure ⟨n, rfl⟩)
  let y : ℝ → State := fun u => if hu : u ∈ α then y₀ ⟨u, hu⟩ else diseaseFree p
  have hy_cont : ContinuousOn y α := by
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuous_iff.mp y₀.continuous ⟨u, hu⟩ ε hε
    exact ⟨δ, hδ, fun v hv hvu => by simpa [y, hu, hv] using hδ_spec ⟨v, hv⟩ hvu⟩
  have hy_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ u ∈ α,
      dist (x (↑(φ n) + 2 * K.h + u)) (y u) < ε := by
    intro ε hε
    rw [Metric.tendsto_atTop] at hφ_lim
    obtain ⟨N, hN⟩ := hφ_lim ε hε
    refine ⟨N, fun n hn u hu => ?_⟩
    have h_dist := (BoundedContinuousFunction.dist_coe_le_dist ⟨u, hu⟩).trans_lt (hN n hn)
    simpa [y, hu, y_bcf, y_cm] using h_dist
  have hy_inv : ∀ u ∈ α, 0 ≤ (y u).1 ∧ 0 ≤ (y u).2.1 ∧ 0 ≤ (y u).2.2 ∧
      (y u).1 + (y u).2.1 + (y u).2.2 ≤ s₀ := by
    intro u hu
    have h_lim_u : Tendsto (fun n => x (↑(φ n) + 2 * K.h + u)) atTop (𝓝 (y u)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hy_unif ε hε
      exact ⟨N, fun n hn => hN n hn u hu⟩
    have h1 : ∀ n, 0 ≤ (x (↑(φ n) + 2 * K.h + u)).1 := fun n =>
      (hx_S _ (by linarith [hu.1, K.horizon_pos])).1.1
    have h2 : ∀ n, 0 ≤ (x (↑(φ n) + 2 * K.h + u)).2.1 := fun n =>
      (hx_S _ (by linarith [hu.1, K.horizon_pos])).2.1.1
    have h3 : ∀ n, 0 ≤ (x (↑(φ n) + 2 * K.h + u)).2.2 := fun n =>
      (hx_S _ (by linarith [hu.1, K.horizon_pos])).2.2.1
    have h4 : ∀ n, (x (↑(φ n) + 2 * K.h + u)).1 + (x (↑(φ n) + 2 * K.h + u)).2.1 +
        (x (↑(φ n) + 2 * K.h + u)).2.2 ≤ s₀ := fun n =>
      (positive_invariant p K f hf x hx.1 hx.2.1 _
        (by linarith [hu.1, K.horizon_pos])).2.2.2 hx.2.2.le
    refine ⟨ge_of_tendsto (continuous_fst.continuousAt.tendsto.comp h_lim_u)
        (Eventually.of_forall h1),
      ge_of_tendsto (continuous_fst.continuousAt.comp continuous_snd.continuousAt |>.tendsto.comp
        h_lim_u) (Eventually.of_forall h2),
      ge_of_tendsto (continuous_snd.continuousAt.comp continuous_snd.continuousAt |>.tendsto.comp
        h_lim_u) (Eventually.of_forall h3),
      le_of_tendsto (((continuous_fst.continuousAt.add (continuous_fst.continuousAt.comp
        continuous_snd.continuousAt)).add (continuous_snd.continuousAt.comp
          continuous_snd.continuousAt)).tendsto.comp h_lim_u) (Eventually.of_forall h4)⟩
  -- Integral equation for `y` on `[0, 2 * K.h + 1]`
  have hy_int_eq : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 2 * K.h + 1 →
      y t₂ - y t₁ = ∫ v in t₁..t₂, field p (y v) (flow p K f y v) := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂
    have ht₁_α : t₁ ∈ α := ⟨by linarith [K.horizon_pos], by linarith⟩
    have ht₂_α : t₂ ∈ α := ⟨by linarith [K.horizon_pos], ht₂⟩
    have hf_uc : UniformContinuousOn f (Icc 0 s₀ ×ˢ Icc 0 s₀) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (hf.continuousOn.mono (prod_mono Icc_subset_Ici_self Icc_subset_Ici_self))
    -- Show uniform convergence of `field p (y_n v) (flow p K f y_n v)` to `field p (y v) (flow p K
    -- f y v)`
    have h_lim_lhs : Tendsto (fun n => x (↑(φ n) + 2 * K.h + t₂) - x (↑(φ n) + 2 * K.h + t₁))
        atTop (𝓝 (y t₂ - y t₁)) := by
      have h1 : Tendsto (fun n => x (↑(φ n) + 2 * K.h + t₁)) atTop (𝓝 (y t₁)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := hy_unif ε hε
        exact ⟨N, fun n hn => hN n hn t₁ ht₁_α⟩
      have h2 : Tendsto (fun n => x (↑(φ n) + 2 * K.h + t₂)) atTop (𝓝 (y t₂)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := hy_unif ε hε
        exact ⟨N, fun n hn => hN n hn t₂ ht₂_α⟩
      exact h2.sub h1
    have h_lim_rhs : Tendsto (fun n => x (↑(φ n) + 2 * K.h + t₂) - x (↑(φ n) + 2 * K.h + t₁))
        atTop (𝓝 (∫ v in t₁..t₂, field p (y v) (flow p K f y v))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let C_len : ℝ := max (t₂ - t₁) 1
      let ε₁ : ℝ := ε / (2 * C_len * (1 + p.μ + p.β + p.c + p.γ + p.δ + 1))
      have h_pos_sum : 0 < 1 + p.μ + p.β + p.c + p.γ + p.δ + 1 := by
        linarith [p.death_pos, p.transmission_pos, p.diseaseDeath_nonneg, p.recovery_pos,
          p.relapse_nonneg]
      have hε₁ : 0 < ε₁ := div_pos hε (mul_pos (mul_pos two_pos
        (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) h_pos_sum)
      rw [Metric.uniformContinuousOn_iff] at hf_uc
      obtain ⟨δ_f, hδ_f, hδ_f_spec⟩ := hf_uc ε₁ hε₁
      let δ_y : ℝ := min δ_f ε₁
      have hδ_y : 0 < δ_y := lt_min hδ_f hε₁
      obtain ⟨N, hN⟩ := hy_unif δ_y hδ_y
      refine ⟨N, fun n hn => ?_⟩
      let a : ℝ := ↑(φ n) + 2 * K.h + t₁
      let b : ℝ := ↑(φ n) + 2 * K.h + t₂
      have ha_pos : 0 < a := by
        linarith [K.horizon_pos, (Nat.cast_nonneg (φ n) : (0 : ℝ) ≤ ↑(φ n))]
      have ha0 : 0 ≤ a := ha_pos.le
      have hab : a ≤ b := by linarith
      have h_fld_c : ContinuousOn (fun v => field p (x v) (flow p K f x v)) (Icc a b) := by
        have h_fl_c := flow_continuousOn_Icc p K f hf x ha0 hab
          (hx.1.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1]))
          (fun w hw => by
            by_cases hw0 : 0 ≤ w
            · exact ⟨(hx_S w hw0).1.1, (hx_S w hw0).2.1.1⟩
            · have ha_w := hx.2.1.1 w ⟨by linarith [hw.1], le_of_not_ge hw0⟩
              exact ⟨ha_w.1, ha_w.2.1⟩)
        have hx_c : ContinuousOn x (Icc a b) :=
          hx.1.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1, ha0, K.horizon_pos])
        have h1 := continuous_fst.continuousOn.comp hx_c (fun _ _ => mem_univ _)
        have h2 := continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp hx_c
          (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
        have h3 := continuous_snd.continuousOn.comp (continuous_snd.continuousOn.comp hx_c
          (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
        exact ((continuousOn_const.sub (continuousOn_const.mul h1)).sub h_fl_c).prodMk
          (((h_fl_c.sub (continuousOn_const.mul h2)).add (continuousOn_const.mul h3)).prodMk
            ((continuousOn_const.mul h2).sub (continuousOn_const.mul h3)))
      have h_eq_n : x b - x a =
          ∫ v in t₁..t₂, field p (x (↑(φ n) + 2 * K.h + v))
            (flow p K f x (↑(φ n) + 2 * K.h + v)) := by
        have h_ab : x b - x a = ∫ v in a..b, field p (x v) (flow p K f x v) :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
            (hx.1.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1, ha0, K.horizon_pos]))
            (fun v hv => (hx.1.2 v (ha0.trans hv.1.le)).hasDerivAt
              (Ici_mem_nhds (a := 0) (ha_pos.trans hv.1)))
            (h_fld_c.intervalIntegrable_of_Icc hab)).symm
        rw [h_ab]
        simpa [a, b, add_comm, add_left_comm, add_assoc] using
          (intervalIntegral.integral_comp_add_left
            (fun v => field p (x v) (flow p K f x v)) (↑(φ n) + 2 * K.h)
            (a := t₁) (b := t₂)).symm
      have hy_fl_c : ContinuousOn (fun v => flow p K f y v) (Icc t₁ t₂) :=
        flow_continuousOn_Icc p K f hf y ht₁ ht₁₂
          (hy_cont.mono (Icc_subset_Icc (by linarith [K.horizon_pos, ht₁]) ht₂))
          (fun w hw => ⟨(hy_inv w ⟨by linarith [hw.1, ht₁], by linarith [hw.2, ht₂]⟩).1,
            (hy_inv w ⟨by linarith [hw.1, ht₁], by linarith [hw.2, ht₂]⟩).2.1⟩)
      have hy_fld_c : ContinuousOn (fun v => field p (y v) (flow p K f y v)) (Icc t₁ t₂) := by
        have hy_c : ContinuousOn y (Icc t₁ t₂) :=
          hy_cont.mono (Icc_subset_Icc (by linarith [K.horizon_pos, ht₁]) ht₂)
        have h1 := continuous_fst.continuousOn.comp hy_c (fun _ _ => mem_univ _)
        have h2 := continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp hy_c
          (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
        have h3 := continuous_snd.continuousOn.comp (continuous_snd.continuousOn.comp hy_c
          (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
        exact ((continuousOn_const.sub (continuousOn_const.mul h1)).sub hy_fl_c).prodMk
          (((hy_fl_c.sub (continuousOn_const.mul h2)).add (continuousOn_const.mul h3)).prodMk
            ((continuousOn_const.mul h2).sub (continuousOn_const.mul h3)))
      have h_int_n : IntervalIntegrable (fun v => field p (x (↑(φ n) + 2 * K.h + v))
          (flow p K f x (↑(φ n) + 2 * K.h + v))) volume t₁ t₂ := by
        have := (h_fld_c.intervalIntegrable_of_Icc hab).comp_add_left (↑(φ n) + 2 * K.h)
        simpa [a, b, add_comm, add_left_comm, add_assoc] using this
      rw [dist_eq_norm, h_eq_n, ← intervalIntegral.integral_sub h_int_n
        (hy_fld_c.intervalIntegrable_of_Icc ht₁₂)]
      have h_pt_diff : ∀ v ∈ Icc t₁ t₂,
          ‖field p (x (↑(φ n) + 2 * K.h + v)) (flow p K f x (↑(φ n) + 2 * K.h + v)) -
            field p (y v) (flow p K f y v)‖ ≤
            ε₁ * (1 + p.μ + p.β + p.c + p.γ + p.δ + 1) := by
        intro v hv
        have hv_α : v ∈ α := ⟨by linarith [hv.1, K.horizon_pos], by linarith [hv.2]⟩
        have h_dv := hN n hn v hv_α
        have h_d1 : |(x (↑(φ n) + 2 * K.h + v)).1 - (y v).1| < δ_y := by
          simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp h_dv).1
        have h_d2 : |(x (↑(φ n) + 2 * K.h + v)).2.1 - (y v).2.1| < δ_y := by
          simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_dv).2).1
        have h_d3 : |(x (↑(φ n) + 2 * K.h + v)).2.2 - (y v).2.2| < δ_y := by
          simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_dv).2).2
        have h_fl_diff : |flow p K f x (↑(φ n) + 2 * K.h + v) - flow p K f y v| ≤ p.β * ε₁ := by
          dsimp [flow]
          rw [← mul_sub, abs_mul, abs_of_pos p.transmission_pos]
          refine mul_le_mul_of_nonneg_left ?_ p.transmission_pos.le
          have h_ic1 := flow_integrand_continuousOn p K f hf x
            (hx.1.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1]))
            (fun w hw => by
              by_cases hw0 : 0 ≤ w
              · exact ⟨(hx_S w hw0).1.1, (hx_S w hw0).2.1.1⟩
              · have ha_w := hx.2.1.1 w ⟨by linarith [hw.1], le_of_not_ge hw0⟩
                exact ⟨ha_w.1, ha_w.2.1⟩)
            (↑(φ n) + 2 * K.h + v) ⟨by linarith [hv.1], le_rfl⟩
          have h_ic2 := flow_integrand_continuousOn p K f hf y
            (hy_cont.mono (Icc_subset_Icc_right (by linarith [hv.2])))
            (fun w hw => ⟨(hy_inv w ⟨hw.1, by linarith [hw.2, hv.2]⟩).1,
              (hy_inv w ⟨hw.1, by linarith [hw.2, hv.2]⟩).2.1⟩)
            v ⟨by linarith [hv.1, K.horizon_pos], le_rfl⟩
          have h_sub := intervalIntegral.integral_sub
            (h_ic1.intervalIntegrable_of_Icc (μ := volume) K.horizon_pos.le)
            (h_ic2.intervalIntegrable_of_Icc (μ := volume) K.horizon_pos.le)
          rw [← h_sub]
          have h_nrm : ‖∫ τ in (0 : ℝ)..K.h, (K.density τ * f ((x (↑(φ n) + 2 * K.h + v)).1,
              (x (↑(φ n) + 2 * K.h + v - τ)).2.1) - K.density τ * f ((y v).1, (y (v - τ)).2.1))‖ ≤
            ∫ τ in (0 : ℝ)..K.h, ‖K.density τ * f ((x (↑(φ n) + 2 * K.h + v)).1,
              (x (↑(φ n) + 2 * K.h + v - τ)).2.1) - K.density τ * f ((y v).1, (y (v - τ)).2.1)‖ :=
          intervalIntegral.norm_integral_le_integral_norm K.horizon_pos.le
          have h_mono : ∫ τ in (0 : ℝ)..K.h, ‖K.density τ * f ((x (↑(φ n) + 2 * K.h + v)).1,
              (x (↑(φ n) + 2 * K.h + v - τ)).2.1) - K.density τ * f ((y v).1, (y (v - τ)).2.1)‖ ≤
              ∫ τ in (0 : ℝ)..K.h, K.density τ * ε₁ := by
            refine intervalIntegral.integral_mono_on K.horizon_pos.le
              ((h_ic1.sub h_ic2).norm.intervalIntegrable_of_Icc K.horizon_pos.le)
              ((K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc K.horizon_pos.le)
              fun τ hτ => ?_
            have hvτ_α : v - τ ∈ α := ⟨by linarith [hv.1, hτ.2], by linarith [hv.2, hτ.1]⟩
            have h_dvτ := hN n hn (v - τ) hvτ_α
            have h_d2τ : |(x (↑(φ n) + 2 * K.h + (v - τ))).2.1 - (y (v - τ)).2.1| < δ_y := by
              simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_dvτ).2).1
            have h_prod_d : dist ((x (↑(φ n) + 2 * K.h + v)).1,
                (x (↑(φ n) + 2 * K.h + v - τ)).2.1) ((y v).1, (y (v - τ)).2.1) < δ_f := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
              refine ⟨h_d1.trans_le (min_le_left _ _), ?_⟩
              simpa [add_sub_assoc] using h_d2τ.trans_le (min_le_left _ _)
            have h_sx := (hx_S (↑(φ n) + 2 * K.h + v) (by linarith [hv.1, K.horizon_pos])).1
            have h_ix := (hx_S (↑(φ n) + 2 * K.h + v - τ)
              (by linarith [hv.1, hτ.2, K.horizon_pos])).2.1
            have h_sy := hy_inv v hv_α
            have h_iy := hy_inv (v - τ) hvτ_α
            have h_sy_i : (y v).1 ∈ Icc 0 s₀ := ⟨h_sy.1, by linarith [h_sy.2.1, h_sy.2.2.1]⟩
            have h_iy_i : (y (v - τ)).2.1 ∈ Icc 0 s₀ :=
              ⟨h_iy.2.1, by linarith [h_iy.1, h_iy.2.2.1]⟩
            have h_fd := (hδ_f_spec _ ⟨h_sx, h_ix⟩ _ ⟨h_sy_i, h_iy_i⟩ h_prod_d).le
            rw [Real.dist_eq] at h_fd
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (K.nonneg τ hτ)]
            exact mul_le_mul_of_nonneg_left h_fd (K.nonneg τ hτ)
          rw [intervalIntegral.integral_mul_const, K.normalized, one_mul] at h_mono
          rw [Real.norm_eq_abs] at h_nrm
          exact h_nrm.trans h_mono
        have h_d1' : |(x (↑(φ n) + 2 * K.h + v)).1 - (y v).1| ≤ ε₁ :=
          h_d1.le.trans (min_le_right _ _)
        have h_d2' : |(x (↑(φ n) + 2 * K.h + v)).2.1 - (y v).2.1| ≤ ε₁ :=
          h_d2.le.trans (min_le_right _ _)
        have h_d3' : |(x (↑(φ n) + 2 * K.h + v)).2.2 - (y v).2.2| ≤ ε₁ :=
          h_d3.le.trans (min_le_right _ _)
        rw [Prod.norm_def, Prod.norm_def]
        simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, field]
        refine max_le ?_ (max_le ?_ ?_)
        · have h_e : (p.Λ - p.μ * (x (↑(φ n) + 2 * K.h + v)).1 -
              flow p K f x (↑(φ n) + 2 * K.h + v)) - (p.Λ - p.μ * (y v).1 - flow p K f y v) =
              -p.μ * ((x (↑(φ n) + 2 * K.h + v)).1 - (y v).1) -
                (flow p K f x (↑(φ n) + 2 * K.h + v) - flow p K f y v) := by ring
          rw [h_e]
          calc |-p.μ * ((x (↑(φ n) + 2 * K.h + v)).1 - (y v).1) -
                (flow p K f x (↑(φ n) + 2 * K.h + v) - flow p K f y v)|
              ≤ p.μ * |(x (↑(φ n) + 2 * K.h + v)).1 - (y v).1| +
                  |flow p K f x (↑(φ n) + 2 * K.h + v) - flow p K f y v| := by
                have := abs_sub (-p.μ * ((x (↑(φ n) + 2 * K.h + v)).1 - (y v).1))
                  (flow p K f x (↑(φ n) + 2 * K.h + v) - flow p K f y v)
                rwa [abs_mul, abs_neg, abs_of_pos p.death_pos] at this
            _ ≤ p.μ * ε₁ + p.β * ε₁ := by
                linarith [mul_le_mul_of_nonneg_left h_d1' p.death_pos.le]
            _ ≤ ε₁ * (1 + p.μ + p.β + p.c + p.γ + p.δ + 1) := by
                nlinarith [p.recruitment_pos, p.death_pos, p.transmission_pos,
                p.diseaseDeath_nonneg,
                  p.recovery_pos, p.relapse_nonneg]
        · have h_e : (flow p K f x (↑(φ n) + 2 * K.h + v) -
              (p.μ + p.c + p.γ) * (x (↑(φ n) + 2 * K.h + v)).2.1 +
              p.δ * (x (↑(φ n) + 2 * K.h + v)).2.2) -
              (flow p K f y v - (p.μ + p.c + p.γ) * (y v).2.1 + p.δ * (y v).2.2) =
              (flow p K f x (↑(φ n) + 2 * K.h + v) - flow p K f y v) -
                (p.μ + p.c + p.γ) * ((x (↑(φ n) + 2 * K.h + v)).2.1 - (y v).2.1) +
                p.δ * ((x (↑(φ n) + 2 * K.h + v)).2.2 - (y v).2.2) := by ring
          rw [h_e]
          calc |flow p K f x (↑(φ n) + 2 * K.h + v) - flow p K f y v -
                (p.μ + p.c + p.γ) * ((x (↑(φ n) + 2 * K.h + v)).2.1 - (y v).2.1) +
                p.δ * ((x (↑(φ n) + 2 * K.h + v)).2.2 - (y v).2.2)|
              ≤ |flow p K f x (↑(φ n) + 2 * K.h + v) - flow p K f y v| +
                  (p.μ + p.c + p.γ) * |(x (↑(φ n) + 2 * K.h + v)).2.1 - (y v).2.1| +
                  p.δ * |(x (↑(φ n) + 2 * K.h + v)).2.2 - (y v).2.2| := by
                have h_t1 := abs_add_le
                  (flow p K f x (↑(φ n) + 2 * K.h + v) - flow p K f y v -
                    (p.μ + p.c + p.γ) * ((x (↑(φ n) + 2 * K.h + v)).2.1 - (y v).2.1))
                  (p.δ * ((x (↑(φ n) + 2 * K.h + v)).2.2 - (y v).2.2))
                have h_t2 := abs_sub (flow p K f x (↑(φ n) + 2 * K.h + v) - flow p K f y v)
                  ((p.μ + p.c + p.γ) * ((x (↑(φ n) + 2 * K.h + v)).2.1 - (y v).2.1))
                have h_μcγ : 0 ≤ p.μ + p.c + p.γ := by
                  linarith [p.death_pos, p.diseaseDeath_nonneg, p.recovery_pos]
                rw [abs_mul, abs_of_nonneg h_μcγ] at h_t2
                rw [abs_mul, abs_of_nonneg p.relapse_nonneg] at h_t1
                linarith
            _ ≤ p.β * ε₁ + (p.μ + p.c + p.γ) * ε₁ + p.δ * ε₁ := by
                linarith [mul_le_mul_of_nonneg_left h_d2' (by positivity : 0 ≤ p.μ + p.c + p.γ),
                  mul_le_mul_of_nonneg_left h_d3' p.relapse_nonneg]
            _ ≤ ε₁ * (1 + p.μ + p.β + p.c + p.γ + p.δ + 1) := by
                nlinarith [p.recruitment_pos, p.death_pos, p.transmission_pos,
                p.diseaseDeath_nonneg,
                  p.recovery_pos, p.relapse_nonneg]
        · have h_e : (p.γ * (x (↑(φ n) + 2 * K.h + v)).2.1 -
              (p.μ + p.δ) * (x (↑(φ n) + 2 * K.h + v)).2.2) -
              (p.γ * (y v).2.1 - (p.μ + p.δ) * (y v).2.2) =
              p.γ * ((x (↑(φ n) + 2 * K.h + v)).2.1 - (y v).2.1) -
                (p.μ + p.δ) * ((x (↑(φ n) + 2 * K.h + v)).2.2 - (y v).2.2) := by ring
          rw [h_e]
          calc |p.γ * ((x (↑(φ n) + 2 * K.h + v)).2.1 - (y v).2.1) -
                (p.μ + p.δ) * ((x (↑(φ n) + 2 * K.h + v)).2.2 - (y v).2.2)|
              ≤ p.γ * |(x (↑(φ n) + 2 * K.h + v)).2.1 - (y v).2.1| +
                  (p.μ + p.δ) * |(x (↑(φ n) + 2 * K.h + v)).2.2 - (y v).2.2| := by
                have := abs_sub (p.γ * ((x (↑(φ n) + 2 * K.h + v)).2.1 - (y v).2.1))
                  ((p.μ + p.δ) * ((x (↑(φ n) + 2 * K.h + v)).2.2 - (y v).2.2))
                have h_μδ : 0 ≤ p.μ + p.δ := by linarith [p.death_pos, p.relapse_nonneg]
                rwa [abs_mul, abs_of_pos p.recovery_pos, abs_mul,
                  abs_of_nonneg h_μδ] at this
            _ ≤ p.γ * ε₁ + (p.μ + p.δ) * ε₁ := by
                linarith [mul_le_mul_of_nonneg_left h_d2' p.recovery_pos.le,
                  mul_le_mul_of_nonneg_left h_d3' (by positivity : 0 ≤ p.μ + p.δ)]
            _ ≤ ε₁ * (1 + p.μ + p.β + p.c + p.γ + p.δ + 1) := by
                nlinarith [p.recruitment_pos, p.death_pos, p.transmission_pos,
                p.diseaseDeath_nonneg,
                  p.recovery_pos, p.relapse_nonneg]
      have h_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
        (C := ε₁ * (1 + p.μ + p.β + p.c + p.γ + p.δ + 1)) fun v hv => by
          rw [uIoc_of_le ht₁₂] at hv
          exact h_pt_diff v ⟨hv.1.le, hv.2⟩
      calc ‖∫ v in t₁..t₂, (field p (x (↑(φ n) + 2 * K.h + v))
            (flow p K f x (↑(φ n) + 2 * K.h + v)) - field p (y v) (flow p K f y v))‖
          ≤ ε₁ * (1 + p.μ + p.β + p.c + p.γ + p.δ + 1) * |t₂ - t₁| := h_le
        _ ≤ ε₁ * (1 + p.μ + p.β + p.c + p.γ + p.δ + 1) * C_len := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hε₁.le h_pos_sum.le)
            rw [abs_of_nonneg (by linarith)]
            exact le_max_left _ _
        _ = ε / 2 := by
            dsimp [ε₁]
            have hC_pos : 0 < C_len := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
            field_simp [hC_pos.ne', h_pos_sum.ne']
        _ < ε := half_lt_self hε
    exact tendsto_nhds_unique h_lim_lhs h_lim_rhs
  refine ⟨y, φ, hφ_mono, hy_cont, hy_inv, hy_unif, fun u hu => ?_⟩
  -- `HasDerivWithinAt y (field p (y u) (flow p K f y u)) (Icc 0 (2 * K.h + 1)) u`
  let g : ℝ → State := fun v => field p (y v) (flow p K f y v)
  have hg_cont : ContinuousOn g (Icc 0 (2 * K.h + 1)) := by
    dsimp [g, field]
    have h_fl_c := flow_continuousOn_Icc p K f hf y le_rfl (by linarith [K.horizon_pos]) hy_cont
      (fun w hw => ⟨(hy_inv w hw).1, (hy_inv w hw).2.1⟩)
    have hy_c : ContinuousOn y (Icc 0 (2 * K.h + 1)) :=
      hy_cont.mono (Icc_subset_Icc_left (by linarith [K.horizon_pos]))
    have h1 := continuous_fst.continuousOn.comp hy_c (fun _ _ => mem_univ _)
    have h2 := continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp hy_c
      (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
    have h3 := continuous_snd.continuousOn.comp (continuous_snd.continuousOn.comp hy_c
      (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
    refine ContinuousOn.prodMk
      ((continuousOn_const.sub (continuousOn_const.mul h1)).sub h_fl_c)
      (ContinuousOn.prodMk
        ((h_fl_c.sub (continuousOn_const.mul h2)).add (continuousOn_const.mul h3))
        ((continuousOn_const.mul h2).sub (continuousOn_const.mul h3)))
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousOn_iff.mp hg_cont u hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun v hv hvu => ?_⟩
  have h_ne : v ≠ u := hv.2
  have hv_icc : v ∈ Icc 0 (2 * K.h + 1) := hv.1
  have h_sub_eq : y v - y u = ∫ w in u..v, g w := by
    rcases le_total u v with huv | hvu_le
    · exact hy_int_eq u v hu.1 huv hv_icc.2
    · rw [intervalIntegral.integral_symm, ← neg_sub (y u) (y v),
        hy_int_eq v u hv_icc.1 hvu_le hu.2]
  rw [slope_def_module, h_sub_eq]
  have h_const_int : g u = (v - u)⁻¹ • ∫ _ in u..v, g u := by
    rw [intervalIntegral.integral_const, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h_ne),
      one_smul]
  rw [dist_eq_norm]
  change ‖((v - u)⁻¹ • ∫ w in u..v, g w) - g u‖ < ε
  rw [h_const_int, ← smul_sub]
  have h_int_sub : (∫ w in u..v, g w) - (∫ _ in u..v, g u) = ∫ w in u..v, (g w - g u) := by
    refine (intervalIntegral.integral_sub ?_ intervalIntegrable_const).symm
    exact (hg_cont.mono (uIcc_subset_Icc hu hv_icc)).intervalIntegrable
  rw [h_int_sub, norm_smul, Real.norm_eq_abs, abs_inv]
  have h_le : ‖∫ w in u..v, (g w - g u)‖ ≤ (ε / 2) * |v - u| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
      (C := ε / 2) fun w hw => ?_
    have hw_icc : w ∈ Icc 0 (2 * K.h + 1) :=
      uIcc_subset_Icc hu hv_icc (uIoc_subset_uIcc hw)
    have hw_dist : dist w u < δ := by
      rcases le_total u v with huv | hvu_le
      · rw [uIoc_of_le huv] at hw
        rw [Real.dist_eq, abs_of_pos (by linarith [hw.1])]
        rw [Real.dist_eq, abs_of_pos (by linarith [hw.1, hw.2])] at hvu
        linarith [hw.2]
      · rw [uIoc_of_ge hvu_le] at hw
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hw.2])]
        rw [Real.dist_eq, abs_of_neg (by linarith [hw.1, hw.2])] at hvu
        linarith [hw.1]
    exact (hδ_spec w hw_icc hw_dist).le
  calc |v - u|⁻¹ * ‖∫ w in u..v, (g w - g u)‖
      ≤ |v - u|⁻¹ * ((ε / 2) * |v - u|) :=
        mul_le_mul_of_nonneg_left h_le (inv_nonneg.mpr (abs_nonneg _))
    _ = ε / 2 := by
        rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr h_ne)), mul_one]
    _ < ε := half_lt_self hε

private lemma dfe_lyapunov_tendsto_zero (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) (hR : reproductionNumber p f ≤ 1)
    {x : ℝ → State} (hx : InteriorSolution p K f x) :
    Tendsto (fun t => lyapDFE p K (removal p) x t) atTop (𝓝 0) := by
  let s₀ : ℝ := p.Λ / p.μ
  have hs₀ : 0 < s₀ := div_pos p.recruitment_pos p.death_pos
  have hk : 0 < removal p := removal_pos p
  let V : ℝ → ℝ := fun t => lyapDFE p K (removal p) x t
  have hV_nn : ∀ t ≥ 0, 0 ≤ V t := by
    intro t ht
    refine lyapDFE_nonneg p K hk.le ht fun u hu => ?_
    by_cases hu0 : 0 ≤ u
    · have hpi := positive_invariant p K f hf x hx.1 hx.2.1 u hu0
      exact ⟨hpi.2.1.le, hpi.2.2.1.le⟩
    · have ha := hx.2.1.1 u ⟨hu.1, le_of_not_ge hu0⟩
      exact ⟨ha.2.1, ha.2.2⟩
  let V_inf : ℝ := sInf (V '' Ici 0)
  have hV_bdd : BddBelow (V '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hV_nn t ht⟩
  have hV_inf_nn : 0 ≤ V_inf := le_csInf ⟨V 0, 0, le_rfl, rfl⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact hV_nn t ht)
  have hV_lim : Tendsto V atTop (𝓝 V_inf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨T, hT, rfl⟩, hVT⟩ := exists_lt_of_csInf_lt
      (⟨V 0, ⟨0, le_rfl, rfl⟩⟩ : (V '' Ici 0).Nonempty) (lt_add_of_pos_right V_inf hε)
    refine ⟨T, fun t ht => ?_⟩
    have h_le : V t ≤ V T := lyapDFE_antitone_of_le_one p K f hf hR hx hT ht
    have h_ge : V_inf ≤ V t := csInf_le hV_bdd ⟨t, hT.trans ht, rfl⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_ge)]
    linarith
  suffices h0 : V_inf = 0 by simpa [h0] using hV_lim
  by_contra h_ne0
  have hV_inf_pos : 0 < V_inf := lt_of_le_of_ne hV_inf_nn (Ne.symm h_ne0)
  obtain ⟨y, φ, hφ_mono, hy_cont, hy_inv, hy_unif, hy_deriv⟩ := omega_limit_shift p K f hf hx
  -- `lyapDFE y t = V_inf` for all `t ∈ [0, 2 * K.h + 1]`
  have hy_V : ∀ t ∈ Icc 0 (2 * K.h + 1), lyapDFE p K (removal p) y t = V_inf := by
    intro t ht
    have h_lim1 : Tendsto (fun n => V (↑(φ n) + 2 * K.h + t)) atTop (𝓝 V_inf) := by
      refine hV_lim.comp (tendsto_atTop_mono (fun n => ?_)
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
      dsimp; linarith [ht.1, K.horizon_pos]
    have h_lim2 : Tendsto (fun n => lyapDFE p K (removal p)
        (fun u => x (↑(φ n) + 2 * K.h + u)) t) atTop (𝓝 (lyapDFE p K (removal p) y t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let C_V : ℝ := 1 + p.δ / (p.μ + p.δ) + removal p * K.h
      have hC_V : 0 < C_V := by
        have h1 : 0 ≤ p.δ / (p.μ + p.δ) := div_nonneg p.relapse_nonneg
          (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).le
        have h2 : 0 ≤ removal p * K.h := mul_nonneg hk.le K.horizon_pos.le
        dsimp [C_V]; linarith
      obtain ⟨N, hN⟩ := hy_unif (ε / (C_V + 1)) (div_pos hε (by linarith))
      refine ⟨N, fun n hn => ?_⟩
      let δ_n : ℝ := ε / (C_V + 1)
      have h_del_diff : |(∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t - τ)..t,
          (x (↑(φ n) + 2 * K.h + u)).2.1) -
          (∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t - τ)..t, (y u).2.1)| ≤ K.h * δ_n := by
        have hx_c : ContinuousOn (fun u => x (↑(φ n) + 2 * K.h + u)) (Icc (-K.h) (2 * K.h + 1)) :=
          hx.1.1.comp (continuousOn_const.add continuousOn_id)
            fun u hu => Set.mem_Ici.mpr (by linarith [hu.1, K.horizon_pos])
        have h_ic1 : IntervalIntegrable (fun τ => K.density τ * ∫ u in (t - τ)..t,
            (x (↑(φ n) + 2 * K.h + u)).2.1) volume 0 K.h :=
          (K.continuousOn.mul
            (delay_inner_continuousOn K (by linarith [K.horizon_pos]) hx_c
              ht)).intervalIntegrable_of_Icc
            K.horizon_pos.le
        have h_ic2 : IntervalIntegrable (fun τ => K.density τ * ∫ u in (t - τ)..t, (y u).2.1)
            volume 0 K.h :=
          (K.continuousOn.mul
            (delay_inner_continuousOn K (by linarith [K.horizon_pos]) hy_cont
              ht)).intervalIntegrable_of_Icc
            K.horizon_pos.le
        have h_sub_del := (intervalIntegral.integral_sub h_ic1 h_ic2).symm
        rw [h_sub_del]
        have h_nrm : ‖∫ τ in (0 : ℝ)..K.h, (K.density τ * (∫ u in (t - τ)..t,
            (x (↑(φ n) + 2 * K.h + u)).2.1) - K.density τ * (∫ u in (t - τ)..t, (y u).2.1))‖ ≤
            ∫ τ in (0 : ℝ)..K.h, ‖K.density τ * (∫ u in (t - τ)..t,
            (x (↑(φ n) + 2 * K.h + u)).2.1) - K.density τ * (∫ u in (t - τ)..t, (y u).2.1)‖ :=
          intervalIntegral.norm_integral_le_integral_norm K.horizon_pos.le
        have h_mono : ∫ τ in (0 : ℝ)..K.h, ‖K.density τ * (∫ u in (t - τ)..t,
            (x (↑(φ n) + 2 * K.h + u)).2.1) - K.density τ * (∫ u in (t - τ)..t, (y u).2.1)‖ ≤
            ∫ τ in (0 : ℝ)..K.h, K.density τ * (K.h * δ_n) := by
          refine intervalIntegral.integral_mono_on K.horizon_pos.le
            (((K.continuousOn.mul (delay_inner_continuousOn K (by linarith [K.horizon_pos])
              hx_c ht)).sub (K.continuousOn.mul (delay_inner_continuousOn K
              (by linarith [K.horizon_pos]) hy_cont ht))).norm.intervalIntegrable_of_Icc
              K.horizon_pos.le)
            ((K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc K.horizon_pos.le)
            fun τ hτ => ?_
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (K.nonneg τ hτ)]
          refine mul_le_mul_of_nonneg_left ?_ (K.nonneg τ hτ)
          have h_xi_c : ContinuousOn (fun u => (x (↑(φ n) + 2 * K.h + u)).2.1) (Icc (t - τ) t) :=
            continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
              (hx_c.mono fun u hu => ⟨by linarith [ht.1, hu.1, hτ.2],
                by linarith [hu.2, ht.2]⟩) (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
          have h_yi_c : ContinuousOn (fun u => (y u).2.1) (Icc (t - τ) t) :=
            continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
              (hy_cont.mono fun u hu => ⟨by linarith [ht.1, hu.1, hτ.2],
                by linarith [hu.2, ht.2]⟩) (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
          rw [← intervalIntegral.integral_sub
            (h_xi_c.intervalIntegrable_of_Icc (by linarith [hτ.1]))
            (h_yi_c.intervalIntegrable_of_Icc (by linarith [hτ.1]))]
          have h_le_u := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - τ) (b := t)
            (C := δ_n) fun u hu => by
              rw [uIoc_of_le (by linarith [hτ.1])] at hu
              have hu_α : u ∈ Icc (-K.h) (2 * K.h + 1) :=
                ⟨by linarith [ht.1, hu.1, hτ.2], by linarith [hu.2, ht.2]⟩
              have h_d := hN n hn u hu_α
              have h_di : |(x (↑(φ n) + 2 * K.h + u)).2.1 - (y u).2.1| < δ_n := by
                simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_d).2).1
              rw [Real.norm_eq_abs]; exact h_di.le
          rw [Real.norm_eq_abs] at h_le_u
          calc |∫ u in (t - τ)..t, ((x (↑(φ n) + 2 * K.h + u)).2.1 - (y u).2.1)|
              ≤ δ_n * |t - (t - τ)| := h_le_u
            _ = δ_n * τ := by rw [sub_sub_cancel, abs_of_nonneg hτ.1]
            _ ≤ K.h * δ_n := by
                nlinarith [hτ.2, (div_pos hε (by linarith : 0 < C_V + 1)).le]
        rw [intervalIntegral.integral_mul_const, K.normalized, one_mul] at h_mono
        rw [Real.norm_eq_abs] at h_nrm
        exact h_nrm.trans h_mono
      have h_dt := hN n hn t ⟨by linarith [ht.1, K.horizon_pos], ht.2⟩
      have h_di : |(x (↑(φ n) + 2 * K.h + t)).2.1 - (y t).2.1| < δ_n := by
        simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_dt).2).1
      have h_dr : |(x (↑(φ n) + 2 * K.h + t)).2.2 - (y t).2.2| < δ_n := by
        simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_dt).2).2
      rw [Real.dist_eq]
      have h_eq_ly : lyapDFE p K (removal p) (fun u => x (↑(φ n) + 2 * K.h + u)) t -
          lyapDFE p K (removal p) y t =
          ((x (↑(φ n) + 2 * K.h + t)).2.1 - (y t).2.1) +
            (p.δ / (p.μ + p.δ)) * ((x (↑(φ n) + 2 * K.h + t)).2.2 - (y t).2.2) +
            removal p * ((∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t - τ)..t,
              (x (↑(φ n) + 2 * K.h + u)).2.1) -
              (∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t - τ)..t, (y u).2.1)) := by
        dsimp [lyapDFE]; ring
      rw [h_eq_ly]
      have h_rel_nn : 0 ≤ p.δ / (p.μ + p.δ) := div_nonneg p.relapse_nonneg
        (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).le
      calc |((x (↑(φ n) + 2 * K.h + t)).2.1 - (y t).2.1) +
            (p.δ / (p.μ + p.δ)) * ((x (↑(φ n) + 2 * K.h + t)).2.2 - (y t).2.2) +
            removal p * _|
          ≤ |(x (↑(φ n) + 2 * K.h + t)).2.1 - (y t).2.1| +
              (p.δ / (p.μ + p.δ)) * |(x (↑(φ n) + 2 * K.h + t)).2.2 - (y t).2.2| +
              removal p * |((∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t - τ)..t,
                (x (↑(φ n) + 2 * K.h + u)).2.1) -
                (∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t - τ)..t, (y u).2.1))| := by
            have ha1 := abs_add_le
              (((x (↑(φ n) + 2 * K.h + t)).2.1 - (y t).2.1) +
                (p.δ / (p.μ + p.δ)) * ((x (↑(φ n) + 2 * K.h + t)).2.2 - (y t).2.2))
              (removal p * ((∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t - τ)..t,
                (x (↑(φ n) + 2 * K.h + u)).2.1) -
                (∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t - τ)..t, (y u).2.1)))
            have ha2 := abs_add_le ((x (↑(φ n) + 2 * K.h + t)).2.1 - (y t).2.1)
              ((p.δ / (p.μ + p.δ)) * ((x (↑(φ n) + 2 * K.h + t)).2.2 - (y t).2.2))
            rw [abs_mul, abs_of_nonneg h_rel_nn] at ha2
            rw [abs_mul, abs_of_nonneg hk.le] at ha1
            linarith
        _ ≤ δ_n + (p.δ / (p.μ + p.δ)) * δ_n + removal p * (K.h * δ_n) := by
            gcongr
        _ = C_V * δ_n := by dsimp [C_V]; ring
        _ < ε := by
            dsimp [δ_n]
            rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
            nlinarith
    have h_eq_shift : ∀ n, V (↑(φ n) + 2 * K.h + t) =
        lyapDFE p K (removal p) (fun u => x (↑(φ n) + 2 * K.h + u)) t := by
      intro n
      dsimp [V, lyapDFE]
      congr 2
      refine intervalIntegral.integral_congr fun τ _ => ?_
      congr 1
      simpa only [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        (intervalIntegral.integral_comp_add_left (fun u => (x u).2.1) (↑(φ n) + 2 * K.h)
          (a := t - τ) (b := t)).symm
    simp_rw [h_eq_shift] at h_lim1
    exact tendsto_nhds_unique h_lim2 h_lim1
  -- Apply `lyapDFE_diff` to `y` on `[0, 2 * K.h + 1]`
  have h_diff_y := lyapDFE_diff p K f hf (removal p) y le_rfl
    (by linarith [K.horizon_pos]) hy_cont (fun u hu => ⟨(hy_inv u hu).1, (hy_inv u hu).2.1⟩)
    hy_deriv
  have h_lhs_0 : lyapDFE p K (removal p) y (2 * K.h + 1) - lyapDFE p K (removal p) y 0 = 0 := by
    rw [hy_V (2 * K.h + 1) ⟨by linarith [K.horizon_pos], le_rfl⟩,
      hy_V 0 ⟨le_rfl, by linarith [K.horizon_pos]⟩, sub_self]
  rw [h_lhs_0] at h_diff_y
  have hR_mul : p.β * sSup ((fun i => f (s₀, i) / i) '' Ioi 0) ≤ removal p := by
    have h1 := hR
    dsimp [reproductionNumber, diseaseFree] at h1
    rw [derivWithin_eq_sSup hf hs₀.le, div_le_one hk] at h1
    exact h1
  let G : ℝ → ℝ := fun u => flow p K f y u - removal p * (y u).2.1 +
    removal p * ((y u).2.1 - ∫ τ in (0 : ℝ)..K.h, K.density τ * (y (u - τ)).2.1)
  have hG_np : ∀ u ∈ Icc 0 (2 * K.h + 1), G u ≤ 0 := by
    intro u hu
    have hu_α : u ∈ Icc (-K.h) (2 * K.h + 1) := ⟨by linarith [hu.1, K.horizon_pos], hu.2⟩
    have hy_u := hy_inv u hu_α
    have h_s_le : (y u).1 ≤ s₀ := by linarith [hy_u.2.1, hy_u.2.2.1, hy_u.2.2.2]
    have h_flow_le : flow p K f y u ≤
        removal p * ∫ τ in (0 : ℝ)..K.h, K.density τ * (y (u - τ)).2.1 := by
      dsimp [flow]
      rw [← intervalIntegral.integral_const_mul (μ := volume),
      ← intervalIntegral.integral_const_mul (μ := volume)]
      refine intervalIntegral.integral_mono_on K.horizon_pos.le ?_ ?_ fun τ hτ => ?_
      · exact (continuousOn_const.mul (flow_integrand_continuousOn p K f hf y
          (hy_cont.mono (Icc_subset_Icc_right hu.2))
          (fun w hw => ⟨(hy_inv w ⟨hw.1, by linarith [hw.2, hu.2]⟩).1,
            (hy_inv w ⟨hw.1, by linarith [hw.2, hu.2]⟩).2.1⟩)
          u ⟨by linarith [hu.1, K.horizon_pos], le_rfl⟩)).intervalIntegrable_of_Icc
          K.horizon_pos.le
      · have h_cont_i : ContinuousOn (fun τ => (y (u - τ)).2.1) (Icc 0 K.h) :=
          continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
            (hy_cont.comp (continuousOn_const.sub continuousOn_id) fun τ hτ =>
              ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩)
            (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
        exact (continuousOn_const.mul (K.continuousOn.mul h_cont_i)).intervalIntegrable_of_Icc
          K.horizon_pos.le
      · rw [mul_left_comm p.β, mul_left_comm (removal p)]
        refine mul_le_mul_of_nonneg_left ?_ (K.nonneg τ hτ)
        have hi_nn : 0 ≤ (y (u - τ)).2.1 :=
          (hy_inv (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2.1
        rcases eq_or_lt_of_le hi_nn with hi0 | hi_pos
        · rw [← hi0, hf.zero_right _ hy_u.1, mul_zero, mul_zero]
        · have h_f_s : f ((y u).1, (y (u - τ)).2.1) ≤ f (s₀, (y (u - τ)).2.1) :=
            (hf.susceptible _ hi_pos).monotoneOn hy_u.1 hs₀.le h_s_le
          have h_rat : f (s₀, (y (u - τ)).2.1) / (y (u - τ)).2.1 ≤
              sSup ((fun i => f (s₀, i) / i) '' Ioi 0) :=
            le_csSup (hf.ratio_bdd s₀ hs₀.le) ⟨_, hi_pos, rfl⟩
          have h_mul : p.β * (f (s₀, (y (u - τ)).2.1) / (y (u - τ)).2.1) ≤ removal p :=
            (mul_le_mul_of_nonneg_left h_rat p.transmission_pos.le).trans hR_mul
          rw [← mul_div_assoc, div_le_iff₀ hi_pos] at h_mul
          exact (mul_le_mul_of_nonneg_left h_f_s p.transmission_pos.le).trans h_mul
    dsimp [G]; linarith
  have hG_cont : ContinuousOn G (Icc 0 (2 * K.h + 1)) := by
    have h_fl_c := flow_continuousOn_Icc p K f hf y le_rfl (by linarith [K.horizon_pos]) hy_cont
      (fun w hw => ⟨(hy_inv w hw).1, (hy_inv w hw).2.1⟩)
    have hy_i_c : ContinuousOn (fun u => (y u).2.1) (Icc 0 (2 * K.h + 1)) :=
      continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
        (hy_cont.mono (Icc_subset_Icc_left (by linarith [K.horizon_pos])))
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
    have h_del_c : ContinuousOn (fun u => ∫ τ in (0 : ℝ)..K.h, K.density τ * (y (u - τ)).2.1)
        (Icc 0 (2 * K.h + 1)) := by
      let H₂ : ℝ × ℝ → ℝ := fun q => K.density q.2 * (y (q.1 - q.2)).2.1
      have hH₂_cont : ContinuousOn H₂ (Icc 0 (2 * K.h + 1) ×ˢ Icc 0 K.h) :=
        (K.continuousOn.comp continuous_snd.continuousOn
          (fun q (hq : q ∈ Icc 0 (2 * K.h + 1) ×ˢ Icc 0 K.h) => hq.2)).mul
          (continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
            (hy_cont.comp (continuous_fst.sub continuous_snd).continuousOn fun q hq =>
              ⟨by linarith [hq.1.1, hq.2.2], by linarith [hq.1.2, hq.2.1]⟩)
            (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _))
      have hH₂_uc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH₂_cont
      rw [Metric.continuousOn_iff]
      intro u hu ε hε
      rw [Metric.uniformContinuousOn_iff] at hH₂_uc
      obtain ⟨δ, hδ_pos, hδ⟩ := hH₂_uc (ε / (2 * K.h)) (div_pos hε (mul_pos two_pos K.horizon_pos))
      refine ⟨δ, hδ_pos, fun v hv hvu => ?_⟩
      have h_int_w : ∀ w ∈ Icc 0 (2 * K.h + 1),
          IntervalIntegrable (fun τ => H₂ (w, τ)) volume 0 K.h :=
        fun w hw => (hH₂_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun τ hτ => ⟨hw, hτ⟩).intervalIntegrable_of_Icc K.horizon_pos.le
      rw [Real.dist_eq, show (∫ τ in (0 : ℝ)..K.h, K.density τ * (y (v - τ)).2.1) -
          (∫ τ in (0 : ℝ)..K.h, K.density τ * (y (u - τ)).2.1) =
          ∫ τ in (0 : ℝ)..K.h, H₂ (v, τ) - H₂ (u, τ) from
        (intervalIntegral.integral_sub (h_int_w v hv) (h_int_w u hu)).symm]
      have h_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun τ => H₂ (v, τ) - H₂ (u, τ)) (a := (0 : ℝ)) (b := K.h) (C := ε / (2 * K.h))
        fun τ hτ => by
          rw [uIoc_of_le K.horizon_pos.le] at hτ
          have hτ' : τ ∈ Icc 0 K.h := ⟨hτ.1.le, hτ.2⟩
          have hd_prod : dist (v, τ) (u, τ) < δ := by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨hvu, by simpa using hδ_pos⟩
          simpa [Real.dist_eq] using (hδ (v, τ) ⟨hv, hτ'⟩ (u, τ) ⟨hu, hτ'⟩ hd_prod).le
      rw [Real.norm_eq_abs] at h_le
      calc |∫ τ in (0 : ℝ)..K.h, H₂ (v, τ) - H₂ (u, τ)|
          ≤ ε / (2 * K.h) * |K.h - 0| := h_le
        _ = ε / 2 := by rw [sub_zero, abs_of_pos K.horizon_pos]; field_simp [K.horizon_pos.ne']
        _ < ε := half_lt_self hε
    exact (h_fl_c.sub (continuousOn_const.mul hy_i_c)).add
      (continuousOn_const.mul (hy_i_c.sub h_del_c))
  have hG_zero : ∀ u ∈ Icc 0 (2 * K.h + 1), G u = 0 := by
    intro u hu
    by_contra h_ne
    have h_neg : G u < 0 := lt_of_le_of_ne (hG_np u hu) h_ne
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousOn_iff.mp hG_cont u hu (-G u / 2) (by linarith)
    let a := max 0 (u - δ / 2)
    let b := min (2 * K.h + 1) (u + δ / 2)
    have hab : a < b := by
      dsimp [a, b]
      exact max_lt (lt_min (by linarith [K.horizon_pos]) (by linarith [hu.1, hδ]))
        (lt_min (by linarith [hu.2, hδ]) (by linarith))
    have h_int_neg : ∫ v in a..b, G v < 0 := by
      have h_le_c : ∫ v in a..b, G v ≤ ∫ _ in a..b, (G u / 2) := by
        refine intervalIntegral.integral_mono_on hab.le
          ((hG_cont.mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _
            _))).intervalIntegrable_of_Icc
            hab.le)
          (continuousOn_const.intervalIntegrable_of_Icc hab.le) fun v hv => ?_
        have hv_icc : v ∈ Icc 0 (2 * K.h + 1) := ⟨(le_max_left _ _).trans hv.1,
          hv.2.trans (min_le_left _ _)⟩
        have h_dv : dist v u < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hv.1, le_max_right 0 (u - δ / 2)],
            by linarith [hv.2, min_le_right (2 * K.h + 1) (u + δ / 2)]⟩
        have h_dg := hδ_spec v hv_icc h_dv
        rw [Real.dist_eq] at h_dg
        linarith [abs_lt.mp h_dg]
      rw [intervalIntegral.integral_const, smul_eq_mul] at h_le_c
      nlinarith
    have h_int_G_0 : ∫ v in (0 : ℝ)..(2 * K.h + 1), G v = 0 := h_diff_y.symm
    have h_int_0a : ∫ v in (0 : ℝ)..a, G v ≤ 0 := by
      simpa using intervalIntegral.integral_mono_on (le_max_left _ _)
        ((hG_cont.mono (Icc_subset_Icc_right (hab.le.trans (min_le_left _
          _)))).intervalIntegrable_of_Icc
          (le_max_left _ _))
        (continuousOn_const.intervalIntegrable_of_Icc (le_max_left _ _))
        fun v hv => hG_np v ⟨hv.1, hv.2.trans ((min_le_left _ _).trans' hab.le)⟩
    have h_int_b1 : ∫ v in b..(2 * K.h + 1), G v ≤ 0 := by
      simpa using intervalIntegral.integral_mono_on (min_le_left _ _)
        ((hG_cont.mono (Icc_subset_Icc_left ((le_max_left _ _).trans
          hab.le))).intervalIntegrable_of_Icc
          (min_le_left _ _))
        (continuousOn_const.intervalIntegrable_of_Icc (min_le_left _ _))
        fun v hv => hG_np v ⟨(le_max_left _ _).trans (hab.le.trans hv.1), hv.2⟩
    have h_split1 := intervalIntegral.integral_add_adjacent_intervals
      ((hG_cont.mono (Icc_subset_Icc_right (hab.le.trans (min_le_left _
        _)))).intervalIntegrable_of_Icc
        (μ := volume) (le_max_left _ _))
      ((hG_cont.mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))).intervalIntegrable_of_Icc
        (μ := volume) hab.le)
    have h_split2 := intervalIntegral.integral_add_adjacent_intervals
      ((hG_cont.mono (Icc_subset_Icc_right (min_le_left _ _))).intervalIntegrable_of_Icc
        (μ := volume) ((le_max_left _ _).trans hab.le))
      ((hG_cont.mono (Icc_subset_Icc_left ((le_max_left _ _).trans
        hab.le))).intervalIntegrable_of_Icc
        (μ := volume) (min_le_left _ _))
    linarith
  -- Deduce `flow p K f y u = 0` for all `u ∈ Icc 0 (2 * K.h + 1)`
  have h_fl_c : ContinuousOn (fun u => flow p K f y u) (Icc 0 (2 * K.h + 1)) :=
    flow_continuousOn_Icc p K f hf y le_rfl (by linarith [K.horizon_pos]) hy_cont
      (fun w hw => ⟨(hy_inv w hw).1, (hy_inv w hw).2.1⟩)
  have hy_fl_0_of_lt : ∀ u ∈ Icc 0 (2 * K.h + 1), (y u).1 < s₀ → flow p K f y u = 0 := by
    intro u hu hy_lt
    have h_Gu := hG_zero u hu
    have hu_α : u ∈ Icc (-K.h) (2 * K.h + 1) := ⟨by linarith [hu.1, K.horizon_pos], hu.2⟩
    have hy_u := hy_inv u hu_α
    have h_int_0 : ∫ τ in (0 : ℝ)..K.h, K.density τ *
        (p.β * f ((y u).1, (y (u - τ)).2.1) - removal p * (y (u - τ)).2.1) = 0 := by
      have h_eq : ∫ τ in (0 : ℝ)..K.h, K.density τ *
          (p.β * f ((y u).1, (y (u - τ)).2.1) - removal p * (y (u - τ)).2.1) = G u := by
        have h_ic1 : IntervalIntegrable (fun τ => K.density τ * f ((y u).1, (y (u - τ)).2.1))
            volume 0 K.h := (flow_integrand_continuousOn p K f hf y
          (hy_cont.mono (Icc_subset_Icc_right hu.2))
          (fun w hw => ⟨(hy_inv w ⟨hw.1, by linarith [hw.2, hu.2]⟩).1,
            (hy_inv w ⟨hw.1, by linarith [hw.2, hu.2]⟩).2.1⟩)
          u ⟨by linarith [hu.1, K.horizon_pos], le_rfl⟩).intervalIntegrable_of_Icc
            (μ := volume) K.horizon_pos.le
        have h_cont_i : ContinuousOn (fun τ => (y (u - τ)).2.1) (Icc 0 K.h) :=
          continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
            (hy_cont.comp (continuousOn_const.sub continuousOn_id) fun τ hτ =>
              ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩)
            (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
        have h_ic2 : IntervalIntegrable (fun τ => K.density τ * (y (u - τ)).2.1) volume 0 K.h :=
          (K.continuousOn.mul h_cont_i).intervalIntegrable_of_Icc (μ := volume) K.horizon_pos.le
        dsimp [G, flow]
        rw [← intervalIntegral.integral_const_mul (μ := volume),
          mul_sub, sub_add_sub_cancel,
          ← intervalIntegral.integral_const_mul (μ := volume),
          ← intervalIntegral.integral_sub (h_ic1.const_mul p.β) (h_ic2.const_mul (removal p))]
        refine intervalIntegral.integral_congr fun τ _ => ?_; ring
      rw [h_eq, h_Gu]
    -- Show each `τ ∈ [0, K.h]` has `K.density τ * f((y u).1, (y (u - τ)).2.1) = 0`
    let Q : ℝ → ℝ := fun τ =>
      K.density τ * (p.β * f ((y u).1, (y (u - τ)).2.1) - removal p * (y (u - τ)).2.1)
    have hQ_cont : ContinuousOn Q (Icc 0 K.h) := by
      have h_ic1_cont : ContinuousOn (fun τ => K.density τ * f ((y u).1, (y (u - τ)).2.1))
          (Icc 0 K.h) := flow_integrand_continuousOn p K f hf y
        (hy_cont.mono (Icc_subset_Icc_right hu.2))
        (fun w hw => ⟨(hy_inv w ⟨hw.1, by linarith [hw.2, hu.2]⟩).1,
          (hy_inv w ⟨hw.1, by linarith [hw.2, hu.2]⟩).2.1⟩)
        u ⟨by linarith [hu.1, K.horizon_pos], le_rfl⟩
      have h_cont_i : ContinuousOn (fun τ => (y (u - τ)).2.1) (Icc 0 K.h) :=
        continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
          (hy_cont.comp (continuousOn_const.sub continuousOn_id) fun τ hτ =>
            ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩)
          (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
      exact ContinuousOn.congr (((continuousOn_const (c := p.β)).mul h_ic1_cont).sub
        ((continuousOn_const (c := removal p)).mul (K.continuousOn.mul h_cont_i)))
        (fun τ _ => by dsimp [Q]; ring)
    have hQ_np : ∀ τ ∈ Icc 0 K.h, Q τ ≤ 0 := by
      intro τ hτ
      have hi_nn : 0 ≤ (y (u - τ)).2.1 :=
        (hy_inv (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2.1
      dsimp [Q]
      refine mul_nonpos_of_nonneg_of_nonpos (K.nonneg τ hτ) ?_
      rcases eq_or_lt_of_le hi_nn with hi0 | hi_pos
      · rw [← hi0, hf.zero_right _ hy_u.1]; ring_nf; exact le_rfl
      · have h_f_s : f ((y u).1, (y (u - τ)).2.1) ≤ f (s₀, (y (u - τ)).2.1) :=
          (hf.susceptible _ hi_pos).monotoneOn hy_u.1 hs₀.le hy_lt.le
        have h_rat : f (s₀, (y (u - τ)).2.1) / (y (u - τ)).2.1 ≤
            sSup ((fun i => f (s₀, i) / i) '' Ioi 0) :=
          le_csSup (hf.ratio_bdd s₀ hs₀.le) ⟨_, hi_pos, rfl⟩
        have h_mul : p.β * (f (s₀, (y (u - τ)).2.1) / (y (u - τ)).2.1) ≤ removal p :=
          (mul_le_mul_of_nonneg_left h_rat p.transmission_pos.le).trans hR_mul
        rw [← mul_div_assoc, div_le_iff₀ hi_pos] at h_mul
        linarith [mul_le_mul_of_nonneg_left h_f_s p.transmission_pos.le]
    have hQ_zero : ∀ τ ∈ Icc 0 K.h, Q τ = 0 := by
      intro τ hτ
      by_contra h_ne
      have h_neg : Q τ < 0 := lt_of_le_of_ne (hQ_np τ hτ) h_ne
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousOn_iff.mp hQ_cont τ hτ (-Q τ / 2) (by linarith)
      let a := max 0 (τ - δ / 2)
      let b := min K.h (τ + δ / 2)
      have hab : a < b := by
        dsimp [a, b]
        exact max_lt (lt_min K.horizon_pos (by linarith [hτ.1, hδ]))
          (lt_min (by linarith [hτ.2, hδ]) (by linarith))
      have h_int_neg : ∫ v in a..b, Q v < 0 := by
        have h_le_c : ∫ v in a..b, Q v ≤ ∫ _ in a..b, (Q τ / 2) := by
          refine intervalIntegral.integral_mono_on hab.le
            ((hQ_cont.mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _
              _))).intervalIntegrable_of_Icc
              hab.le)
            (continuousOn_const.intervalIntegrable_of_Icc hab.le) fun v hv => ?_
          have hv_icc : v ∈ Icc 0 K.h := ⟨(le_max_left _ _).trans hv.1, hv.2.trans (min_le_left _
            _)⟩
          have h_dv : dist v τ < δ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [hv.1, le_max_right 0 (τ - δ / 2)],
              by linarith [hv.2, min_le_right K.h (τ + δ / 2)]⟩
          have h_dq := hδ_spec v hv_icc h_dv
          rw [Real.dist_eq] at h_dq
          linarith [abs_lt.mp h_dq]
        rw [intervalIntegral.integral_const, smul_eq_mul] at h_le_c
        nlinarith
      have h_int_0a : ∫ v in (0 : ℝ)..a, Q v ≤ 0 := by
        simpa using intervalIntegral.integral_mono_on (le_max_left _ _)
          ((hQ_cont.mono (Icc_subset_Icc_right (hab.le.trans (min_le_left _
            _)))).intervalIntegrable_of_Icc
            (le_max_left _ _))
          (continuousOn_const.intervalIntegrable_of_Icc (le_max_left _ _))
          fun v hv => hQ_np v ⟨hv.1, hv.2.trans ((min_le_left _ _).trans' hab.le)⟩
      have h_int_b1 : ∫ v in b..K.h, Q v ≤ 0 := by
        simpa using intervalIntegral.integral_mono_on (min_le_left _ _)
          ((hQ_cont.mono (Icc_subset_Icc_left ((le_max_left _ _).trans
            hab.le))).intervalIntegrable_of_Icc
            (min_le_left _ _))
          (continuousOn_const.intervalIntegrable_of_Icc (min_le_left _ _))
          fun v hv => hQ_np v ⟨(le_max_left _ _).trans (hab.le.trans hv.1), hv.2⟩
      have h_split1 := intervalIntegral.integral_add_adjacent_intervals
        ((hQ_cont.mono (Icc_subset_Icc_right (hab.le.trans (min_le_left _
          _)))).intervalIntegrable_of_Icc
          (μ := volume) (le_max_left _ _))
        ((hQ_cont.mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _
          _))).intervalIntegrable_of_Icc
          (μ := volume) hab.le)
      have h_split2 := intervalIntegral.integral_add_adjacent_intervals
        ((hQ_cont.mono (Icc_subset_Icc_right (min_le_left _ _))).intervalIntegrable_of_Icc
          (μ := volume) ((le_max_left _ _).trans hab.le))
        ((hQ_cont.mono (Icc_subset_Icc_left ((le_max_left _ _).trans
          hab.le))).intervalIntegrable_of_Icc
          (μ := volume) (min_le_left _ _))
      linarith
    have h_fl_int_0 : ∫ τ in (0 : ℝ)..K.h, K.density τ * f ((y u).1, (y (u - τ)).2.1) = 0 := by
      have h_zero : ∫ τ in (0 : ℝ)..K.h, K.density τ * f ((y u).1, (y (u - τ)).2.1) =
          ∫ _ in (0 : ℝ)..K.h, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [uIcc_of_le K.horizon_pos.le] at hτ
        rcases eq_or_lt_of_le (K.nonneg τ hτ) with hK0 | hK_pos
        · rw [← hK0, zero_mul]
        · have hQτ := hQ_zero τ hτ
          dsimp [Q] at hQτ
          have h_diff0 : p.β * f ((y u).1, (y (u - τ)).2.1) = removal p * (y (u - τ)).2.1 := by
            linarith [(mul_eq_zero.mp hQτ).resolve_left hK_pos.ne']
          have hi_nn : 0 ≤ (y (u - τ)).2.1 :=
            (hy_inv (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2.1
          rcases eq_or_lt_of_le hi_nn with hi0 | hi_pos
          · rw [← hi0, hf.zero_right _ hy_u.1, mul_zero]
          · have h_f_lt : f ((y u).1, (y (u - τ)).2.1) < f (s₀, (y (u - τ)).2.1) :=
              hf.susceptible _ hi_pos hy_u.1 hs₀.le hy_lt
            have h_rat : f (s₀, (y (u - τ)).2.1) / (y (u - τ)).2.1 ≤
                sSup ((fun i => f (s₀, i) / i) '' Ioi 0) :=
              le_csSup (hf.ratio_bdd s₀ hs₀.le) ⟨_, hi_pos, rfl⟩
            have h_mul : p.β * (f (s₀, (y (u - τ)).2.1) / (y (u - τ)).2.1) ≤ removal p :=
              (mul_le_mul_of_nonneg_left h_rat p.transmission_pos.le).trans hR_mul
            rw [← mul_div_assoc, div_le_iff₀ hi_pos] at h_mul
            have h_strict := mul_lt_mul_of_pos_left h_f_lt p.transmission_pos
            linarith
      rw [h_zero, intervalIntegral.integral_zero]
    dsimp [flow]
    rw [h_fl_int_0, mul_zero]
  have hy_fl_0 : ∀ u ∈ Icc 0 (2 * K.h + 1), flow p K f y u = 0 := by
    intro u hu
    have hu_α : u ∈ Icc (-K.h) (2 * K.h + 1) := ⟨by linarith [hu.1, K.horizon_pos], hu.2⟩
    have hy_u := hy_inv u hu_α
    have h_s_le : (y u).1 ≤ s₀ := by linarith [hy_u.2.1, hy_u.2.2.1, hy_u.2.2.2]
    rcases lt_or_eq_of_le h_s_le with hy_lt | hy_eq
    · exact hy_fl_0_of_lt u hu hy_lt
    · by_cases h_iso : ∃ δ > 0, ∀ v ∈ Icc 0 (2 * K.h + 1), dist v u < δ → (y v).1 = s₀
      · obtain ⟨δ, hδ, hδ_eq⟩ := h_iso
        have h_deriv_s : HasDerivWithinAt (fun v => (y v).1)
            (field p (y u) (flow p K f y u)).1 (Icc 0 (2 * K.h + 1)) u :=
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt u
            (hy_deriv u hu)
        have h_deriv_0 : HasDerivWithinAt (fun v => (y v).1) 0 (Icc 0 (2 * K.h + 1)) u := by
          refine (hasDerivWithinAt_const u (Icc 0 (2 * K.h + 1)) s₀).congr_of_eventuallyEq ?_ hy_eq
          filter_upwards [inter_mem_nhdsWithin (Icc 0 (2 * K.h + 1)) (Metric.ball_mem_nhds u hδ)]
            with v hv
          exact hδ_eq v hv.1 hv.2
        have h_eq_d : (field p (y u) (flow p K f y u)).1 = 0 := by
          have h_u := uniqueDiffOn_Icc (by linarith [K.horizon_pos]) u hu
          rw [← h_deriv_s.derivWithin h_u, h_deriv_0.derivWithin h_u]
        dsimp [field] at h_eq_d
        rw [hy_eq] at h_eq_d
        dsimp [s₀] at h_eq_d
        have h_simp : p.Λ - p.μ * (p.Λ / p.μ) - flow p K f y u = - flow p K f y u := by
          field_simp [p.death_pos.ne']; ring
        linarith
      · push Not at h_iso
        rw [Metric.continuousOn_iff] at h_fl_c
        by_contra h_fl_ne
        have h_fl_pos : 0 < |flow p K f y u| := abs_pos.mpr h_fl_ne
        obtain ⟨δ, hδ, hδ_spec⟩ := h_fl_c u hu (|flow p K f y u| / 2) (half_pos h_fl_pos)
        obtain ⟨v, hv, hvu, hv_ne⟩ := h_iso δ hδ
        have hv_α : v ∈ Icc (-K.h) (2 * K.h + 1) := ⟨by linarith [hv.1, K.horizon_pos], hv.2⟩
        have hv_s : (y v).1 < s₀ := lt_of_le_of_ne
          (by linarith [(hy_inv v hv_α).2.1, (hy_inv v hv_α).2.2.1, (hy_inv v hv_α).2.2.2]) hv_ne
        have h_fl_v : flow p K f y v = 0 := hy_fl_0_of_lt v hv hv_s
        have h_d := hδ_spec v hv hvu
        rw [h_fl_v, Real.dist_eq, zero_sub, abs_neg] at h_d
        linarith
  have h_del_0 : ∀ u ∈ Icc 0 (2 * K.h + 1),
      ∫ τ in (0 : ℝ)..K.h, K.density τ * (y (u - τ)).2.1 = 0 := by
    intro u hu
    have hGu := hG_zero u hu
    have hfu := hy_fl_0 u hu
    dsimp [G] at hGu
    rw [hfu, zero_sub] at hGu
    have h_mul0 : removal p * ∫ τ in (0 : ℝ)..K.h, K.density τ * (y (u - τ)).2.1 = 0 := by
      linarith
    exact (mul_eq_zero.mp h_mul0).resolve_left hk.ne'
  have h_tau0 : ∃ τ₀ ∈ Icc (0 : ℝ) K.h, 0 < K.density τ₀ := by
    by_contra h_none
    push Not at h_none
    have h_le0 : ∫ τ in (0 : ℝ)..K.h, K.density τ ≤ 0 := by
      simpa using intervalIntegral.integral_mono_on K.horizon_pos.le
        (K.continuousOn.intervalIntegrable_of_Icc K.horizon_pos.le)
        (continuousOn_const.intervalIntegrable_of_Icc K.horizon_pos.le) h_none
    linarith [K.normalized]
  obtain ⟨τ₀, hτ₀, hK_pos⟩ := h_tau0
  have hy_i_0 : ∀ v ∈ Icc 0 (K.h + 1), (y v).2.1 = 0 := by
    intro v hv
    let u : ℝ := v + τ₀
    have hu : u ∈ Icc 0 (2 * K.h + 1) := ⟨by linarith [hv.1, hτ₀.1], by linarith [hv.2, hτ₀.2]⟩
    have h_int_0 := h_del_0 u hu
    by_contra hv_ne
    have hv_α : v ∈ Icc (-K.h) (2 * K.h + 1) := ⟨by linarith [hv.1, K.horizon_pos],
      by linarith [hv.2, K.horizon_pos]⟩
    have hv_pos : 0 < (y v).2.1 := lt_of_le_of_ne (hy_inv v hv_α).2.1 (Ne.symm hv_ne)
    let P : ℝ → ℝ := fun τ => K.density τ * (y (u - τ)).2.1
    have hP_cont : ContinuousOn P (Icc 0 K.h) :=
      K.continuousOn.mul (continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
        (hy_cont.comp (continuousOn_const.sub continuousOn_id) fun τ hτ =>
          ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩)
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _))
    have hP_nn : ∀ τ ∈ Icc 0 K.h, 0 ≤ P τ := fun τ hτ => mul_nonneg (K.nonneg τ hτ)
      (hy_inv (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2.1
    have hP_pos : 0 < P τ₀ := by
      dsimp [P]; rw [show u - τ₀ = v from by dsimp [u]; ring]; exact mul_pos hK_pos hv_pos
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousOn_iff.mp hP_cont τ₀ hτ₀ (P τ₀ / 2) (half_pos
      hP_pos)
    let a := max 0 (τ₀ - δ / 2)
    let b := min K.h (τ₀ + δ / 2)
    have hab : a < b := by
      dsimp [a, b]
      exact max_lt (lt_min K.horizon_pos (by linarith [hτ₀.1, hδ]))
        (lt_min (by linarith [hτ₀.2, hδ]) (by linarith))
    have h_int_pos : 0 < ∫ τ in a..b, P τ := by
      have h_ge_c : ∫ _ in a..b, (P τ₀ / 2) ≤ ∫ τ in a..b, P τ := by
        refine intervalIntegral.integral_mono_on hab.le
          (continuousOn_const.intervalIntegrable_of_Icc hab.le)
          ((hP_cont.mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _
            _))).intervalIntegrable_of_Icc
            hab.le) fun τ hτ => ?_
        have hτ_icc : τ ∈ Icc 0 K.h := ⟨(le_max_left _ _).trans hτ.1, hτ.2.trans (min_le_left _ _)⟩
        have h_dτ : dist τ τ₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hτ.1, le_max_right 0 (τ₀ - δ / 2)],
            by linarith [hτ.2, min_le_right K.h (τ₀ + δ / 2)]⟩
        have h_dp := hδ_spec τ hτ_icc h_dτ
        rw [Real.dist_eq] at h_dp
        linarith [abs_lt.mp h_dp]
      rw [intervalIntegral.integral_const, smul_eq_mul] at h_ge_c
      nlinarith
    have h_int_0a : 0 ≤ ∫ τ in (0 : ℝ)..a, P τ := intervalIntegral.integral_nonneg
      (le_max_left _ _) fun τ hτ => hP_nn τ ⟨hτ.1, hτ.2.trans ((min_le_left _ _).trans' hab.le)⟩
    have h_int_b1 : 0 ≤ ∫ τ in b..K.h, P τ := intervalIntegral.integral_nonneg
      (min_le_left _ _) fun τ hτ => hP_nn τ ⟨(le_max_left _ _).trans (hab.le.trans hτ.1), hτ.2⟩
    have h_split1 := intervalIntegral.integral_add_adjacent_intervals
      ((hP_cont.mono (Icc_subset_Icc_right (hab.le.trans (min_le_left _
        _)))).intervalIntegrable_of_Icc
        (μ := volume) (le_max_left _ _))
      ((hP_cont.mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))).intervalIntegrable_of_Icc
        (μ := volume) hab.le)
    have h_split2 := intervalIntegral.integral_add_adjacent_intervals
      ((hP_cont.mono (Icc_subset_Icc_right (min_le_left _ _))).intervalIntegrable_of_Icc
        (μ := volume) ((le_max_left _ _).trans hab.le))
      ((hP_cont.mono (Icc_subset_Icc_left ((le_max_left _ _).trans
        hab.le))).intervalIntegrable_of_Icc
        (μ := volume) (min_le_left _ _))
    linarith
  have hKh_icc : K.h ∈ Icc 0 (2 * K.h + 1) := ⟨K.horizon_pos.le, by linarith [K.horizon_pos]⟩
  have h_deriv_i : HasDerivWithinAt (fun w => (y w).2.1)
      (field p (y K.h) (flow p K f y K.h)).2.1 (Icc 0 (2 * K.h + 1)) K.h :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt K.h
      (hy_deriv K.h hKh_icc)
  have h_deriv_i0 : HasDerivWithinAt (fun w => (y w).2.1) 0 (Icc 0 (2 * K.h + 1)) K.h := by
    refine (hasDerivWithinAt_const K.h (Icc 0 (2 * K.h + 1)) 0).congr_of_eventuallyEq ?_
      (hy_i_0 K.h ⟨K.horizon_pos.le, by linarith⟩)
    filter_upwards [inter_mem_nhdsWithin (Icc 0 (2 * K.h + 1))
      (Iio_mem_nhds (by linarith [K.horizon_pos] : K.h < K.h + 1))] with w hw
    exact hy_i_0 w ⟨hw.1.1, hw.2.le⟩
  have h_eq_r : (field p (y K.h) (flow p K f y K.h)).2.1 = 0 := by
    have h_u := uniqueDiffOn_Icc (by linarith [K.horizon_pos]) K.h hKh_icc
    rw [← h_deriv_i.derivWithin h_u, h_deriv_i0.derivWithin h_u]
  dsimp [field] at h_eq_r
  rw [hy_fl_0 K.h hKh_icc, hy_i_0 K.h ⟨K.horizon_pos.le, by linarith⟩] at h_eq_r
  simp only [mul_zero, sub_zero, zero_add] at h_eq_r
  have h_r_term : (p.δ / (p.μ + p.δ)) * (y K.h).2.2 = 0 := by
    rw [div_mul_eq_mul_div, h_eq_r, zero_div]
  have h_del_Kh : ∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (K.h - τ)..K.h, (y u).2.1 = 0 := by
    have h_zero : ∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (K.h - τ)..K.h, (y u).2.1 =
        ∫ _ in (0 : ℝ)..K.h, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le K.horizon_pos.le] at hτ
      have h_inner : ∫ u in (K.h - τ)..K.h, (y u).2.1 = ∫ _ in (K.h - τ)..K.h, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le (by linarith [hτ.1])] at hu
        exact hy_i_0 u ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, K.horizon_pos]⟩
      rw [h_inner, intervalIntegral.integral_zero, mul_zero]
    rw [h_zero, intervalIntegral.integral_zero]
  have hV_Kh : lyapDFE p K (removal p) y K.h = 0 := by
    dsimp [lyapDFE]
    rw [hy_i_0 K.h ⟨K.horizon_pos.le, by linarith⟩, h_r_term, h_del_Kh]
    ring
  linarith [hy_V K.h hKh_icc]

private lemma dfe_attractive_of_le_one (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) (hR : reproductionNumber p f ≤ 1)
    (x : ℝ → State) (hx : InteriorSolution p K f x) :
    Tendsto x atTop (𝓝 (diseaseFree p)) := by
  let s₀ : ℝ := p.Λ / p.μ
  have hk_nn : 0 ≤ removal p := (removal_pos p).le
  have h_inv : ∀ u ≥ -K.h, 0 ≤ (x u).1 ∧ 0 ≤ (x u).2.1 ∧ 0 ≤ (x u).2.2 ∧
      (u ≥ 0 → (x u).1 + (x u).2.1 + (x u).2.2 ≤ s₀) := by
    intro u hu
    by_cases hu0 : 0 ≤ u
    · have hpi := positive_invariant p K f hf x hx.1 hx.2.1 u hu0
      exact ⟨hpi.1.le, hpi.2.1.le, hpi.2.2.1.le, fun _ => hpi.2.2.2 hx.2.2.le⟩
    · have h_adm := hx.2.1.1 u ⟨hu, le_of_not_ge hu0⟩
      exact ⟨h_adm.1, h_adm.2.1, h_adm.2.2, fun h => False.elim (hu0 h)⟩
  have h_lim_V := dfe_lyapunov_tendsto_zero p K f hf hR hx
  have h_lim_i : Tendsto (fun t => (x t).2.1) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at h_lim_V ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := h_lim_V ε hε
    refine ⟨max T 0, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have htT : T ≤ t := (le_max_left T 0).trans ht
    have h_rel : 0 ≤ (p.δ / (p.μ + p.δ)) * (x t).2.2 := mul_nonneg (div_nonneg p.relapse_nonneg
      (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).le)
      (h_inv t (by linarith [K.horizon_pos])).2.2.1
    have h_del : 0 ≤ removal p * ∫ τ in (0 : ℝ)..K.h,
        K.density τ * ∫ v in (t - τ)..t, (x v).2.1 := by
      refine mul_nonneg hk_nn (intervalIntegral.integral_nonneg K.horizon_pos.le fun τ hτ => ?_)
      refine mul_nonneg (K.nonneg τ hτ) (intervalIntegral.integral_nonneg (by linarith [hτ.1])
        fun v hv => (h_inv v (by linarith [ht0, hv.1, hτ.2])).2.1)
    have hi_le : (x t).2.1 ≤ lyapDFE p K (removal p) x t := by dsimp [lyapDFE]; linarith
    have h_d := hT t htT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lyapDFE_nonneg p K hk_nn ht0 fun u hu =>
      ⟨(h_inv u hu.1).2.1, (h_inv u hu.1).2.2.1⟩)] at h_d
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h_inv t (by linarith [K.horizon_pos])).2.1]
    linarith
  have h_lim_r : Tendsto (fun t => (x t).2.2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at h_lim_i ⊢
    intro ε hε
    let ex : ℝ := p.μ + p.δ
    have h_ex : 0 < ex := add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg
    let ε₁ : ℝ := ε * ex / (2 * p.γ + 2)
    have hε₁ : 0 < ε₁ := div_pos (mul_pos hε h_ex) (by linarith [p.recovery_pos])
    obtain ⟨T₀, hT₀⟩ := h_lim_i ε₁ hε₁
    let T := max T₀ 0
    have hT0 : 0 ≤ T := le_max_right _ _
    have h_exp_lim : Tendsto (fun t => |(x T).2.2| * Real.exp (-ex * (t - T))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => -ex * (t - T)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr h_ex)
          (tendsto_atTop_add_const_right _ (-T) tendsto_id)
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
    rw [Metric.tendsto_atTop] at h_exp_lim
    obtain ⟨T₁, hT₁⟩ := h_exp_lim (ε / 2) (half_pos hε)
    refine ⟨max T T₁, fun t ht => ?_⟩
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have htT₁ : T₁ ≤ t := (le_max_right _ _).trans ht
    have hr_cont : ContinuousOn (fun u => (x u).2.2) (Icc T t) :=
      continuous_snd.continuousOn.comp (continuous_snd.continuousOn.comp
        (hx.1.1.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr (neg_nonpos.mpr K.horizon_pos.le |>.trans hT0))))
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
    have hb_cont : ContinuousOn (fun u => p.γ * (x u).2.1) (Icc T t) :=
      continuousOn_const.mul (continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
        (hx.1.1.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr (neg_nonpos.mpr K.horizon_pos.le |>.trans hT0))))
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _))
    have hr_deriv : ∀ u ∈ Icc T t, HasDerivWithinAt (fun v => (x v).2.2)
        (p.γ * (x u).2.1 - ex * (x u).2.2) (Icc T t) u := fun u hu =>
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u
        ((hx.1.2 u (hT0.trans hu.1)).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT0)))
    have h_damp := linear_damping_abs h_ex (mul_nonneg p.recovery_pos.le hε₁.le) htT hr_cont hb_cont
      hr_deriv (fun u hu => by
        rw [abs_mul, abs_of_pos p.recovery_pos]
        have h_du := hT₀ u ((le_max_left T₀ 0).trans hu.1)
        rw [Real.dist_eq, sub_zero] at h_du
        exact mul_le_mul_of_nonneg_left h_du.le p.recovery_pos.le)
    have h_exp_term : |(x T).2.2| * Real.exp (-ex * (t - T)) < ε / 2 := by
      have h_d := hT₁ t htT₁
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
        at h_d
      exact h_d
    have h_m_term : p.γ * ε₁ / ex * (1 - Real.exp (-ex * (t - T))) ≤ ε / 2 := by
      have h_1_sub : 1 - Real.exp (-ex * (t - T)) ≤ 1 := by linarith [Real.exp_pos (-ex * (t - T))]
      have h_ge0 : 0 ≤ p.γ * ε₁ / ex :=
        div_nonneg (mul_nonneg p.recovery_pos.le hε₁.le) h_ex.le
      calc p.γ * ε₁ / ex * (1 - Real.exp (-ex * (t - T)))
          ≤ p.γ * ε₁ / ex * 1 := mul_le_mul_of_nonneg_left h_1_sub h_ge0
        _ = p.γ * (ε * ex / (2 * p.γ + 2)) / ex := by dsimp [ε₁]; ring
        _ = ε * (p.γ / (2 * p.γ + 2)) := by field_simp [h_ex.ne']
        _ ≤ ε * (1 / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hε.le
            rw [div_le_div_iff₀ (by linarith [p.recovery_pos]) two_pos]
            linarith [p.recovery_pos]
        _ = ε / 2 := by ring
    rw [Real.dist_eq, sub_zero]
    linarith
  have h_lim_N : Tendsto (fun t => s₀ - ((x t).1 + (x t).2.1 + (x t).2.2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at h_lim_i ⊢
    intro ε hε
    let ε₁ : ℝ := ε * p.μ / (2 * p.c + 2)
    have hε₁ : 0 < ε₁ := div_pos (mul_pos hε p.death_pos) (by linarith [p.diseaseDeath_nonneg])
    obtain ⟨T₀, hT₀⟩ := h_lim_i ε₁ hε₁
    let T := max T₀ 0
    have hT0 : 0 ≤ T := le_max_right _ _
    let y : ℝ → ℝ := fun u => s₀ - ((x u).1 + (x u).2.1 + (x u).2.2)
    have h_exp_lim : Tendsto (fun t => |y T| * Real.exp (-p.μ * (t - T))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => -p.μ * (t - T)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr p.death_pos)
          (tendsto_atTop_add_const_right _ (-T) tendsto_id)
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
    rw [Metric.tendsto_atTop] at h_exp_lim
    obtain ⟨T₁, hT₁⟩ := h_exp_lim (ε / 2) (half_pos hε)
    refine ⟨max T T₁, fun t ht => ?_⟩
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have htT₁ : T₁ ≤ t := (le_max_right _ _).trans ht
    have hy_cont : ContinuousOn y (Icc T t) := by
      have hx_c : ContinuousOn x (Icc T t) := hx.1.1.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ((neg_nonpos.mpr K.horizon_pos.le).trans hT0)))
      exact continuousOn_const.sub (((continuous_fst.continuousOn.comp hx_c (fun _ _ => mem_univ
        _)).add
        (continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp hx_c
          (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _))).add
        (continuous_snd.continuousOn.comp (continuous_snd.continuousOn.comp hx_c
          (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)))
    have hb_cont : ContinuousOn (fun u => p.c * (x u).2.1) (Icc T t) :=
      continuousOn_const.mul (continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp
        (hx.1.1.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr ((neg_nonpos.mpr K.horizon_pos.le).trans hT0))))
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _))
    have hy_deriv : ∀ u ∈ Icc T t, HasDerivWithinAt y (p.c * (x u).2.1 - p.μ * y u) (Icc T t) u :=
      by
      intro u hu
      have h_dx : HasDerivWithinAt x (field p (x u) (flow p K f x u)) (Icc T t) u :=
        (hx.1.2 u (hT0.trans hu.1)).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT0))
      have hd1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt u h_dx
      have hd2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u h_dx
      have hd3 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u h_dx
      exact ((hasDerivWithinAt_const u (Icc T t) s₀).sub ((hd1.add hd2).add hd3)).congr_deriv (by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd']
        dsimp [y, field, s₀]; field_simp [p.death_pos.ne']; ring)
    have h_damp := linear_damping_abs p.death_pos (mul_nonneg p.diseaseDeath_nonneg hε₁.le) htT
      hy_cont hb_cont hy_deriv (fun u hu => by
        rw [abs_mul, abs_of_nonneg p.diseaseDeath_nonneg]
        have h_du := hT₀ u ((le_max_left T₀ 0).trans hu.1)
        rw [Real.dist_eq, sub_zero] at h_du
        exact mul_le_mul_of_nonneg_left h_du.le p.diseaseDeath_nonneg)
    have h_exp_term : |y T| * Real.exp (-p.μ * (t - T)) < ε / 2 := by
      have h_d := hT₁ t htT₁
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
        at h_d
      exact h_d
    have h_m_term : p.c * ε₁ / p.μ * (1 - Real.exp (-p.μ * (t - T))) ≤ ε / 2 := by
      have h_1_sub : 1 - Real.exp (-p.μ * (t - T)) ≤ 1 := by linarith [Real.exp_pos (-p.μ * (t -
        T))]
      have h_ge0 : 0 ≤ p.c * ε₁ / p.μ :=
        div_nonneg (mul_nonneg p.diseaseDeath_nonneg hε₁.le) p.death_pos.le
      calc p.c * ε₁ / p.μ * (1 - Real.exp (-p.μ * (t - T)))
          ≤ p.c * ε₁ / p.μ * 1 := mul_le_mul_of_nonneg_left h_1_sub h_ge0
        _ = p.c * (ε * p.μ / (2 * p.c + 2)) / p.μ := by dsimp [ε₁]; ring
        _ = ε * (p.c / (2 * p.c + 2)) := by field_simp [p.death_pos.ne']
        _ ≤ ε * (1 / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hε.le
            rw [div_le_div_iff₀ (by linarith [p.diseaseDeath_nonneg]) two_pos]
            linarith [p.diseaseDeath_nonneg]
        _ = ε / 2 := by ring
    rw [Real.dist_eq, sub_zero]
    linarith
  have h_lim_s : Tendsto (fun t => (x t).1) atTop (𝓝 s₀) := by
    have h_eq : (fun t => (x t).1) =
        fun t => s₀ - (s₀ - ((x t).1 + (x t).2.1 + (x t).2.2)) - (x t).2.1 - (x t).2.2 := by
      funext t; ring
    rw [h_eq]
    simpa using (((tendsto_const_nhds (x := s₀)).sub h_lim_N).sub h_lim_i).sub h_lim_r
  simpa only [← nhds_prod_eq, diseaseFree] using h_lim_s.prodMk (h_lim_i.prodMk h_lim_r)

end DFEStability

/-- Let $\Lambda, \mu, \beta, \gamma > 0$ and $c, \delta \ge 0$ be the recruitment, natural death,
transmission, recovery, disease-death and relapse rates (`Rates`), let $g \ge 0$ be continuous on
$[0, h]$, $h > 0$, with $\int_0^h g = 1$ (`Kernel`), and let $f$ be an incidence function
(`IsIncidence`: (H1)–(H3), $C^1$ on the open quadrant and continuous on the closed nonnegative
quadrant). Consider the solutions $(s, i, r)$ of the SIRI system with distributed delay and relapse
(`IsSolution`) whose history is nonnegative on $[-h, 0]$ and which satisfy $s(0), i(0), r(0) > 0$
and $s(0) + i(0) + r(0) < \Lambda/\mu$ (`InteriorSolution`). Let
$R_0 = \beta\, \partial_i^+ f(\Lambda/\mu, 0) / \bigl(\mu + c + \gamma - \delta\gamma/(\mu +
\delta)\bigr)$, where $\partial_i^+ f(\Lambda/\mu, 0)$ is the right derivative of
$i \mapsto f(\Lambda/\mu, i)$ at $0$ (`reproductionNumber`). Then the disease-free equilibrium
$E_0 = (\Lambda/\mu, 0, 0)$ is globally asymptotically stable for these solutions
(`GloballyAsymptoticallyStable`: for every $\varepsilon > 0$ there is $\eta > 0$ such that every
such solution within $\eta$ of $E_0$ on $[-h, 0]$ stays within $\varepsilon$ of $E_0$ for all
$t \ge 0$, in the max distance on $\mathbb{R}^3$, and every such solution tends to $E_0$ as
$t \to \infty$) if and only if $R_0 \le 1$.

Source: Elazzouzi et al. (2019), §4.2, Theorem 3. -/
public theorem diseaseFree_stable_iff (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) :
    GloballyAsymptoticallyStable p K f (diseaseFree p) ↔ reproductionNumber p f ≤ 1 := by
  constructor
  · intro hGAS
    by_contra hR
    push Not at hR
    exact dfe_instability_of_gt p K f hf hR hGAS
  · intro hR
    exact ⟨dfe_lyapunov_stable p K f hf hR, dfe_attractive_of_le_one p K f hf hR⟩

section EndemicStability

private noncomputable def Φ (z : ℝ) : ℝ := z - 1 - Real.log z

private lemma Φ_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ Φ z := by
  dsimp [Φ]; linarith [Real.log_le_sub_one_of_pos hz]

private lemma Φ_eq_zero_iff {z : ℝ} (hz : 0 < z) : Φ z = 0 ↔ z = 1 := by
  constructor
  · intro h
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos hz hne
    dsimp [Φ] at h
    linarith
  · rintro rfl; simp [Φ]

private lemma Φ_hasDerivAt {z : ℝ} (hz : 0 < z) : HasDerivAt Φ (1 - z⁻¹) z :=
  (((hasDerivAt_id z).sub (hasDerivAt_const z 1)).sub (Real.hasDerivAt_log hz.ne')).congr_deriv
    (by ring)

private lemma Φ_continuousOn : ContinuousOn Φ (Ioi 0) :=
  (continuous_id.sub continuous_const).continuousOn.sub
    (Real.continuousOn_log.mono fun _ hz => ne_of_gt hz)

private noncomputable def lyapEndemic (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (e : State)
    (x : ℝ → State) (t : ℝ) : ℝ :=
  ((x t).1 - e.1 - ∫ u in e.1..(x t).1, f (e.1, e.2.1) / f (u, e.2.1)) +
    e.2.1 * Φ ((x t).2.1 / e.2.1) +
    (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x t).2.2 / e.2.2) +
    p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t - τ)..t,
      Φ ((x u).2.1 / e.2.1)

private lemma f_pos_of_pos {f : ℝ × ℝ → ℝ} (hf : IsIncidence f) {s i : ℝ}
    (hs : 0 < s) (hi : 0 < i) : 0 < f (s, i) := by
  have h0 := hf.zero_left i hi.le
  rw [← h0]
  exact hf.susceptible i hi le_rfl hs.le hs

private lemma lyapEndemic_integrand_nonpos (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) (e : State) (he : IsEndemic p f e)
    (s i r : ℝ) (hs : 0 < s) (hi : 0 < i) (hr : 0 < r)
    (i_del : ℝ → ℝ) (hi_del_pos : ∀ τ ∈ Icc (0 : ℝ) K.h, 0 < i_del τ)
    (hi_del_cont : ContinuousOn i_del (Icc 0 K.h)) :
    p.μ * (e.1 - s) * (1 - f (e.1, e.2.1) / f (s, e.2.1)) +
      p.δ * e.2.2 * (2 - (e.2.1 * r) / (i * e.2.2) - (i * e.2.2) / (e.2.1 * r)) +
      p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
        (-Φ (f (e.1, e.2.1) / f (s, e.2.1)) -
          Φ ((e.2.1 / i) * (f (s, i_del τ) / f (e.1, e.2.1))) +
          (f (s, i_del τ) / f (s, e.2.1) - i_del τ / e.2.1 +
            Real.log ((i_del τ / e.2.1) / (f (s, i_del τ) / f (s, e.2.1))))) ≤ 0 := by
  have hs_e : 0 < e.1 := he.2.1
  have hi_e : 0 < e.2.1 := he.2.2.1
  have hr_e : 0 < e.2.2 := he.2.2.2
  have hf_e : 0 < f (e.1, e.2.1) := f_pos_of_pos hf hs_e hi_e
  have hf_se : 0 < f (s, e.2.1) := f_pos_of_pos hf hs hi_e
  have h_term1 : p.μ * (e.1 - s) * (1 - f (e.1, e.2.1) / f (s, e.2.1)) ≤ 0 := by
    rcases le_total s e.1 with hle | hge
    · have hf_le : f (s, e.2.1) ≤ f (e.1, e.2.1) := (hf.susceptible e.2.1 hi_e).monotoneOn hs.le
        hs_e.le hle
      have h1 : 1 - f (e.1, e.2.1) / f (s, e.2.1) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hf_se]; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.death_pos.le (by linarith)) h1
    · have hf_ge : f (e.1, e.2.1) ≤ f (s, e.2.1) := (hf.susceptible e.2.1 hi_e).monotoneOn hs_e.le
        hs.le hge
      have h1 : 0 ≤ 1 - f (e.1, e.2.1) / f (s, e.2.1) := by
        rw [sub_nonneg, div_le_one hf_se]; exact hf_ge
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos p.death_pos.le
        (by linarith)) h1
  have h_term2 : p.δ * e.2.2 * (2 - (e.2.1 * r) / (i * e.2.2) - (i * e.2.2) / (e.2.1 * r)) ≤ 0 := by
    let z := (e.2.1 * r) / (i * e.2.2)
    have hz : 0 < z := div_pos (mul_pos hi_e hr) (mul_pos hi hr_e)
    have h_amgm : 2 - z - z⁻¹ ≤ 0 := by
      have hsq : 0 ≤ (z - 1) ^ 2 := sq_nonneg _
      have h_eq : 2 - z - z⁻¹ = -((z - 1) ^ 2 / z) := by field_simp [hz.ne']; ring
      rw [h_eq, neg_nonpos]
      exact div_nonneg hsq hz.le
    have h_inv : z⁻¹ = (i * e.2.2) / (e.2.1 * r) := by simp [z]
    rw [← h_inv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.relapse_nonneg hr_e.le) h_amgm
  have h_term3 : p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
      (-Φ (f (e.1, e.2.1) / f (s, e.2.1)) -
        Φ ((e.2.1 / i) * (f (s, i_del τ) / f (e.1, e.2.1))) +
        (f (s, i_del τ) / f (s, e.2.1) - i_del τ / e.2.1 +
          Real.log ((i_del τ / e.2.1) / (f (s, i_del τ) / f (s, e.2.1))))) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.transmission_pos.le hf_e.le) ?_
    have h_zero : ∫ _ in (0 : ℝ)..K.h, (0 : ℝ) = 0 := intervalIntegral.integral_zero
    conv_rhs => rw [← h_zero]
    refine intervalIntegral.integral_mono_on K.horizon_pos.le ?_
      ((continuousOn_const (c := (0 : ℝ))).intervalIntegrable_of_Icc (μ := volume)
        K.horizon_pos.le) fun τ hτ => ?_
    · have hf_c : ContinuousOn (fun τ => f (s, i_del τ)) (Icc 0 K.h) :=
        hf.continuousOn.comp (continuousOn_const.prodMk hi_del_cont)
          fun τ hτ => ⟨hs.le, (hi_del_pos τ hτ).le⟩
      have hΦ1 : ContinuousOn (fun τ => Φ (f (e.1, e.2.1) / f (s, e.2.1))) (Icc 0 K.h) :=
        continuousOn_const
      have hΦ2 : ContinuousOn (fun τ => Φ ((e.2.1 / i) * (f (s, i_del τ) / f (e.1, e.2.1))))
          (Icc 0 K.h) :=
        Φ_continuousOn.comp (continuousOn_const.mul (hf_c.div_const _))
          fun τ hτ => mul_pos (div_pos hi_e hi) (div_pos (f_pos_of_pos hf hs (hi_del_pos τ hτ))
            hf_e)
      have h3 : ContinuousOn (fun τ => f (s, i_del τ) / f (s, e.2.1) - i_del τ / e.2.1 +
          Real.log ((i_del τ / e.2.1) / (f (s, i_del τ) / f (s, e.2.1)))) (Icc 0 K.h) := by
        refine (((hf_c.div_const _).sub (hi_del_cont.div_const _)).add ?_)
        refine (Real.continuousOn_log.comp ((hi_del_cont.div_const _).div (hf_c.div_const _)
          fun τ hτ => (div_pos (f_pos_of_pos hf hs (hi_del_pos τ hτ)) hf_se).ne')
          fun τ hτ => (div_pos (div_pos (hi_del_pos τ hτ) hi_e)
            (div_pos (f_pos_of_pos hf hs (hi_del_pos τ hτ)) hf_se)).ne')
      exact (K.continuousOn.mul ((hΦ1.neg.sub hΦ2).add h3)).intervalIntegrable_of_Icc
        K.horizon_pos.le
    · have hi_τ : 0 < i_del τ := hi_del_pos τ hτ
      have hf_sτ : 0 < f (s, i_del τ) := f_pos_of_pos hf hs hi_τ
      have hΦ_1 : 0 ≤ Φ (f (e.1, e.2.1) / f (s, e.2.1)) := Φ_nonneg (div_pos hf_e hf_se)
      have hΦ_2 : 0 ≤ Φ ((e.2.1 / i) * (f (s, i_del τ) / f (e.1, e.2.1))) :=
        Φ_nonneg (mul_pos (div_pos hi_e hi) (div_pos hf_sτ hf_e))
      let u := i_del τ / e.2.1
      let w := f (s, i_del τ) / f (s, e.2.1)
      have hu : 0 < u := div_pos hi_τ hi_e
      have hw : 0 < w := div_pos hf_sτ hf_se
      have h_log_le : Real.log (u / w) ≤ u / w - 1 := Real.log_le_sub_one_of_pos (div_pos hu hw)
      have h_prod_nn : 0 ≤ (u - w) * (w - 1) := by
        rcases le_total (i_del τ) e.2.1 with hle | hge
        · have hw_le : w ≤ 1 := by
            dsimp [w]; rw [div_le_one hf_se]
            exact hf.infective s hs.le hi_τ hi_e hle
          have hu_le : u ≤ w := by
            have h_ant := hf.ratio_anti s hs.le hi_τ hi_e hle
            dsimp [u, w]
            rw [div_le_div_iff₀ hi_e hf_se]
            rw [div_le_div_iff₀ hi_e hi_τ] at h_ant
            nlinarith
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · have hw_ge : 1 ≤ w := by
            dsimp [w]; rw [one_le_div hf_se]
            exact hf.infective s hs.le hi_e hi_τ hge
          have hw_le : w ≤ u := by
            have h_ant := hf.ratio_anti s hs.le hi_e hi_τ hge
            dsimp [u, w]
            rw [div_le_div_iff₀ hf_se hi_e]
            rw [div_le_div_iff₀ hi_τ hi_e] at h_ant
            nlinarith
          exact mul_nonneg (by linarith) (by linarith)
      have h_uw : w - u + Real.log (u / w) ≤ 0 := by
        have h_eq : w - u + (u / w - 1) = -((u - w) * (w - 1) / w) := by
          field_simp [hw.ne']; ring
        have h_neg : -((u - w) * (w - 1) / w) ≤ 0 :=
          neg_nonpos.mpr (div_nonneg h_prod_nn hw.le)
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (K.nonneg τ hτ) (by dsimp [u, w] at h_uw; linarith)
  linarith

private lemma lyapEndemic_diff (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (e : State) (he : IsEndemic p f e) (x : ℝ → State) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hcont : ContinuousOn x (Icc (-K.h) t₂))
    (hpos : ∀ u ∈ Icc (-K.h) t₂, 0 < (x u).1 ∧ 0 < (x u).2.1 ∧ 0 < (x u).2.2)
    (hderiv : ∀ u ∈ Icc t₁ t₂, HasDerivWithinAt x (field p (x u) (flow p K f x u)) (Icc t₁ t₂) u) :
    lyapEndemic p K f e x t₂ - lyapEndemic p K f e x t₁ =
      ∫ u in t₁..t₂,
        (p.μ * (e.1 - (x u).1) * (1 - f (e.1, e.2.1) / f ((x u).1, e.2.1)) +
          p.δ * e.2.2 *
            (2 - (e.2.1 * (x u).2.2) / ((x u).2.1 * e.2.2) -
              ((x u).2.1 * e.2.2) / (e.2.1 * (x u).2.2)) +
          p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
            (-Φ (f (e.1, e.2.1) / f ((x u).1, e.2.1)) -
              Φ ((e.2.1 / (x u).2.1) * (f ((x u).1, (x (u - τ)).2.1) / f (e.1, e.2.1))) +
              (f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1) - (x (u - τ)).2.1 / e.2.1 +
                Real.log (((x (u - τ)).2.1 / e.2.1) /
                  (f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1)))))) := by
  have hs_e : 0 < e.1 := he.2.1
  have hi_e : 0 < e.2.1 := he.2.2.1
  have hr_e : 0 < e.2.2 := he.2.2.2
  have hf_e : 0 < f (e.1, e.2.1) := f_pos_of_pos hf hs_e hi_e
  have h_sub_icc : Icc t₁ t₂ ⊆ Icc (-K.h) t₂ :=
    Icc_subset_Icc_left (by linarith [K.horizon_pos])
  have h_cont_s : ContinuousOn (fun u => (x u).1) (Icc (-K.h) t₂) :=
    continuous_fst.continuousOn.comp hcont (fun _ _ => mem_univ _)
  have h_cont_i : ContinuousOn (fun u => (x u).2.1) (Icc (-K.h) t₂) :=
    (continuous_fst.comp continuous_snd).continuousOn.comp hcont (fun _ _ => mem_univ _)
  have h_cont_r : ContinuousOn (fun u => (x u).2.2) (Icc (-K.h) t₂) :=
    (continuous_snd.comp continuous_snd).continuousOn.comp hcont (fun _ _ => mem_univ _)
  have h_flow_cont : ContinuousOn (fun u => flow p K f x u) (Icc t₁ t₂) :=
    flow_continuousOn_Icc p K f hf x ht₁ ht₁₂ hcont
      fun u hu => ⟨(hpos u hu).1.le, (hpos u hu).2.1.le⟩
  have h_fld1_cont : ContinuousOn (fun u => (field p (x u) (flow p K f x u)).1) (Icc t₁ t₂) :=
    (continuousOn_const.sub (continuousOn_const.mul (h_cont_s.mono h_sub_icc))).sub h_flow_cont
  have h_fld2_cont : ContinuousOn (fun u => (field p (x u) (flow p K f x u)).2.1) (Icc t₁ t₂) :=
    (h_flow_cont.sub (continuousOn_const.mul (h_cont_i.mono h_sub_icc))).add
      (continuousOn_const.mul (h_cont_r.mono h_sub_icc))
  have h_fld3_cont : ContinuousOn (fun u => (field p (x u) (flow p K f x u)).2.2) (Icc t₁ t₂) :=
    (continuousOn_const.mul (h_cont_i.mono h_sub_icc)).sub
      (continuousOn_const.mul (h_cont_r.mono h_sub_icc))
  -- 1. `V_S` difference
  let gS : ℝ → ℝ := fun s => s - e.1 - ∫ v in e.1..s, f (e.1, e.2.1) / f (v, e.2.1)
  have hgS_cont_ioi : ContinuousOn (fun v => f (e.1, e.2.1) / f (v, e.2.1)) (Ioi 0) :=
    continuousOn_const.div (hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun v hv => ⟨hv.le, hi_e.le⟩) fun v hv => (f_pos_of_pos hf hv hi_e).ne'
  have hgS_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt gS (1 - f (e.1, e.2.1) / f (s, e.2.1)) s := by
    intro s hs
    have h_int : IntervalIntegrable (fun v => f (e.1, e.2.1) / f (v, e.2.1)) volume e.1 s := by
      refine (hgS_cont_ioi.mono fun v hv => ?_).intervalIntegrable
      rw [mem_uIcc] at hv
      rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hs_e.trans_le h1
      · exact hs.trans_le h1
    have h_ca : ContinuousAt (fun v => f (e.1, e.2.1) / f (v, e.2.1)) s :=
      hgS_cont_ioi.continuousAt (Ioi_mem_nhds hs)
    have h_id := intervalIntegral.integral_hasDerivAt_right h_int
      (hgS_cont_ioi.stronglyMeasurableAtFilter isOpen_Ioi s hs) h_ca
    exact (((hasDerivAt_id s).sub (hasDerivAt_const s e.1)).sub h_id).congr_deriv (by ring)
  have hgS_cont : ContinuousOn (fun u => gS (x u).1) (Icc t₁ t₂) := by
    refine ContinuousOn.comp (fun s hs => (hgS_deriv s hs).continuousAt.continuousWithinAt)
      (h_cont_s.mono h_sub_icc) fun u hu => (hpos u (h_sub_icc hu)).1
  have h_fse_cont : ContinuousOn (fun u => 1 - f (e.1, e.2.1) / f ((x u).1, e.2.1)) (Icc t₁ t₂) :=
    continuousOn_const.sub (hgS_cont_ioi.comp (h_cont_s.mono h_sub_icc)
      fun u hu => (hpos u (h_sub_icc hu)).1)
  have h_vs_diff : gS (x t₂).1 - gS (x t₁).1 = ∫ u in t₁..t₂,
      (1 - f (e.1, e.2.1) / f ((x u).1, e.2.1)) * (field p (x u) (flow p K f x u)).1 := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ hgS_cont (fun u hu => ?_)
      ((h_fse_cont.mul h_fld1_cont).intervalIntegrable_of_Icc ht₁₂)).symm
    have hmem : Icc t₁ t₂ ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
    have h_dx := (hderiv u ⟨hu.1.le, hu.2.le⟩).hasDerivAt hmem
    have h_ds := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u h_dx
    exact (hgS_deriv (x u).1 (hpos u (h_sub_icc ⟨hu.1.le, hu.2.le⟩)).1).comp u h_ds
  -- 2. `V_I` difference
  have h_vi_cont : ContinuousOn (fun u => e.2.1 * Φ ((x u).2.1 / e.2.1)) (Icc t₁ t₂) :=
    continuousOn_const.mul (Φ_continuousOn.comp ((h_cont_i.mono h_sub_icc).div_const _)
      fun u hu => div_pos (hpos u (h_sub_icc hu)).2.1 hi_e)
  have h_vi_ic : ContinuousOn (fun u => 1 - e.2.1 / (x u).2.1) (Icc t₁ t₂) :=
    continuousOn_const.sub (continuousOn_const.div (h_cont_i.mono h_sub_icc)
      fun u hu => (hpos u (h_sub_icc hu)).2.1.ne')
  have h_vi_diff : e.2.1 * Φ ((x t₂).2.1 / e.2.1) - e.2.1 * Φ ((x t₁).2.1 / e.2.1) =
      ∫ u in t₁..t₂, (1 - e.2.1 / (x u).2.1) * (field p (x u) (flow p K f x u)).2.1 := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ h_vi_cont (fun u hu => ?_)
      ((h_vi_ic.mul h_fld2_cont).intervalIntegrable_of_Icc ht₁₂)).symm
    have hmem : Icc t₁ t₂ ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
    have h_dx := (hderiv u ⟨hu.1.le, hu.2.le⟩).hasDerivAt hmem
    have h_di := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u h_dx
    have hi_u : 0 < (x u).2.1 := (hpos u (h_sub_icc ⟨hu.1.le, hu.2.le⟩)).2.1
    have h_comp := ((Φ_hasDerivAt (div_pos hi_u hi_e)).comp u (h_di.div_const e.2.1)).const_mul
      e.2.1
    exact h_comp.congr_deriv (by dsimp; rw [inv_div]; field_simp [hi_e.ne', hi_u.ne'])
  -- 3. `V_R` difference
  have h_vr_cont : ContinuousOn (fun u => (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x u).2.2 / e.2.2))
      (Icc t₁ t₂) :=
    continuousOn_const.mul (Φ_continuousOn.comp ((h_cont_r.mono h_sub_icc).div_const _)
      fun u hu => div_pos (hpos u (h_sub_icc hu)).2.2 hr_e)
  have h_vr_ic : ContinuousOn (fun u => (p.δ / (p.μ + p.δ)) * (1 - e.2.2 / (x u).2.2))
      (Icc t₁ t₂) :=
    continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.div
      (h_cont_r.mono h_sub_icc) fun u hu => (hpos u (h_sub_icc hu)).2.2.ne'))
  have h_vr_diff : (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x t₂).2.2 / e.2.2) -
      (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x t₁).2.2 / e.2.2) =
      ∫ u in t₁..t₂, (p.δ / (p.μ + p.δ)) * (1 - e.2.2 / (x u).2.2) *
        (field p (x u) (flow p K f x u)).2.2 := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ h_vr_cont (fun u hu => ?_)
      ((h_vr_ic.mul h_fld3_cont).intervalIntegrable_of_Icc ht₁₂)).symm
    have hmem : Icc t₁ t₂ ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
    have h_dx := (hderiv u ⟨hu.1.le, hu.2.le⟩).hasDerivAt hmem
    have h_dr := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u h_dx
    have hr_u : 0 < (x u).2.2 := (hpos u (h_sub_icc ⟨hu.1.le, hu.2.le⟩)).2.2
    have h_comp := ((Φ_hasDerivAt (div_pos hr_u hr_e)).comp u
      (h_dr.div_const e.2.2)).const_mul ((p.δ / (p.μ + p.δ)) * e.2.2)
    have hμδ : p.μ + p.δ ≠ 0 := (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).ne'
    exact h_comp.congr_deriv (by dsimp; rw [inv_div]; field_simp [hμδ, hr_e.ne', hr_u.ne'])
  -- 4. `V_D` difference
  let ψ : ℝ → ℝ := fun u => Φ ((x u).2.1 / e.2.1)
  have hψ_cont : ContinuousOn ψ (Icc (-K.h) t₂) :=
    Φ_continuousOn.comp (h_cont_i.div_const _) fun u hu => div_pos (hpos u hu).2.1 hi_e
  have h_d_pt : ∀ τ ∈ Icc (0 : ℝ) K.h,
      (∫ u in (t₂ - τ)..t₂, ψ u) - (∫ u in (t₁ - τ)..t₁, ψ u) =
        ∫ u in t₁..t₂, (ψ u - ψ (u - τ)) := by
    intro τ hτ
    have h_int_big : IntervalIntegrable ψ volume (t₁ - τ) t₂ :=
      (hψ_cont.mono (Icc_subset_Icc_left (by linarith [ht₁, hτ.2]))).intervalIntegrable_of_Icc
        (by linarith [ht₁₂, hτ.1])
    have h1 : (∫ u in (t₁ - τ)..t₁, ψ u) + (∫ u in t₁..t₂, ψ u) = ∫ u in (t₁ - τ)..t₂, ψ u := by
      refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
      · refine h_int_big.mono_set ?_
        rw [uIcc_of_le (by linarith [hτ.1]), uIcc_of_le (by linarith [ht₁₂, hτ.1])]
        exact Icc_subset_Icc_right (by linarith [ht₁₂])
      · refine h_int_big.mono_set ?_
        rw [uIcc_of_le ht₁₂, uIcc_of_le (by linarith [ht₁₂, hτ.1])]
        exact Icc_subset_Icc_left (by linarith [hτ.1])
    have h2 : (∫ u in (t₁ - τ)..(t₂ - τ), ψ u) + (∫ u in (t₂ - τ)..t₂, ψ u) =
        ∫ u in (t₁ - τ)..t₂, ψ u := by
      refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
      · refine h_int_big.mono_set ?_
        rw [uIcc_of_le (by linarith [ht₁₂]), uIcc_of_le (by linarith [ht₁₂, hτ.1])]
        exact Icc_subset_Icc_right (by linarith [hτ.1])
      · refine h_int_big.mono_set ?_
        rw [uIcc_of_le (by linarith [hτ.1]), uIcc_of_le (by linarith [ht₁₂, hτ.1])]
        exact Icc_subset_Icc_left (by linarith [ht₁₂])
    have h3 : (∫ u in (t₁ - τ)..(t₂ - τ), ψ u) = ∫ u in t₁..t₂, ψ (u - τ) := by
      simp [intervalIntegral.integral_comp_sub_right]
    have h_int_u : IntervalIntegrable ψ volume t₁ t₂ :=
      (hψ_cont.mono h_sub_icc).intervalIntegrable_of_Icc ht₁₂
    have h_int_uτ : IntervalIntegrable (fun u => ψ (u - τ)) volume t₁ t₂ := by
      have h_sub : ContinuousOn (fun u => u - τ) (Icc t₁ t₂) :=
        continuousOn_id.sub continuousOn_const
      refine (hψ_cont.comp h_sub fun u hu => ⟨by linarith [ht₁, hu.1, hτ.2],
        by linarith [hu.2, hτ.1]⟩).intervalIntegrable_of_Icc ht₁₂
    rw [intervalIntegral.integral_sub h_int_u h_int_uτ, ← h3]
    linarith
  let H : ℝ × ℝ → ℝ := fun q => K.density q.2 * (ψ q.1 - ψ (q.1 - q.2))
  have hH_cont : ContinuousOn H (Icc t₁ t₂ ×ˢ Icc 0 K.h) := by
    refine (K.continuousOn.comp continuous_snd.continuousOn
      (fun q (hq : q ∈ Icc t₁ t₂ ×ˢ Icc 0 K.h) => hq.2)).mul ?_
    refine (hψ_cont.comp continuous_fst.continuousOn
      (fun q (hq : q ∈ Icc t₁ t₂ ×ˢ Icc 0 K.h) => h_sub_icc hq.1)).sub ?_
    exact hψ_cont.comp (continuous_fst.sub continuous_snd).continuousOn
      fun q hq => ⟨by linarith [ht₁, hq.1.1, hq.2.2], by linarith [hq.1.2, hq.2.1]⟩
  have h_swap : (∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in t₁..t₂, (ψ u - ψ (u - τ))) =
      ∫ u in t₁..t₂, (ψ u - ∫ τ in (0 : ℝ)..K.h, K.density τ * ψ (u - τ)) := by
    have h_mul : ∀ τ ∈ Icc (0 : ℝ) K.h,
        K.density τ * (∫ u in t₁..t₂, (ψ u - ψ (u - τ))) = ∫ u in t₁..t₂, H (u, τ) := fun τ _ => by
      rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr fun τ hτ => h_mul τ (uIcc_of_le K.horizon_pos.le ▸ hτ)]
    rw [intervalIntegral_swap ht₁₂ K.horizon_pos.le hH_cont]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' : u ∈ Icc t₁ t₂ := uIcc_of_le ht₁₂ ▸ hu
    have h_int1 : IntervalIntegrable (fun τ => K.density τ * ψ u) volume 0 K.h :=
      (K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc K.horizon_pos.le
    have h_int2 : IntervalIntegrable (fun τ => K.density τ * ψ (u - τ)) volume 0 K.h := by
      have h_sub : ContinuousOn (fun τ => u - τ) (Icc 0 K.h) :=
        continuousOn_const.sub continuousOn_id
      exact (K.continuousOn.mul (hψ_cont.comp h_sub fun τ hτ =>
        ⟨by linarith [ht₁, hu'.1, hτ.2], by linarith [hu'.2, hτ.1]⟩)).intervalIntegrable_of_Icc
        K.horizon_pos.le
    simp_rw [H, mul_sub]
    rw [intervalIntegral.integral_sub h_int1 h_int2, intervalIntegral.integral_mul_const,
      K.normalized, one_mul]
  have h_d_diff : (∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t₂ - τ)..t₂, ψ u) -
      (∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t₁ - τ)..t₁, ψ u) =
      ∫ u in t₁..t₂, (ψ u - ∫ τ in (0 : ℝ)..K.h, K.density τ * ψ (u - τ)) := by
    have h_int_t : ∀ t ∈ Icc t₁ t₂, IntervalIntegrable
        (fun τ => K.density τ * ∫ u in (t - τ)..t, ψ u) volume 0 K.h := fun t ht => by
      refine (K.continuousOn.mul ?_).intervalIntegrable_of_Icc K.horizon_pos.le
      let I_ψ := fun s => ∫ u in (-K.h)..s, ψ u
      have hI_cont : ContinuousOn I_ψ (Icc (-K.h) t₂) := by
        obtain ⟨M_ψ, hM_ψ⟩ := (isCompact_Icc.image_of_continuousOn hψ_cont.abs).bddAbove
        let M' := max M_ψ 0
        rw [Metric.continuousOn_iff]
        intro s hs ε hε
        refine ⟨ε / (M' + 1), div_pos hε (by linarith [le_max_right M_ψ 0]), fun w hw hws => ?_⟩
        have h_int_sw : IntervalIntegrable ψ volume s w :=
          (hψ_cont.mono (uIcc_subset_Icc hs hw)).intervalIntegrable
        have h_sub_eq : I_ψ w - I_ψ s = ∫ u in s..w, ψ u := by
          have h1 : IntervalIntegrable ψ volume (-K.h) s :=
            (hψ_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
          linarith [intervalIntegral.integral_add_adjacent_intervals h1 h_int_sw]
        rw [Real.dist_eq, h_sub_eq]
        have h_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := w)
          (C := M') fun u hu => by
          have hu' : u ∈ Icc (-K.h) t₂ := uIcc_subset_Icc hs hw (uIoc_subset_uIcc hu)
          rw [Real.norm_eq_abs]
          exact (hM_ψ ⟨u, hu', rfl⟩).trans (le_max_left _ _)
        rw [Real.norm_eq_abs, ← Real.dist_eq] at h_le
        calc |∫ u in s..w, ψ u| ≤ M' * dist w s := h_le
          _ ≤ M' * (ε / (M' + 1)) := mul_le_mul_of_nonneg_left hws.le (le_max_right _ _)
          _ < ε := by
              have hM'_nn : 0 ≤ M' := le_max_right _ _
              rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
              nlinarith
      have h_eq_I : ∀ τ ∈ Icc (0 : ℝ) K.h, (∫ u in (t - τ)..t, ψ u) = I_ψ t - I_ψ (t - τ) := by
        intro τ hτ
        have h1 : IntervalIntegrable ψ volume (-K.h) (t - τ) :=
          (hψ_cont.mono (Icc_subset_Icc_right (by linarith [ht.2, hτ.1]))).intervalIntegrable_of_Icc
            (by linarith [ht₁, ht.1, hτ.2])
        have h2 : IntervalIntegrable ψ volume (t - τ) t :=
          (hψ_cont.mono (Icc_subset_Icc (by linarith [ht₁, ht.1, hτ.2])
            ht.2)).intervalIntegrable_of_Icc (by linarith [hτ.1])
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have h_sub : ContinuousOn (fun τ => t - τ) (Icc 0 K.h) :=
        continuousOn_const.sub continuousOn_id
      have hg_cont : ContinuousOn (fun τ => I_ψ t - I_ψ (t - τ)) (Icc 0 K.h) :=
        continuousOn_const.sub (hI_cont.comp h_sub fun τ hτ =>
          ⟨by linarith [ht₁, ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩)
      refine ContinuousOn.congr hg_cont ?_
      intro τ hτ; exact h_eq_I τ hτ
    rw [← intervalIntegral.integral_sub (h_int_t t₂ ⟨ht₁₂, le_rfl⟩) (h_int_t t₁ ⟨le_rfl, ht₁₂⟩),
      ← h_swap]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    have hτ' : τ ∈ Icc 0 K.h := uIcc_of_le K.horizon_pos.le ▸ hτ
    rw [← mul_sub, h_d_pt τ hτ']
  -- Combine all four terms
  have h_all_eq : lyapEndemic p K f e x t₂ - lyapEndemic p K f e x t₁ =
      (gS (x t₂).1 - gS (x t₁).1) +
        (e.2.1 * Φ ((x t₂).2.1 / e.2.1) - e.2.1 * Φ ((x t₁).2.1 / e.2.1)) +
        ((p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x t₂).2.2 / e.2.2) -
          (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x t₁).2.2 / e.2.2)) +
        p.β * f (e.1, e.2.1) * ((∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t₂ - τ)..t₂, ψ u) -
          (∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (t₁ - τ)..t₁, ψ u)) := by
    dsimp [lyapEndemic, gS, ψ]; ring
  rw [h_all_eq, h_vs_diff, h_vi_diff, h_vr_diff, h_d_diff,
    ← intervalIntegral.integral_const_mul (μ := volume)]
  have h_int1 : IntervalIntegrable (fun u => (1 - f (e.1, e.2.1) / f ((x u).1, e.2.1)) *
      (field p (x u) (flow p K f x u)).1) volume t₁ t₂ :=
    (h_fse_cont.mul h_fld1_cont).intervalIntegrable_of_Icc ht₁₂
  have h_int2 : IntervalIntegrable (fun u => (1 - e.2.1 / (x u).2.1) *
      (field p (x u) (flow p K f x u)).2.1) volume t₁ t₂ :=
    (h_vi_ic.mul h_fld2_cont).intervalIntegrable_of_Icc ht₁₂
  have h_int3 : IntervalIntegrable (fun u => (p.δ / (p.μ + p.δ)) * (1 - e.2.2 / (x u).2.2) *
      (field p (x u) (flow p K f x u)).2.2) volume t₁ t₂ :=
    (h_vr_ic.mul h_fld3_cont).intervalIntegrable_of_Icc ht₁₂
  have h_int4 : IntervalIntegrable (fun u => p.β * f (e.1, e.2.1) *
      (ψ u - ∫ τ in (0 : ℝ)..K.h, K.density τ * ψ (u - τ))) volume t₁ t₂ := by
    refine (continuousOn_const.mul ((hψ_cont.mono h_sub_icc).sub ?_)).intervalIntegrable_of_Icc ht₁₂
    let H₂ : ℝ × ℝ → ℝ := fun q => K.density q.2 * ψ (q.1 - q.2)
    have hH₂_cont : ContinuousOn H₂ (Icc t₁ t₂ ×ˢ Icc 0 K.h) :=
      (K.continuousOn.comp continuous_snd.continuousOn
        (fun q (hq : q ∈ Icc t₁ t₂ ×ˢ Icc 0 K.h) => hq.2)).mul
        (hψ_cont.comp (continuous_fst.sub continuous_snd).continuousOn fun q hq =>
          ⟨by linarith [ht₁, hq.1.1, hq.2.2], by linarith [hq.1.2, hq.2.1]⟩)
    have hH₂_uc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH₂_cont
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    rw [Metric.uniformContinuousOn_iff] at hH₂_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hH₂_uc (ε / (2 * K.h)) (div_pos hε (mul_pos two_pos K.horizon_pos))
    refine ⟨δ, hδ_pos, fun v hv hvu => ?_⟩
    have h_int_w : ∀ w ∈ Icc t₁ t₂, IntervalIntegrable (fun τ => H₂ (w, τ)) volume 0 K.h :=
      fun w hw => (hH₂_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ => ⟨hw, hτ⟩).intervalIntegrable_of_Icc K.horizon_pos.le
    rw [Real.dist_eq, show (∫ τ in (0 : ℝ)..K.h, K.density τ * ψ (v - τ)) -
        (∫ τ in (0 : ℝ)..K.h, K.density τ * ψ (u - τ)) =
        ∫ τ in (0 : ℝ)..K.h, H₂ (v, τ) - H₂ (u, τ) from
      (intervalIntegral.integral_sub (h_int_w v hv) (h_int_w u hu)).symm]
    have h_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun τ => H₂ (v, τ) - H₂ (u, τ)) (a := (0 : ℝ)) (b := K.h) (C := ε / (2 * K.h))
      fun τ hτ => by
        rw [uIoc_of_le K.horizon_pos.le] at hτ
        have hτ' : τ ∈ Icc 0 K.h := ⟨hτ.1.le, hτ.2⟩
        have hd_prod : dist (v, τ) (u, τ) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨hvu, by simpa using hδ_pos⟩
        simpa [Real.dist_eq] using (hδ (v, τ) ⟨hv, hτ'⟩ (u, τ) ⟨hu, hτ'⟩ hd_prod).le
    rw [Real.norm_eq_abs] at h_le
    calc |∫ τ in (0 : ℝ)..K.h, H₂ (v, τ) - H₂ (u, τ)|
        ≤ ε / (2 * K.h) * |K.h - 0| := h_le
      _ = ε / 2 := by rw [sub_zero, abs_of_pos K.horizon_pos]; field_simp [K.horizon_pos.ne']
      _ < ε := half_lt_self hε
  rw [← intervalIntegral.integral_add h_int1 h_int2,
    ← intervalIntegral.integral_add (h_int1.add h_int2) h_int3,
    ← intervalIntegral.integral_add ((h_int1.add h_int2).add h_int3) h_int4]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le ht₁₂] at hu
  have hu_icc : u ∈ Icc t₁ t₂ := hu
  have hu_pos := hpos u (h_sub_icc hu_icc)
  have h_eq_e : field p e (p.β * f (e.1, e.2.1)) = 0 := he.1
  have h_e1 : p.Λ = p.μ * e.1 + p.β * f (e.1, e.2.1) := by
    have := congrArg Prod.fst h_eq_e; dsimp [field] at this; linarith
  have h_e2 : p.β * f (e.1, e.2.1) = (p.μ + p.c + p.γ) * e.2.1 - p.δ * e.2.2 := by
    have := congrArg (fun z : State => z.2.1) h_eq_e; dsimp [field] at this; linarith
  have h_e3 : p.γ * e.2.1 = (p.μ + p.δ) * e.2.2 := by
    have := congrArg (fun z : State => z.2.2) h_eq_e; dsimp [field] at this; linarith
  -- Bring `flow` and `ψ` integrals together under `∫ τ in 0..K.h`
  have hf_su : 0 < f ((x u).1, e.2.1) := f_pos_of_pos hf hu_pos.1 hi_e
  have h_ic_flow : IntervalIntegrable (fun τ => K.density τ * f ((x u).1, (x (u - τ)).2.1))
      volume 0 K.h :=
    (flow_integrand_continuousOn p K f hf x hcont
      (fun w hw => ⟨(hpos w hw).1.le, (hpos w hw).2.1.le⟩) u ⟨ht₁.trans hu_icc.1,
        hu_icc.2⟩).intervalIntegrable_of_Icc
      K.horizon_pos.le
  have hψ_del_cont : ContinuousOn (fun τ => ψ (u - τ)) (Icc 0 K.h) :=
    hψ_cont.comp (continuousOn_const.sub continuousOn_id)
      fun τ hτ => ⟨by linarith [ht₁, hu_icc.1, hτ.2], by linarith [hu_icc.2, hτ.1]⟩
  have h_ic_ψ : IntervalIntegrable (fun τ => K.density τ * ψ (u - τ)) volume 0 K.h :=
    (K.continuousOn.mul hψ_del_cont).intervalIntegrable_of_Icc K.horizon_pos.le
  have h_ic_rhs : IntervalIntegrable (fun τ => K.density τ *
      (-Φ (f (e.1, e.2.1) / f ((x u).1, e.2.1)) -
        Φ ((e.2.1 / (x u).2.1) * (f ((x u).1, (x (u - τ)).2.1) / f (e.1, e.2.1))) +
        (f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1) - (x (u - τ)).2.1 / e.2.1 +
          Real.log (((x (u - τ)).2.1 / e.2.1) /
            (f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1)))))) volume 0 K.h := by
    have hi_del_cont : ContinuousOn (fun τ => (x (u - τ)).2.1) (Icc 0 K.h) :=
      h_cont_i.comp (continuousOn_const.sub continuousOn_id)
        fun τ hτ => ⟨by linarith [ht₁, hu_icc.1, hτ.2], by linarith [hu_icc.2, hτ.1]⟩
    have hf_c : ContinuousOn (fun τ => f ((x u).1, (x (u - τ)).2.1)) (Icc 0 K.h) :=
      hf.continuousOn.comp (continuousOn_const.prodMk hi_del_cont)
        fun τ hτ => ⟨hu_pos.1.le, (hpos (u - τ) ⟨by linarith [ht₁, hu_icc.1, hτ.2],
          by linarith [hu_icc.2, hτ.1]⟩).2.1.le⟩
    have hΦ2 : ContinuousOn (fun τ => Φ ((e.2.1 / (x u).2.1) *
        (f ((x u).1, (x (u - τ)).2.1) / f (e.1, e.2.1)))) (Icc 0 K.h) :=
      Φ_continuousOn.comp (continuousOn_const.mul (hf_c.div_const _))
        fun τ hτ => mul_pos (div_pos hi_e hu_pos.2.1) (div_pos (f_pos_of_pos hf hu_pos.1
          (hpos (u - τ) ⟨by linarith [ht₁, hu_icc.1, hτ.2],
            by linarith [hu_icc.2, hτ.1]⟩).2.1) hf_e)
    have h3 : ContinuousOn (fun τ => f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1) -
        (x (u - τ)).2.1 / e.2.1 + Real.log (((x (u - τ)).2.1 / e.2.1) /
          (f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1)))) (Icc 0 K.h) := by
      refine (((hf_c.div_const _).sub (hi_del_cont.div_const _)).add ?_)
      refine (Real.continuousOn_log.comp ((hi_del_cont.div_const _).div (hf_c.div_const _)
        fun τ hτ => (div_pos (f_pos_of_pos hf hu_pos.1 (hpos (u - τ)
          ⟨by linarith [ht₁, hu_icc.1, hτ.2], by linarith [hu_icc.2, hτ.1]⟩).2.1) hf_su).ne')
        fun τ hτ => (div_pos (div_pos (hpos (u - τ) ⟨by linarith [ht₁, hu_icc.1, hτ.2],
          by linarith [hu_icc.2, hτ.1]⟩).2.1 hi_e) (div_pos (f_pos_of_pos hf hu_pos.1
          (hpos (u - τ) ⟨by linarith [ht₁, hu_icc.1, hτ.2],
            by linarith [hu_icc.2, hτ.1]⟩).2.1) hf_su)).ne')
    exact (K.continuousOn.mul ((continuousOn_const.sub hΦ2).add h3)).intervalIntegrable_of_Icc
      K.horizon_pos.le
  -- Rewrite the constant terms as `∫ τ in 0..K.h, K.density τ * const`
  have h_norm_c : ∀ c : ℝ, c = ∫ τ in (0 : ℝ)..K.h, K.density τ * c := fun c => by
    rw [intervalIntegral.integral_mul_const, K.normalized, one_mul]
  -- Simplify `(fse) * flow` and `(vi) * flow` into `∫ τ`
  have h_split_lhs :
      (1 - f (e.1, e.2.1) / f ((x u).1, e.2.1)) * (field p (x u) (flow p K f x u)).1 +
        (1 - e.2.1 / (x u).2.1) * (field p (x u) (flow p K f x u)).2.1 +
        (p.δ / (p.μ + p.δ)) * (1 - e.2.2 / (x u).2.2) * (field p (x u) (flow p K f x u)).2.2 +
        p.β * f (e.1, e.2.1) * (ψ u - ∫ τ in (0 : ℝ)..K.h, K.density τ * ψ (u - τ)) =
      p.μ * (e.1 - (x u).1) * (1 - f (e.1, e.2.1) / f ((x u).1, e.2.1)) +
        p.δ * e.2.2 *
          (2 - (e.2.1 * (x u).2.2) / ((x u).2.1 * e.2.2) -
            ((x u).2.1 * e.2.2) / (e.2.1 * (x u).2.2)) +
        p.β * f (e.1, e.2.1) * (1 - f (e.1, e.2.1) / f ((x u).1, e.2.1) -
          Real.log ((x u).2.1 / e.2.1) -
          ∫ τ in (0 : ℝ)..K.h, K.density τ * ((x (u - τ)).2.1 / e.2.1 - 1 -
            Real.log ((x (u - τ)).2.1 / e.2.1))) +
        (f (e.1, e.2.1) / f ((x u).1, e.2.1) - e.2.1 / (x u).2.1) * flow p K f x u := by
    dsimp [field, ψ, Φ]
    have hμδ : p.μ + p.δ ≠ 0 := (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).ne'
    rw [h_e1]
    have h_e2' : (p.μ + p.c + p.γ) * e.2.1 = p.β * f (e.1, e.2.1) + p.δ * e.2.2 := by linarith
    have h_e3' : p.δ * p.γ * e.2.1 = p.δ * (p.μ + p.δ) * e.2.2 := by
      calc p.δ * p.γ * e.2.1 = p.δ * (p.γ * e.2.1) := by ring
        _ = p.δ * ((p.μ + p.δ) * e.2.2) := by rw [h_e3]
        _ = p.δ * (p.μ + p.δ) * e.2.2 := by ring
    have h_s_part : (1 - f (e.1, e.2.1) / f ((x u).1, e.2.1)) *
        (p.μ * e.1 + p.β * f (e.1, e.2.1) - p.μ * (x u).1 - flow p K f x u) =
        p.μ * (e.1 - (x u).1) * (1 - f (e.1, e.2.1) / f ((x u).1, e.2.1)) +
        (1 - f (e.1, e.2.1) / f ((x u).1, e.2.1)) * (p.β * f (e.1, e.2.1) - flow p K f x u) := by
      ring
    have h_ir_part : (1 - e.2.1 / (x u).2.1) *
        (flow p K f x u - (p.μ + p.c + p.γ) * (x u).2.1 + p.δ * (x u).2.2) +
        (p.δ / (p.μ + p.δ)) * (1 - e.2.2 / (x u).2.2) *
          (p.γ * (x u).2.1 - (p.μ + p.δ) * (x u).2.2) =
        p.δ * e.2.2 *
          (2 - (e.2.1 * (x u).2.2) / ((x u).2.1 * e.2.2) -
            ((x u).2.1 * e.2.2) / (e.2.1 * (x u).2.2)) +
        (1 - e.2.1 / (x u).2.1) * flow p K f x u -
        ((x u).2.1 / e.2.1 - 1) * (p.β * f (e.1, e.2.1)) := by
      have h_e2'' : p.μ + p.c + p.γ = (p.β * f (e.1, e.2.1) + p.δ * e.2.2) / e.2.1 := by
        rw [eq_div_iff hi_e.ne']; linarith [h_e2']
      have h_g : p.γ = ((p.μ + p.δ) * e.2.2) / e.2.1 := by
        rw [eq_div_iff hi_e.ne']; linarith [h_e3]
      rw [h_e2'', h_g]
      field_simp [hμδ, hu_pos.2.1.ne', hu_pos.2.2.ne', hi_e.ne', hr_e.ne']
      ring
    rw [add_assoc _ ((1 - e.2.1 / (x u).2.1) * _), h_s_part, h_ir_part]
    ring
  rw [h_split_lhs, add_assoc (p.μ * _ * _ + p.δ * _ * _)]
  congr 1
  have h_flow_eq : (f (e.1, e.2.1) / f ((x u).1, e.2.1) - e.2.1 / (x u).2.1) * flow p K f x u =
      p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
        (f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1) -
          (e.2.1 / (x u).2.1) * (f ((x u).1, (x (u - τ)).2.1) / f (e.1, e.2.1))) := by
    dsimp [flow]
    have hL : (f (e.1, e.2.1) / f ((x u).1, e.2.1) - e.2.1 / (x u).2.1) *
        (p.β * ∫ τ in (0 : ℝ)..K.h, K.density τ * f ((x u).1, (x (u - τ)).2.1)) =
        ∫ τ in (0 : ℝ)..K.h, ((f (e.1, e.2.1) / f ((x u).1, e.2.1) - e.2.1 / (x u).2.1) * p.β) *
          (K.density τ * f ((x u).1, (x (u - τ)).2.1)) := by
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul (μ := volume)]
    have hR : p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
        (f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1) -
          (e.2.1 / (x u).2.1) * (f ((x u).1, (x (u - τ)).2.1) / f (e.1, e.2.1))) =
        ∫ τ in (0 : ℝ)..K.h, (p.β * f (e.1, e.2.1)) * (K.density τ *
          (f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1) -
            (e.2.1 / (x u).2.1) * (f ((x u).1, (x (u - τ)).2.1) / f (e.1, e.2.1)))) :=
      (intervalIntegral.integral_const_mul (μ := volume) _ _).symm
    rw [hL, hR]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    field_simp [hf_e.ne', hf_su.ne']
  rw [h_flow_eq]
  have h_c1 := h_norm_c (1 - f (e.1, e.2.1) / f ((x u).1, e.2.1) -
    Real.log ((x u).2.1 / e.2.1))
  rw [← mul_add, h_c1]
  have h_int_const_ic : IntervalIntegrable (fun τ => K.density τ *
      (1 - f (e.1, e.2.1) / f ((x u).1, e.2.1) - Real.log ((x u).2.1 / e.2.1)))
      volume 0 K.h :=
    (K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc K.horizon_pos.le
  have h_int_fl_ic : IntervalIntegrable (fun τ => K.density τ *
      (f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1) -
        (e.2.1 / (x u).2.1) * (f ((x u).1, (x (u - τ)).2.1) / f (e.1, e.2.1)))) volume 0 K.h := by
    have := h_ic_flow.const_mul (1 / f ((x u).1, e.2.1) -
      (e.2.1 / (x u).2.1) / f (e.1, e.2.1))
    exact ⟨this.1.congr_fun (fun τ _ => by ring) measurableSet_Ioc,
      this.2.congr_fun (fun τ _ => by ring) measurableSet_Ioc⟩
  dsimp [ψ, Φ] at h_ic_ψ
  rw [← intervalIntegral.integral_sub h_int_const_ic h_ic_ψ,
    ← intervalIntegral.integral_add (h_int_const_ic.sub h_ic_ψ) h_int_fl_ic]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le K.horizon_pos.le] at hτ
  have hi_τ : 0 < (x (u - τ)).2.1 :=
    (hpos (u - τ) ⟨by linarith [ht₁, hu_icc.1, hτ.2], by linarith [hu_icc.2, hτ.1]⟩).2.1
  have hf_sτ : 0 < f ((x u).1, (x (u - τ)).2.1) := f_pos_of_pos hf hu_pos.1 hi_τ
  dsimp [Φ]
  have h_log_id :
      -Real.log ((x u).2.1 / e.2.1) + Real.log ((x (u - τ)).2.1 / e.2.1) =
        Real.log (f (e.1, e.2.1) / f ((x u).1, e.2.1)) +
          Real.log ((e.2.1 / (x u).2.1) * (f ((x u).1, (x (u - τ)).2.1) / f (e.1, e.2.1))) +
          Real.log (((x (u - τ)).2.1 / e.2.1) /
            (f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1))) := by
    rw [neg_add_eq_sub,
      ← Real.log_mul (div_pos hf_e hf_su).ne'
        (mul_pos (div_pos hi_e hu_pos.2.1) (div_pos hf_sτ hf_e)).ne',
      ← Real.log_mul (mul_pos (div_pos hf_e hf_su)
        (mul_pos (div_pos hi_e hu_pos.2.1) (div_pos hf_sτ hf_e))).ne'
        (div_pos (div_pos hi_τ hi_e) (div_pos hf_sτ hf_su)).ne',
      ← Real.log_div (div_pos hi_τ hi_e).ne' (div_pos hu_pos.2.1 hi_e).ne']
    congr 1
    field_simp [hf_e.ne', hf_su.ne', hf_sτ.ne', hi_e.ne', hu_pos.2.1.ne', hi_τ.ne']
  rw [← mul_sub, ← mul_add]
  congr 1
  calc 1 - f (e.1, e.2.1) / f ((x u).1, e.2.1) - Real.log ((x u).2.1 / e.2.1) -
        ((x (u - τ)).2.1 / e.2.1 - 1 - Real.log ((x (u - τ)).2.1 / e.2.1)) +
        (f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1) -
          (e.2.1 / (x u).2.1) * (f ((x u).1, (x (u - τ)).2.1) / f (e.1, e.2.1)))
      = 2 - f (e.1, e.2.1) / f ((x u).1, e.2.1) - (x (u - τ)).2.1 / e.2.1 +
          f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1) -
          (e.2.1 / (x u).2.1) * (f ((x u).1, (x (u - τ)).2.1) / f (e.1, e.2.1)) +
          (-Real.log ((x u).2.1 / e.2.1) + Real.log ((x (u - τ)).2.1 / e.2.1)) := by ring
    _ = -(f (e.1, e.2.1) / f ((x u).1, e.2.1) - 1 - Real.log (f (e.1, e.2.1) / f ((x u).1, e.2.1)))
      -
          ((e.2.1 / (x u).2.1) * (f ((x u).1, (x (u - τ)).2.1) / f (e.1, e.2.1)) - 1 -
            Real.log ((e.2.1 / (x u).2.1) * (f ((x u).1, (x (u - τ)).2.1) / f (e.1, e.2.1)))) +
          (f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1) - (x (u - τ)).2.1 / e.2.1 +
            Real.log (((x (u - τ)).2.1 / e.2.1) /
              (f ((x u).1, (x (u - τ)).2.1) / f ((x u).1, e.2.1)))) := by
        rw [h_log_id]; ring

private lemma gS_nonneg (f : ℝ × ℝ → ℝ) (hf : IsIncidence f) (e : State)
    (he_s : 0 < e.1) (hi_e : 0 < e.2.1) {s : ℝ} (hs : 0 < s) :
    0 ≤ ∫ z in e.1..s, (1 - f (e.1, e.2.1) / f (z, e.2.1)) := by
  have hf_e : 0 < f (e.1, e.2.1) := f_pos_of_pos hf he_s hi_e
  rcases le_total e.1 s with hes | hse
  · refine intervalIntegral.integral_nonneg hes fun z hz => ?_
    have hz_pos : 0 < z := he_s.trans_le hz.1
    have hf_z : 0 < f (z, e.2.1) := f_pos_of_pos hf hz_pos hi_e
    have h_le : f (e.1, e.2.1) ≤ f (z, e.2.1) :=
      (hf.susceptible e.2.1 hi_e).monotoneOn he_s.le hz_pos.le hz.1
    rw [sub_nonneg, div_le_one hf_z]
    exact h_le
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hse fun z hz => ?_
    have hz_pos : 0 < z := hs.trans_le hz.1
    have hf_z : 0 < f (z, e.2.1) := f_pos_of_pos hf hz_pos hi_e
    have h_le : f (z, e.2.1) ≤ f (e.1, e.2.1) :=
      (hf.susceptible e.2.1 hi_e).monotoneOn hz_pos.le he_s.le hz.2
    rw [neg_sub, sub_nonneg, one_le_div hf_z]
    exact h_le

private lemma gS_coercive (f : ℝ × ℝ → ℝ) (hf : IsIncidence f) (e : State)
    (he_s : 0 < e.1) (hi_e : 0 < e.2.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s > 0,
      (∫ z in e.1..s, (1 - f (e.1, e.2.1) / f (z, e.2.1))) < δ → |s - e.1| < ε := by
  have hf_e : 0 < f (e.1, e.2.1) := f_pos_of_pos hf he_s hi_e
  let ε' : ℝ := min (ε / 2) (e.1 / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos he_s)
  have h_s1 : 0 < e.1 - ε' := by dsimp [ε']; linarith [min_le_right (ε / 2) (e.1 / 2)]
  have h_s2 : 0 < e.1 + ε' := by linarith
  have h_g_cont : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ContinuousOn (fun z => 1 - f (e.1, e.2.1) / f (z, e.2.1)) (Icc a b) := by
    intro a b ha _
    refine continuousOn_const.sub (continuousOn_const.div ?_ fun z hz =>
      (f_pos_of_pos hf (ha.trans_le hz.1) hi_e).ne')
    exact hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun z hz => ⟨(ha.trans_le hz.1).le, hi_e.le⟩
  have h_pos_left : 0 < ∫ z in e.1..(e.1 - ε'), (1 - f (e.1, e.2.1) / f (z, e.2.1)) := by
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    have h_mid : e.1 - ε' < e.1 - ε' / 2 := by linarith
    have h_ic : ContinuousOn (fun z => -(1 - f (e.1, e.2.1) / f (z, e.2.1)))
        (Icc (e.1 - ε') e.1) := (h_g_cont h_s1 (by linarith)).neg
    have h_split := intervalIntegral.integral_add_adjacent_intervals
      (a := e.1 - ε') (b := e.1 - ε' / 2) (c := e.1)
      ((h_ic.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
        (μ := volume) h_mid.le)
      ((h_ic.mono (Icc_subset_Icc_left h_mid.le)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith))
    have h_p1 : 0 ≤ ∫ z in (e.1 - ε')..(e.1 - ε' / 2), -(1 - f (e.1, e.2.1) / f (z, e.2.1)) := by
      refine intervalIntegral.integral_nonneg h_mid.le fun z hz => ?_
      have hz_pos : 0 < z := h_s1.trans_le hz.1
      have hf_z : 0 < f (z, e.2.1) := f_pos_of_pos hf hz_pos hi_e
      have h_le : f (z, e.2.1) ≤ f (e.1, e.2.1) :=
        (hf.susceptible e.2.1 hi_e).monotoneOn hz_pos.le he_s.le (by linarith [hz.2])
      rw [neg_sub, sub_nonneg, one_le_div hf_z]; exact h_le
    have h_p2 : 0 < ∫ z in (e.1 - ε' / 2)..e.1, -(1 - f (e.1, e.2.1) / f (z, e.2.1)) := by
      have h_c_pos : 0 < f (e.1, e.2.1) / f (e.1 - ε' / 4, e.2.1) - 1 := by
        have h_lt := hf.susceptible e.2.1 hi_e (by linarith : (0 : ℝ) ≤ e.1 - ε' / 4)
          he_s.le (by linarith)
        have hfz := f_pos_of_pos hf (by linarith : 0 < e.1 - ε' / 4) hi_e
        rw [sub_pos, one_lt_div hfz]; exact h_lt
      have h_sub_ge : ∫ z in (e.1 - ε' / 2)..(e.1 - ε' / 4),
          -(1 - f (e.1, e.2.1) / f (z, e.2.1)) ≥
          (f (e.1, e.2.1) / f (e.1 - ε' / 4, e.2.1) - 1) * (ε' / 4) := by
        have h_ge := intervalIntegral.integral_mono_on (by linarith : e.1 - ε' / 2 ≤ e.1 - ε' / 4)
          (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) (by linarith))
          ((h_ic.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc
            (μ := volume) (by linarith))
          fun z hz => by
            have hz_pos : 0 < z := by linarith [h_s1, hz.1]
            have hfz := f_pos_of_pos hf hz_pos hi_e
            have h_le : f (z, e.2.1) ≤ f (e.1 - ε' / 4, e.2.1) :=
              (hf.susceptible e.2.1 hi_e).monotoneOn (Set.mem_Ici.mpr hz_pos.le)
                (Set.mem_Ici.mpr (by linarith [h_s1, hε'])) hz.2
            rw [neg_sub, sub_le_sub_iff_right]
            exact div_le_div_of_nonneg_left hf_e.le hfz h_le
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show e.1 - ε' / 4 - (e.1 - ε' / 2) = ε' / 4 by ring, mul_comm] at h_ge
        exact h_ge
      have h_tail : 0 ≤ ∫ z in (e.1 - ε' / 4)..e.1, -(1 - f (e.1, e.2.1) / f (z, e.2.1)) := by
        refine intervalIntegral.integral_nonneg (by linarith) fun z hz => ?_
        have hz_pos : 0 < z := by linarith [h_s1, hz.1]
        have hfz := f_pos_of_pos hf hz_pos hi_e
        have h_le : f (z, e.2.1) ≤ f (e.1, e.2.1) :=
          (hf.susceptible e.2.1 hi_e).monotoneOn hz_pos.le he_s.le hz.2
        rw [neg_sub, sub_nonneg, one_le_div hfz]; exact h_le
      have h_sp2 := intervalIntegral.integral_add_adjacent_intervals
        (a := e.1 - ε' / 2) (b := e.1 - ε' / 4) (c := e.1)
        ((h_ic.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc
          (μ := volume) (by linarith))
        ((h_ic.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
          (μ := volume) (by linarith))
      nlinarith
    linarith
  have h_pos_right : 0 < ∫ z in e.1..(e.1 + ε'), (1 - f (e.1, e.2.1) / f (z, e.2.1)) := by
    have h_ic : ContinuousOn (fun z => 1 - f (e.1, e.2.1) / f (z, e.2.1)) (Icc e.1 (e.1 + ε')) :=
      h_g_cont he_s (by linarith)
    have h_c_pos : 0 < 1 - f (e.1, e.2.1) / f (e.1 + ε' / 2, e.2.1) := by
      have h_lt := hf.susceptible e.2.1 hi_e (Set.mem_Ici.mpr he_s.le)
        (Set.mem_Ici.mpr (by linarith [hε'] : (0 : ℝ) ≤ e.1 + ε' / 2)) (by linarith)
      have hfz := f_pos_of_pos hf (by linarith : 0 < e.1 + ε' / 2) hi_e
      rw [sub_pos, div_lt_one hfz]; exact h_lt
    have h_head : 0 ≤ ∫ z in e.1..(e.1 + ε' / 2), (1 - f (e.1, e.2.1) / f (z, e.2.1)) := by
      refine intervalIntegral.integral_nonneg (by linarith) fun z hz => ?_
      have hz_pos : 0 < z := he_s.trans_le hz.1
      have hfz := f_pos_of_pos hf hz_pos hi_e
      have h_le : f (e.1, e.2.1) ≤ f (z, e.2.1) :=
        (hf.susceptible e.2.1 hi_e).monotoneOn he_s.le hz_pos.le hz.1
      rw [sub_nonneg, div_le_one hfz]; exact h_le
    have h_tail : ∫ z in (e.1 + ε' / 2)..(e.1 + ε'), (1 - f (e.1, e.2.1) / f (z, e.2.1)) ≥
        (1 - f (e.1, e.2.1) / f (e.1 + ε' / 2, e.2.1)) * (ε' / 2) := by
      have h_ge := intervalIntegral.integral_mono_on (by linarith : e.1 + ε' / 2 ≤ e.1 + ε')
        (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) (by linarith))
        ((h_ic.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
          (μ := volume) (by linarith))
        fun z hz => by
          have hfz1 := f_pos_of_pos hf (by linarith : 0 < e.1 + ε' / 2) hi_e
          have hfz2 := f_pos_of_pos hf (by linarith [hz.1] : 0 < z) hi_e
          have h_le : f (e.1 + ε' / 2, e.2.1) ≤ f (z, e.2.1) :=
            (hf.susceptible e.2.1 hi_e).monotoneOn (Set.mem_Ici.mpr (by linarith [he_s, hε']))
              (Set.mem_Ici.mpr (by linarith [hz.1, he_s, hε'])) hz.1
          rw [sub_le_sub_iff_left]
          exact div_le_div_of_nonneg_left hf_e.le hfz1 h_le
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show e.1 + ε' - (e.1 + ε' / 2) = ε' / 2 by ring, mul_comm] at h_ge
      exact h_ge
    have h_sp := intervalIntegral.integral_add_adjacent_intervals
      (a := e.1) (b := e.1 + ε' / 2) (c := e.1 + ε')
      ((h_ic.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith))
      ((h_ic.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith))
    nlinarith
  refine ⟨min (∫ z in e.1..(e.1 - ε'), (1 - f (e.1, e.2.1) / f (z, e.2.1)))
    (∫ z in e.1..(e.1 + ε'), (1 - f (e.1, e.2.1) / f (z, e.2.1))),
    lt_min h_pos_left h_pos_right, fun s hs h_lt => ?_⟩
  have h_not_le : ¬ s ≤ e.1 - ε' := by
    intro hle
    have h_ic : ContinuousOn (fun z => -(1 - f (e.1, e.2.1) / f (z, e.2.1))) (Icc s e.1) :=
      (h_g_cont hs (by linarith)).neg
    have h_sp := intervalIntegral.integral_add_adjacent_intervals
      (a := s) (b := e.1 - ε') (c := e.1)
      ((h_ic.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
        (μ := volume) hle)
      ((h_ic.mono (Icc_subset_Icc_left hle)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith))
    have h_nn : 0 ≤ ∫ z in s..(e.1 - ε'), -(1 - f (e.1, e.2.1) / f (z, e.2.1)) := by
      refine intervalIntegral.integral_nonneg hle fun z hz => ?_
      have hz_pos : 0 < z := hs.trans_le hz.1
      have hfz := f_pos_of_pos hf hz_pos hi_e
      have h_le : f (z, e.2.1) ≤ f (e.1, e.2.1) :=
        (hf.susceptible e.2.1 hi_e).monotoneOn hz_pos.le he_s.le (by linarith [hz.2])
      rw [neg_sub, sub_nonneg, one_le_div hfz]; exact h_le
    have h_eq1 : ∫ z in s..e.1, -(1 - f (e.1, e.2.1) / f (z, e.2.1)) =
        ∫ z in e.1..s, (1 - f (e.1, e.2.1) / f (z, e.2.1)) := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_neg, neg_neg]
    have h_eq2 : ∫ z in (e.1 - ε')..e.1, -(1 - f (e.1, e.2.1) / f (z, e.2.1)) =
        ∫ z in e.1..(e.1 - ε'), (1 - f (e.1, e.2.1) / f (z, e.2.1)) := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_neg, neg_neg]
    have h_min := min_le_left (∫ z in e.1..(e.1 - ε'), (1 - f (e.1, e.2.1) / f (z, e.2.1)))
      (∫ z in e.1..(e.1 + ε'), (1 - f (e.1, e.2.1) / f (z, e.2.1)))
    linarith
  have h_not_ge : ¬ e.1 + ε' ≤ s := by
    intro hge
    have h_ic : ContinuousOn (fun z => 1 - f (e.1, e.2.1) / f (z, e.2.1)) (Icc e.1 s) :=
      h_g_cont he_s (by linarith)
    have h_sp := intervalIntegral.integral_add_adjacent_intervals
      (a := e.1) (b := e.1 + ε') (c := s)
      ((h_ic.mono (Icc_subset_Icc_right hge)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith))
      ((h_ic.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
        (μ := volume) hge)
    have h_nn : 0 ≤ ∫ z in (e.1 + ε')..s, (1 - f (e.1, e.2.1) / f (z, e.2.1)) := by
      refine intervalIntegral.integral_nonneg hge fun z hz => ?_
      have hz_pos : 0 < z := by linarith [he_s, hz.1]
      have hfz := f_pos_of_pos hf hz_pos hi_e
      have h_le : f (e.1, e.2.1) ≤ f (z, e.2.1) :=
        (hf.susceptible e.2.1 hi_e).monotoneOn he_s.le hz_pos.le (by linarith [hz.1])
      rw [sub_nonneg, div_le_one hfz]; exact h_le
    have h_min := min_le_right (∫ z in e.1..(e.1 - ε'), (1 - f (e.1, e.2.1) / f (z, e.2.1)))
      (∫ z in e.1..(e.1 + ε'), (1 - f (e.1, e.2.1) / f (z, e.2.1)))
    linarith
  rw [abs_lt]
  have hε'_ε : ε' ≤ ε / 2 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

private lemma Phi_coercive {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z > 0, Φ z < δ → |z - 1| < ε := by
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have h1 : 0 < 1 - ε' := by dsimp [ε']; linarith [min_le_right (ε / 2) (1 / 2)]
  have h2 : 0 < 1 + ε' := by linarith
  have hΦ1 : 0 < Φ (1 - ε') :=
    lt_of_le_of_ne (Φ_nonneg h1) (Ne.symm (fun h => by linarith [(Φ_eq_zero_iff h1).mp h]))
  have hΦ2 : 0 < Φ (1 + ε') :=
    lt_of_le_of_ne (Φ_nonneg h2) (Ne.symm (fun h => by linarith [(Φ_eq_zero_iff h2).mp h]))
  refine ⟨min (Φ (1 - ε')) (Φ (1 + ε')), lt_min hΦ1 hΦ2, fun z hz h_lt => ?_⟩
  have h_not_le : ¬ z ≤ 1 - ε' := by
    intro hle
    have h_anti : AntitoneOn Φ (Icc z (1 - ε')) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (Φ_continuousOn.mono fun w hw => Set.mem_Ioi.mpr (hz.trans_le hw.1))
        (fun w hw => by
          rw [interior_Icc] at hw
          exact (Φ_hasDerivAt (hz.trans hw.1)).differentiableAt.differentiableWithinAt)
        fun w hw => by
          rw [interior_Icc] at hw
          rw [(Φ_hasDerivAt (hz.trans hw.1)).deriv, sub_nonpos, one_le_inv₀ (hz.trans hw.1)]
          linarith [hw.2]
    have := h_anti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    linarith [min_le_left (Φ (1 - ε')) (Φ (1 + ε'))]
  have h_not_ge : ¬ 1 + ε' ≤ z := by
    intro hge
    have h_mono : MonotoneOn Φ (Icc (1 + ε') z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (Φ_continuousOn.mono fun w hw => Set.mem_Ioi.mpr (by linarith [hw.1]))
        (fun w hw => by
          rw [interior_Icc] at hw
          exact (Φ_hasDerivAt (by linarith [hw.1])).differentiableAt.differentiableWithinAt)
        fun w hw => by
          rw [interior_Icc] at hw
          rw [(Φ_hasDerivAt (by linarith [hw.1])).deriv, sub_nonneg, inv_le_one_iff₀]
          right
          linarith [hw.1]
    have := h_mono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
    linarith [min_le_right (Φ (1 - ε')) (Φ (1 + ε'))]
  rw [abs_lt]
  have hε'_ε : ε' ≤ ε / 2 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

private lemma continuousOn_delay_integral (g : ℝ → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (hg : ContinuousOn g (Icc 0 h)) :
    ContinuousOn (fun τ => ∫ u in (h - τ)..h, g u) (Icc 0 h) := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun τ hτ => by
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      simp [hτ0]
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hg.norm
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.continuousOn_iff]
  intro τ hτ ε hε
  refine ⟨ε / M', div_pos hε hM', fun τ' hτ' hdist => ?_⟩
  have h_sub_eq : (∫ u in (h - τ')..h, g u) - (∫ u in (h - τ)..h, g u) =
      ∫ u in (h - τ')..(h - τ), g u := by
    have h_ic : ∀ u v : ℝ, u ∈ Icc 0 h → v ∈ Icc 0 h →
        IntervalIntegrable g volume u v := fun u v hu hv =>
      (hg.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
    have h_sp := intervalIntegral.integral_add_adjacent_intervals
      (h_ic (h - τ') (h - τ) ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩
        ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      (h_ic (h - τ) h ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ ⟨hh, le_rfl⟩)
    linarith
  rw [Real.dist_eq, h_sub_eq]
  have h_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := h - τ') (b := h - τ)
    (C := M') fun u hu => by
      have hu_icc : u ∈ Icc 0 h := uIcc_subset_Icc ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩
        ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ (uIoc_subset_uIcc hu)
      exact (hM ⟨u, hu_icc, rfl⟩).trans (le_max_left _ _)
  rw [Real.norm_eq_abs] at h_le
  rw [Real.dist_eq] at hdist
  have h_abs_eq : |(h - τ) - (h - τ')| = |τ' - τ| := by
    rw [show (h - τ) - (h - τ') = τ' - τ by ring]
  calc |∫ u in (h - τ')..(h - τ), g u| ≤ M' * |(h - τ) - (h - τ')| := h_le
    _ = M' * |τ' - τ| := by rw [h_abs_eq]
    _ < M' * (ε / M') := mul_lt_mul_of_pos_left hdist hM'
    _ = ε := mul_div_cancel₀ _ hM'.ne'

private lemma continuousOn_delay_integral_at (g : ℝ → ℝ) (a b t h : ℝ)
    (hat : a ≤ t - h) (htb : t ≤ b) (hh : 0 ≤ h) (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun τ => ∫ u in (t - τ)..t, g u) (Icc 0 h) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hg.norm
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.continuousOn_iff]
  intro τ hτ ε hε
  refine ⟨ε / M', div_pos hε hM', fun τ' hτ' hdist => ?_⟩
  have h_ic : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b →
      IntervalIntegrable g volume u v := fun u v hu hv =>
    (hg.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have h_sub_eq : (∫ u in (t - τ')..t, g u) - (∫ u in (t - τ)..t, g u) =
      ∫ u in (t - τ')..(t - τ), g u := by
    have h_sp := intervalIntegral.integral_add_adjacent_intervals
      (h_ic (t - τ') (t - τ) ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩
        ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      (h_ic (t - τ) t ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ ⟨by linarith [hh], htb⟩)
    linarith
  rw [Real.dist_eq, h_sub_eq]
  have h_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - τ') (b := t - τ)
    (C := M') fun u hu => by
      have hu_icc : u ∈ Icc a b := uIcc_subset_Icc ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩
        ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ (uIoc_subset_uIcc hu)
      exact (hM ⟨u, hu_icc, rfl⟩).trans (le_max_left _ _)
  rw [Real.norm_eq_abs] at h_le
  rw [Real.dist_eq] at hdist
  have h_abs_eq : |(t - τ) - (t - τ')| = |τ' - τ| := by
    rw [show (t - τ) - (t - τ') = τ' - τ by ring]
  calc |∫ u in (t - τ')..(t - τ), g u| ≤ M' * |(t - τ) - (t - τ')| := h_le
    _ = M' * |τ' - τ| := by rw [h_abs_eq]
    _ < M' * (ε / M') := mul_lt_mul_of_pos_left hdist hM'
    _ = ε := mul_div_cancel₀ _ hM'.ne'

private lemma gS_eq_integral (f : ℝ × ℝ → ℝ) (hf : IsIncidence f) (e : State)
    (he_s : 0 < e.1) (hi_e : 0 < e.2.1) {s : ℝ} (hs : 0 < s) :
    s - e.1 - (∫ u in e.1..s, f (e.1, e.2.1) / f (u, e.2.1)) =
      ∫ z in e.1..s, (1 - f (e.1, e.2.1) / f (z, e.2.1)) := by
  have h_ic : IntervalIntegrable (fun u => f (e.1, e.2.1) / f (u, e.2.1)) volume e.1 s := by
    have h_low : 0 < min e.1 s := lt_min he_s hs
    have h_c : ContinuousOn (fun u => f (e.1, e.2.1) / f (u, e.2.1)) (uIcc e.1 s) :=
      continuousOn_const.div (hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun u hu => ⟨(h_low.trans_le hu.1).le, hi_e.le⟩)
        fun u hu => (f_pos_of_pos hf (h_low.trans_le hu.1) hi_e).ne'
    exact h_c.intervalIntegrable
  rw [intervalIntegral.integral_sub intervalIntegrable_const h_ic, intervalIntegral.integral_const,
    smul_eq_mul, mul_one]

private lemma lyapEndemic_nonneg (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (e : State) (he : IsEndemic p f e) (x : ℝ → State) (t : ℝ)
    (_hcont : ContinuousOn x (Icc (t - K.h) t))
    (hpos : ∀ u ∈ Icc (t - K.h) t, 0 < (x u).1 ∧ 0 < (x u).2.1 ∧ 0 < (x u).2.2) :
    0 ≤ lyapEndemic p K f e x t := by
  have ht_mem : t ∈ Icc (t - K.h) t := ⟨by linarith [K.horizon_pos], le_rfl⟩
  have ht_pos := hpos t ht_mem
  have hs_e : 0 < e.1 := he.2.1
  have hi_e : 0 < e.2.1 := he.2.2.1
  have hr_e : 0 < e.2.2 := he.2.2.2
  have hf_e : 0 < f (e.1, e.2.1) := f_pos_of_pos hf hs_e hi_e
  have h1 : 0 ≤ ∫ z in e.1..(x t).1, (1 - f (e.1, e.2.1) / f (z, e.2.1)) :=
    gS_nonneg f hf e hs_e hi_e ht_pos.1
  have h2 : 0 ≤ e.2.1 * Φ ((x t).2.1 / e.2.1) :=
    mul_nonneg hi_e.le (Φ_nonneg (div_pos ht_pos.2.1 hi_e))
  have h3 : 0 ≤ (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x t).2.2 / e.2.2) :=
    mul_nonneg (mul_nonneg (div_nonneg p.relapse_nonneg
      (add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg).le) hr_e.le)
      (Φ_nonneg (div_pos ht_pos.2.2 hr_e))
  have h4 : 0 ≤ p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
      ∫ u in (t - τ)..t, Φ ((x u).2.1 / e.2.1) := by
    refine mul_nonneg (mul_nonneg p.transmission_pos.le hf_e.le)
      (intervalIntegral.integral_nonneg K.horizon_pos.le fun τ hτ =>
        mul_nonneg (K.nonneg τ hτ) (intervalIntegral.integral_nonneg (by linarith [hτ.1])
          fun u hu => Φ_nonneg (div_pos (hpos u
            ⟨by linarith [hu.1, hτ.2], by linarith [hu.2]⟩).2.1 hi_e)))
  dsimp [lyapEndemic]
  rw [gS_eq_integral f hf e hs_e hi_e ht_pos.1]
  exact add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4

private lemma lyapEndemic_antitone (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (e : State) (he : IsEndemic p f e) (x : ℝ → State) (hx : InteriorSolution p K f x)
    {t₁ t₂ : ℝ} (ht₁ : K.h ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    lyapEndemic p K f e x t₂ ≤ lyapEndemic p K f e x t₁ := by
  let y : ℝ → State := fun u => x (K.h + u)
  have h_shift : ∀ t ≥ K.h, lyapEndemic p K f e y (t - K.h) = lyapEndemic p K f e x t := by
    intro t _
    dsimp [lyapEndemic, y]
    rw [show K.h + (t - K.h) = t by ring]
    congr 2
    refine intervalIntegral.integral_congr fun τ _ => ?_
    congr 1
    have h_eq := (intervalIntegral.integral_comp_add_left (fun u => Φ ((x u).2.1 / e.2.1)) K.h
      (a := t - K.h - τ) (b := t - K.h)).symm
    rw [show K.h + (t - K.h - τ) = t - τ by ring, show K.h + (t - K.h) = t by ring] at h_eq
    exact h_eq.symm
  rw [← h_shift t₁ ht₁, ← h_shift t₂ (ht₁.trans ht₁₂)]
  have h_pos_y : ∀ u ∈ Icc (-K.h) (t₂ - K.h),
      0 < (y u).1 ∧ 0 < (y u).2.1 ∧ 0 < (y u).2.2 := by
    intro u hu
    have hpi := positive_invariant p K f hf x hx.1 hx.2.1 (K.h + u) (by linarith [hu.1])
    exact ⟨hpi.1, hpi.2.1, hpi.2.2.1⟩
  have h_cont_y : ContinuousOn y (Icc (-K.h) (t₂ - K.h)) :=
    hx.1.1.comp (continuousOn_const.add continuousOn_id)
      fun u hu => Set.mem_Ici.mpr (by linarith [hu.1, K.horizon_pos])
  have h_deriv_y : ∀ u ∈ Icc (t₁ - K.h) (t₂ - K.h),
      HasDerivWithinAt y (field p (y u) (flow p K f y u)) (Icc (t₁ - K.h) (t₂ - K.h)) u := by
    intro u hu
    have h_ge : 0 ≤ K.h + u := by linarith [ht₁, hu.1, K.horizon_pos]
    have h_dx : HasDerivWithinAt x (field p (x (K.h + u)) (flow p K f x (K.h + u)))
        (Ici 0) (K.h + u) := hx.1.2 (K.h + u) h_ge
    have h_sub_map : MapsTo (fun v => K.h + v) (Icc (t₁ - K.h) (t₂ - K.h)) (Ici 0) :=
      fun v hv => Set.mem_Ici.mpr (by linarith [ht₁, hv.1, K.horizon_pos])
    have h_comp := h_dx.scomp u ((hasDerivWithinAt_id u (Icc (t₁ - K.h) (t₂ - K.h))).const_add K.h)
      h_sub_map
    have h_fl_eq : flow p K f x (K.h + u) = flow p K f y u := by
      dsimp [flow, y]
      congr 1
      refine intervalIntegral.integral_congr fun τ _ => ?_
      rw [show K.h + (u - τ) = K.h + u - τ by ring]
    change HasDerivWithinAt y (1 • field p (y u) (flow p K f x (K.h + u)))
      (Icc (t₁ - K.h) (t₂ - K.h)) u at h_comp
    simpa [one_smul, h_fl_eq] using h_comp
  have h_diff := lyapEndemic_diff p K f hf e he y (sub_nonneg.mpr ht₁)
    (sub_le_sub_right ht₁₂ K.h) h_cont_y h_pos_y h_deriv_y
  have h_int_np : ∫ u in (t₁ - K.h)..(t₂ - K.h),
      (p.μ * (e.1 - (y u).1) * (1 - f (e.1, e.2.1) / f ((y u).1, e.2.1)) +
        p.δ * e.2.2 *
          (2 - (e.2.1 * (y u).2.2) / ((y u).2.1 * e.2.2) -
            ((y u).2.1 * e.2.2) / (e.2.1 * (y u).2.2)) +
        p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
          (-Φ (f (e.1, e.2.1) / f ((y u).1, e.2.1)) -
            Φ ((e.2.1 / (y u).2.1) * (f ((y u).1, (y (u - τ)).2.1) / f (e.1, e.2.1))) +
            (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1) - (y (u - τ)).2.1 / e.2.1 +
              Real.log (((y (u - τ)).2.1 / e.2.1) /
                (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1)))))) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg (sub_le_sub_right ht₁₂ K.h) fun u hu => ?_
    rw [neg_nonneg]
    have hu_pos := h_pos_y u ⟨by linarith [ht₁, hu.1, K.horizon_pos], hu.2⟩
    have hi_del_cont : ContinuousOn (fun τ => (y (u - τ)).2.1) (Icc 0 K.h) :=
      (continuous_fst.comp continuous_snd).continuousOn.comp
        (h_cont_y.comp (continuousOn_const.sub continuousOn_id)
          fun τ hτ => ⟨by linarith [ht₁, hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩)
        (mapsTo_univ _ _)
    exact lyapEndemic_integrand_nonpos p K f hf e he (y u).1 (y u).2.1 (y u).2.2
      hu_pos.1 hu_pos.2.1 hu_pos.2.2 (fun τ => (y (u - τ)).2.1)
      (fun τ hτ => (h_pos_y (u - τ) ⟨by linarith [ht₁, hu.1, hτ.2],
        by linarith [hu.2, hτ.1]⟩).2.1) hi_del_cont
  linarith

private lemma endemic_uw_nonpos (f : ℝ × ℝ → ℝ) (hf : IsIncidence f) (e : State)
    (hi_e : 0 < e.2.1) (s i_del : ℝ) (hs : 0 < s) (hi_del : 0 < i_del) :
    f (s, i_del) / f (s, e.2.1) - i_del / e.2.1 +
      Real.log ((i_del / e.2.1) / (f (s, i_del) / f (s, e.2.1))) ≤ 0 := by
  have hf_su : 0 < f (s, e.2.1) := f_pos_of_pos hf hs hi_e
  have hf_sτ : 0 < f (s, i_del) := f_pos_of_pos hf hs hi_del
  let u' := i_del / e.2.1
  let w' := f (s, i_del) / f (s, e.2.1)
  have hu' : 0 < u' := div_pos hi_del hi_e
  have hw' : 0 < w' := div_pos hf_sτ hf_su
  have h_log_le : Real.log (u' / w') ≤ u' / w' - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu' hw')
  have h_prod_nn : 0 ≤ (u' - w') * (w' - 1) := by
    rcases le_total i_del e.2.1 with hle | hge
    · have h1 : w' ≤ 1 := by
        rw [div_le_one hf_su]; exact (hf.infective s hs.le) hi_del hi_e hle
      have h2 : u' ≤ w' := by
        have h_ant := hf.ratio_anti s hs.le hi_del hi_e hle
        dsimp only at h_ant
        dsimp [u', w']; rw [div_le_div_iff₀ hi_e hf_su]; rw [div_le_div_iff₀ hi_e hi_del] at h_ant
        nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h1 : 1 ≤ w' := by
        rw [one_le_div hf_su]; exact (hf.infective s hs.le) hi_e hi_del hge
      have h2 : w' ≤ u' := by
        have h_ant := hf.ratio_anti s hs.le hi_e hi_del hge
        dsimp only at h_ant
        dsimp [u', w']; rw [div_le_div_iff₀ hf_su hi_e]; rw [div_le_div_iff₀ hi_del hi_e] at h_ant
        nlinarith
      exact mul_nonneg (by linarith) (by linarith)
  have h_eq : w' - u' + (u' / w' - 1) = -((u' - w') * (w' - 1) / w') := by
    field_simp [hw'.ne']; ring
  have h_neg : -((u' - w') * (w' - 1) / w') ≤ 0 := neg_nonpos.mpr (div_nonneg h_prod_nn hw'.le)
  dsimp [u', w'] at h_log_le h_eq h_neg
  linarith

private lemma endemic_term3_pt_nonpos (f : ℝ × ℝ → ℝ) (hf : IsIncidence f) (e : State)
    (he_s : 0 < e.1) (hi_e : 0 < e.2.1) (s i i_del : ℝ) (hs : 0 < s) (hi : 0 < i)
    (hi_del : 0 < i_del) :
    -Φ (f (e.1, e.2.1) / f (s, e.2.1)) -
      Φ ((e.2.1 / i) * (f (s, i_del) / f (e.1, e.2.1))) +
      (f (s, i_del) / f (s, e.2.1) - i_del / e.2.1 +
        Real.log ((i_del / e.2.1) / (f (s, i_del) / f (s, e.2.1)))) ≤ 0 := by
  have hf_e : 0 < f (e.1, e.2.1) := f_pos_of_pos hf he_s hi_e
  have hf_su : 0 < f (s, e.2.1) := f_pos_of_pos hf hs hi_e
  have hf_sτ : 0 < f (s, i_del) := f_pos_of_pos hf hs hi_del
  have hΦ1 := Φ_nonneg (div_pos hf_e hf_su)
  have hΦ2 := Φ_nonneg (mul_pos (div_pos hi_e hi) (div_pos hf_sτ hf_e))
  have h_uw := endemic_uw_nonpos f hf e hi_e s i_del hs hi_del
  linarith

private lemma endemic_Kh_gronwall (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (e : State) (he : IsEndemic p f e) (x : ℝ → State) (hx : InteriorSolution p K f x)
    (L_f L_sys η₁ : ℝ) (hL_f_nn : 0 ≤ L_f) (hL_sys : 1 ≤ L_sys) (hη₁ : 0 < η₁)
    (hη₁_s : η₁ ≤ e.1 / 2) (hη₁_i : η₁ ≤ e.2.1 / 2) (hη₁_1 : η₁ ≤ 1 / 2)
    (hf_lip : ∀ a ∈ Icc (e.1 / 2) (e.1 + 1) ×ˢ Icc (e.2.1 / 2) (e.2.1 + 1),
      ∀ b ∈ Icc (e.1 / 2) (e.1 + 1) ×ˢ Icc (e.2.1 / 2) (e.2.1 + 1),
        |f a - f b| ≤ L_f * dist a b)
    (h_L_bd : p.μ + p.β * L_f + p.μ + p.c + p.γ + p.δ ≤ L_sys)
    (hclose : ∀ θ ∈ Icc (-K.h) 0,
      dist (x θ) e < η₁ * Real.exp (-(L_sys + 1) * K.h) / 2) :
    ∀ t ∈ Icc 0 K.h, dist (x t) e < η₁ := by
  have hs_e : 0 < e.1 := he.2.1
  have hi_e : 0 < e.2.1 := he.2.2.1
  have h_ex : 0 < p.μ + p.δ := add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg
  let B_si : Set (ℝ × ℝ) := Icc (e.1 / 2) (e.1 + 1) ×ˢ Icc (e.2.1 / 2) (e.2.1 + 1)
  let η : ℝ := η₁ * Real.exp (-(L_sys + 1) * K.h) / 2
  have hη : 0 < η := div_pos (mul_pos hη₁ (Real.exp_pos _)) two_pos
  by_contra h_neg
  push Not at h_neg
  let S_bad : Set ℝ := {t ∈ Icc 0 K.h | η₁ ≤ dist (x t) e}
  have hS_ne : S_bad.Nonempty := by obtain ⟨t, ht, hdt⟩ := h_neg; exact ⟨t, ht, hdt⟩
  let t_star : ℝ := sInf S_bad
  have ht_mem : t_star ∈ S_bad := by
    have h_cont_d : ContinuousOn (fun t => dist (x t) e) (Icc 0 K.h) :=
      (continuous_id.dist continuous_const).continuousOn.comp
        (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr
          (neg_nonpos.mpr K.horizon_pos.le)))) (mapsTo_univ _ _)
    have h_cl : IsClosed S_bad :=
      h_cont_d.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    exact h_cl.csInf_mem hS_ne ⟨0, fun _ h => h.1.1⟩
  have ht_ge0 : 0 ≤ t_star := ht_mem.1.1
  have ht_le_Kh : t_star ≤ K.h := ht_mem.1.2
  have ht_pos : 0 < t_star := by
    rcases eq_or_lt_of_le ht_ge0 with ht0 | hpos
    · have h_d0 := hclose 0 ⟨by linarith [K.horizon_pos], le_rfl⟩
      have hη_lt : η < η₁ := by
        have hexp : Real.exp (-(L_sys + 1) * K.h) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [K.horizon_pos])
        dsimp [η]; nlinarith
      dsimp [η] at hη_lt
      linarith [ht_mem.2, ht0 ▸ h_d0]
    · exact hpos
  have h_exp_bd : ∀ u ∈ Icc 0 t_star, dist (x u) e ≤ η * Real.exp ((L_sys + 1) * u) := by
    by_contra h_neg2
    push Not at h_neg2
    let S2 : Set ℝ := {u ∈ Icc 0 t_star | η * Real.exp ((L_sys + 1) * u) ≤ dist (x u) e}
    have hS2_ne : S2.Nonempty := by obtain ⟨u, hu, hdu⟩ := h_neg2; exact ⟨u, hu, hdu.le⟩
    let u₀ : ℝ := sInf S2
    have hu₀_mem : u₀ ∈ S2 := by
      have h_cont_g : ContinuousOn (fun u => dist (x u) e - η * Real.exp ((L_sys + 1) * u))
          (Icc 0 t_star) :=
        ((continuous_id.dist continuous_const).continuousOn.comp
          (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr
            (neg_nonpos.mpr K.horizon_pos.le)))) (mapsTo_univ _ _)).sub
          (continuousOn_const.mul (Continuous.continuousOn (by fun_prop)))
      have h_cl : IsClosed S2 := by
        have h_eq : S2 = {u ∈ Icc 0 t_star | 0 ≤ dist (x u) e - η * Real.exp ((L_sys + 1) * u)} :=
          by
          ext u; simp [S2, sub_nonneg]
        rw [h_eq]
        exact h_cont_g.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      exact h_cl.csInf_mem hS2_ne ⟨0, fun _ h => h.1.1⟩
    have hu₀_pos : 0 < u₀ := by
      rcases eq_or_lt_of_le hu₀_mem.1.1 with h0 | hpos
      · have h_d0 := hclose 0 ⟨by linarith [K.horizon_pos], le_rfl⟩
        have h_m := hu₀_mem.2
        dsimp [η] at h_m
        rw [← h0, mul_zero, Real.exp_zero, mul_one] at h_m
        linarith [h_m, h_d0]
      · exact hpos
    have h_bd_lt : ∀ v ∈ Ico (-K.h) u₀,
        dist (x v) e ≤ η * Real.exp ((L_sys + 1) * max v 0) := by
      intro v hv
      by_cases hv0 : v ≤ 0
      · rw [max_eq_right hv0, mul_zero, Real.exp_zero, mul_one]
        exact (hclose v ⟨hv.1, hv0⟩).le
      · push Not at hv0
        rw [max_eq_left hv0.le]
        by_contra hgt
        push Not at hgt
        have : u₀ ≤ v := csInf_le ⟨0, fun _ h => h.1.1⟩
          ⟨⟨hv0.le, hv.2.le.trans hu₀_mem.1.2⟩, hgt.le⟩
        linarith [hv.2]
    have h_bd_le : ∀ v ∈ Icc (-K.h) u₀,
        dist (x v) e ≤ η * Real.exp ((L_sys + 1) * max v 0) := by
      intro v hv
      rcases eq_or_lt_of_le hv.2 with rfl | hlt
      · have h_lim1 : Tendsto (fun w => dist (x w) e) (𝓝[<] u₀) (𝓝 (dist (x u₀) e)) := by
          have hc : ContinuousOn (fun w => dist (x w) e) (Icc 0 u₀) :=
            (continuous_id.dist continuous_const).continuousOn.comp
              (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr
                (neg_nonpos.mpr K.horizon_pos.le)))) (mapsTo_univ _ _)
          exact nhdsWithin_Ioo_eq_nhdsLT (a := 0) hu₀_pos ▸
            (hc.continuousWithinAt ⟨hu₀_pos.le, le_rfl⟩).mono_left
              (nhdsWithin_mono _ Ioo_subset_Icc_self)
        have h_lim2 : Tendsto (fun w => η * Real.exp ((L_sys + 1) * max w 0)) (𝓝[<] u₀)
            (𝓝 (η * Real.exp ((L_sys + 1) * max u₀ 0))) :=
          ((Continuous.continuousOn (by fun_prop) : ContinuousOn
            (fun w => η * Real.exp ((L_sys + 1) * max w 0)) univ).continuousAt
            univ_mem).tendsto.mono_left nhdsWithin_le_nhds
        have h_ev : ∀ᶠ w in 𝓝[<] u₀, dist (x w) e ≤ η * Real.exp ((L_sys + 1) * max w 0) :=
          eventually_nhdsWithin_iff.mpr
            (Filter.Eventually.mono (Ioi_mem_nhds hu₀_pos) fun w hw_pos hw_lt =>
              h_bd_lt w ⟨(neg_nonpos.mpr K.horizon_pos.le).trans (le_of_lt hw_pos), hw_lt⟩)
        exact le_of_tendsto_of_tendsto h_lim1 h_lim2 h_ev
      · exact h_bd_lt v ⟨hv.1, hlt⟩
    have h_bd_η₁ : ∀ v ∈ Icc (-K.h) u₀, dist (x v) e ≤ η₁ := by
      intro v hv
      have hexp : Real.exp ((L_sys + 1) * max v 0) ≤ Real.exp ((L_sys + 1) * K.h) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (max_le (hv.2.trans (hu₀_mem.1.2.trans ht_le_Kh))
          K.horizon_pos.le) (by linarith)
      have h_eq : η * Real.exp ((L_sys + 1) * K.h) = η₁ / 2 := by
        dsimp [η]
        rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, neg_mul,
          neg_add_cancel, Real.exp_zero, mul_one]
      calc dist (x v) e ≤ η * Real.exp ((L_sys + 1) * max v 0) := h_bd_le v hv
        _ ≤ η * Real.exp ((L_sys + 1) * K.h) := mul_le_mul_of_nonneg_left hexp hη.le
        _ = η₁ / 2 := h_eq
        _ ≤ η₁ := half_le_self hη₁.le
    have h_in_B : ∀ v ∈ Icc (-K.h) u₀, ((x v).1, (x v).2.1) ∈ B_si := by
      intro v hv
      have h_d := h_bd_η₁ v hv
      have h1 : |(x v).1 - e.1| ≤ η₁ := by
        simpa [Prod.dist_eq, Real.dist_eq] using (max_le_iff.mp h_d).1
      have h2 : |(x v).2.1 - e.2.1| ≤ η₁ := by
        simpa [Prod.dist_eq, Real.dist_eq] using (max_le_iff.mp (max_le_iff.mp h_d).2).1
      exact ⟨⟨by linarith [abs_le.mp h1, hη₁_s], by linarith [abs_le.mp h1, hη₁_1]⟩,
        ⟨by linarith [abs_le.mp h2, hη₁_i], by linarith [abs_le.mp h2, hη₁_1]⟩⟩
    have he_B : (e.1, e.2.1) ∈ B_si :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have h_fld_bd : ∀ v ∈ Icc 0 u₀,
        ‖field p (x v) (flow p K f x v)‖ ≤ L_sys * (η * Real.exp ((L_sys + 1) * v)) := by
      intro v hv
      have hv_icc : v ∈ Icc (-K.h) u₀ := ⟨by linarith [hv.1, K.horizon_pos], hv.2⟩
      have h_eq0 : field p e (p.β * f (e.1, e.2.1)) = 0 := he.1
      have h_fl_bd : |flow p K f x v - p.β * f (e.1, e.2.1)| ≤
          p.β * L_f * (η * Real.exp ((L_sys + 1) * v)) := by
        dsimp [flow]
        have h_c1 : p.β * f (e.1, e.2.1) =
            p.β * ∫ τ in (0 : ℝ)..K.h, K.density τ * f (e.1, e.2.1) := by
          rw [intervalIntegral.integral_mul_const, K.normalized, one_mul]
        rw [h_c1, ← mul_sub, abs_mul, abs_of_pos p.transmission_pos]
        have h_ic1 := (flow_integrand_continuousOn p K f hf x
          (hx.1.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1]))
          (fun w hw => ⟨(half_pos hs_e).le.trans (h_in_B w ⟨by linarith [hw.1],
            by linarith [hw.2, hv.2]⟩).1.1, (half_pos hi_e).le.trans (h_in_B w
            ⟨by linarith [hw.1], by linarith [hw.2, hv.2]⟩).2.1⟩)
          v ⟨hv.1, le_rfl⟩).intervalIntegrable_of_Icc (μ := volume) K.horizon_pos.le
        have h_ic2 : IntervalIntegrable (fun τ => K.density τ * f (e.1, e.2.1)) volume 0 K.h :=
          (K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc
            (μ := volume) K.horizon_pos.le
        rw [← intervalIntegral.integral_sub h_ic1 h_ic2]
        have h_nrm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (f := fun τ => K.density τ * f ((x v).1, (x (v - τ)).2.1) -
            K.density τ * f (e.1, e.2.1)) K.horizon_pos.le
        rw [Real.norm_eq_abs] at h_nrm
        have h_mono : ∫ τ in (0 : ℝ)..K.h, ‖K.density τ * f ((x v).1, (x (v - τ)).2.1) -
            K.density τ * f (e.1, e.2.1)‖ ≤
            ∫ τ in (0 : ℝ)..K.h, K.density τ * (L_f * (η * Real.exp ((L_sys + 1) * v))) := by
          refine intervalIntegral.integral_mono_on K.horizon_pos.le
            (((flow_integrand_continuousOn p K f hf x
              (hx.1.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1]))
              (fun w hw => ⟨(half_pos hs_e).le.trans (h_in_B w
                ⟨by linarith [hw.1], by linarith [hw.2, hv.2]⟩).1.1,
                (half_pos hi_e).le.trans (h_in_B w
                ⟨by linarith [hw.1], by linarith [hw.2, hv.2]⟩).2.1⟩)
              v ⟨hv.1, le_rfl⟩).sub (K.continuousOn.mul
                continuousOn_const)).norm.intervalIntegrable_of_Icc
              (μ := volume) K.horizon_pos.le)
            ((K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume)
              K.horizon_pos.le)
            fun τ hτ => ?_
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (K.nonneg τ hτ)]
          refine mul_le_mul_of_nonneg_left ?_ (K.nonneg τ hτ)
          have hvτ_icc : v - τ ∈ Icc (-K.h) u₀ :=
            ⟨by linarith [hv.1, hτ.2], by linarith [hv.2, hτ.1]⟩
          have h_pair_in : ((x v).1, (x (v - τ)).2.1) ∈ B_si :=
            ⟨(h_in_B v hv_icc).1, (h_in_B (v - τ) hvτ_icc).2⟩
          have h_dist_pair : dist ((x v).1, (x (v - τ)).2.1) (e.1, e.2.1) ≤
              η * Real.exp ((L_sys + 1) * v) := by
            rw [Prod.dist_eq, max_le_iff]
            have hd1 : dist (x v).1 e.1 ≤ dist (x v) e := by
              simp [Prod.dist_eq]
            have hd2 : dist (x (v - τ)).2.1 e.2.1 ≤ dist (x (v - τ)) e := by
              simp [Prod.dist_eq]
            have hexp_mono : Real.exp ((L_sys + 1) * max (v - τ) 0) ≤
                Real.exp ((L_sys + 1) * v) := by
              apply Real.exp_le_exp.mpr
              exact mul_le_mul_of_nonneg_left (max_le (by linarith [hτ.1]) hv.1) (by linarith)
            exact ⟨hd1.trans (by simpa [max_eq_left hv.1] using h_bd_le v hv_icc),
              hd2.trans ((h_bd_le (v - τ) hvτ_icc).trans
                (mul_le_mul_of_nonneg_left hexp_mono hη.le))⟩
          exact (hf_lip _ h_pair_in _ he_B).trans
            (mul_le_mul_of_nonneg_left h_dist_pair hL_f_nn)
        rw [intervalIntegral.integral_mul_const, K.normalized, one_mul] at h_mono
        calc p.β * |∫ τ in (0 : ℝ)..K.h, K.density τ * f ((x v).1, (x (v - τ)).2.1) -
              K.density τ * f (e.1, e.2.1)|
            ≤ p.β * (L_f * (η * Real.exp ((L_sys + 1) * v))) :=
              mul_le_mul_of_nonneg_left (h_nrm.trans h_mono) p.transmission_pos.le
          _ = p.β * L_f * (η * Real.exp ((L_sys + 1) * v)) := by ring
      have hd_v := h_bd_le v hv_icc
      rw [max_eq_left hv.1] at hd_v
      have hd1 : |(x v).1 - e.1| ≤ η * Real.exp ((L_sys + 1) * v) :=
        (by simp [Prod.dist_eq, Real.dist_eq] :
          |(x v).1 - e.1| ≤ dist (x v) e).trans hd_v
      have hd2 : |(x v).2.1 - e.2.1| ≤ η * Real.exp ((L_sys + 1) * v) :=
        (by simp [Prod.dist_eq, Real.dist_eq] :
          |(x v).2.1 - e.2.1| ≤ dist (x v) e).trans hd_v
      have hd3 : |(x v).2.2 - e.2.2| ≤ η * Real.exp ((L_sys + 1) * v) :=
        (by simp [Prod.dist_eq, Real.dist_eq] :
          |(x v).2.2 - e.2.2| ≤ dist (x v) e).trans hd_v
      rw [← sub_zero (field p (x v) (flow p K f x v)), ← h_eq0, Prod.norm_def, Prod.norm_def,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have h_f1 : |(field p (x v) (flow p K f x v)).1 - (field p e (p.β * f (e.1, e.2.1))).1| ≤
          L_sys * (η * Real.exp ((L_sys + 1) * v)) := by
        dsimp [field]
        rw [show p.Λ - p.μ * (x v).1 - flow p K f x v -
            (p.Λ - p.μ * e.1 - p.β * f (e.1, e.2.1)) =
            -p.μ * ((x v).1 - e.1) - (flow p K f x v - p.β * f (e.1, e.2.1)) by ring]
        calc |-p.μ * ((x v).1 - e.1) - (flow p K f x v - p.β * f (e.1, e.2.1))|
            ≤ |-p.μ * ((x v).1 - e.1)| + |flow p K f x v - p.β * f (e.1, e.2.1)| := abs_sub _ _
          _ = p.μ * |(x v).1 - e.1| + |flow p K f x v - p.β * f (e.1, e.2.1)| := by
              rw [abs_mul, abs_neg, abs_of_pos p.death_pos]
          _ ≤ (p.μ + p.β * L_f) * (η * Real.exp ((L_sys + 1) * v)) := by
              have h_m1 := mul_le_mul_of_nonneg_left hd1 p.death_pos.le
              linarith [h_m1, h_fl_bd]
          _ ≤ L_sys * (η * Real.exp ((L_sys + 1) * v)) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hη.le (Real.exp_pos _).le)
              linarith [p.death_pos, p.diseaseDeath_nonneg, p.recovery_pos,
                p.relapse_nonneg, p.transmission_pos, hL_f_nn,
                mul_nonneg p.transmission_pos.le hL_f_nn, h_L_bd]
      have h_f2 : |(field p (x v) (flow p K f x v)).2.1 - (field p e (p.β * f (e.1, e.2.1))).2.1| ≤
          L_sys * (η * Real.exp ((L_sys + 1) * v)) := by
        dsimp [field]
        rw [show flow p K f x v - (p.μ + p.c + p.γ) * (x v).2.1 + p.δ * (x v).2.2 -
            (p.β * f (e.1, e.2.1) - (p.μ + p.c + p.γ) * e.2.1 + p.δ * e.2.2) =
            (flow p K f x v - p.β * f (e.1, e.2.1)) - (p.μ + p.c + p.γ) * ((x v).2.1 - e.2.1) +
              p.δ * ((x v).2.2 - e.2.2) by ring]
        have h_t1 := abs_add_le ((flow p K f x v - p.β * f (e.1, e.2.1)) -
          (p.μ + p.c + p.γ) * ((x v).2.1 - e.2.1)) (p.δ * ((x v).2.2 - e.2.2))
        have h_t2 := abs_sub (flow p K f x v - p.β * f (e.1, e.2.1))
          ((p.μ + p.c + p.γ) * ((x v).2.1 - e.2.1))
        have h_μcγ : 0 ≤ p.μ + p.c + p.γ := by
          linarith [p.death_pos, p.diseaseDeath_nonneg, p.recovery_pos]
        rw [abs_mul, abs_of_nonneg h_μcγ] at h_t2
        rw [abs_mul, abs_of_nonneg p.relapse_nonneg] at h_t1
        calc |(flow p K f x v - p.β * f (e.1, e.2.1)) -
              (p.μ + p.c + p.γ) * ((x v).2.1 - e.2.1) + p.δ * ((x v).2.2 - e.2.2)|
            ≤ |flow p K f x v - p.β * f (e.1, e.2.1)| + (p.μ + p.c + p.γ) * |(x v).2.1 - e.2.1| +
                p.δ * |(x v).2.2 - e.2.2| := by linarith
          _ ≤ (p.β * L_f + p.μ + p.c + p.γ + p.δ) * (η * Real.exp ((L_sys + 1) * v)) := by
              nlinarith [mul_le_mul_of_nonneg_left hd2 h_μcγ,
                mul_le_mul_of_nonneg_left hd3 p.relapse_nonneg]
          _ ≤ L_sys * (η * Real.exp ((L_sys + 1) * v)) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hη.le (Real.exp_pos _).le)
              linarith [p.death_pos, h_L_bd]
      have h_f3 : |(field p (x v) (flow p K f x v)).2.2 - (field p e (p.β * f (e.1, e.2.1))).2.2| ≤
          L_sys * (η * Real.exp ((L_sys + 1) * v)) := by
        dsimp [field]
        rw [show p.γ * (x v).2.1 - (p.μ + p.δ) * (x v).2.2 -
            (p.γ * e.2.1 - (p.μ + p.δ) * e.2.2) =
            p.γ * ((x v).2.1 - e.2.1) - (p.μ + p.δ) * ((x v).2.2 - e.2.2) by ring]
        have h_t := abs_sub (p.γ * ((x v).2.1 - e.2.1)) ((p.μ + p.δ) * ((x v).2.2 - e.2.2))
        rw [abs_mul, abs_of_pos p.recovery_pos, abs_mul, abs_of_nonneg h_ex.le] at h_t
        calc |p.γ * ((x v).2.1 - e.2.1) - (p.μ + p.δ) * ((x v).2.2 - e.2.2)|
            ≤ p.γ * |(x v).2.1 - e.2.1| + (p.μ + p.δ) * |(x v).2.2 - e.2.2| := h_t
          _ ≤ (p.γ + p.μ + p.δ) * (η * Real.exp ((L_sys + 1) * v)) := by
              nlinarith [mul_le_mul_of_nonneg_left hd2 p.recovery_pos.le,
                mul_le_mul_of_nonneg_left hd3 h_ex.le]
          _ ≤ L_sys * (η * Real.exp ((L_sys + 1) * v)) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hη.le (Real.exp_pos _).le)
              linarith [p.transmission_pos, p.diseaseDeath_nonneg, p.recovery_pos,
                p.death_pos, p.relapse_nonneg, hL_f_nn,
                mul_nonneg p.transmission_pos.le hL_f_nn, h_L_bd]
      exact max_le h_f1 (max_le h_f2 h_f3)
    have h_fld_c : ContinuousOn (fun v => field p (x v) (flow p K f x v)) (Icc 0 u₀) := by
      have h_fl_c := flow_continuousOn_Icc p K f hf x le_rfl hu₀_pos.le
        (hx.1.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1]))
        (fun w hw => ⟨(half_pos hs_e).le.trans (h_in_B w ⟨hw.1, hw.2⟩).1.1,
          (half_pos hi_e).le.trans (h_in_B w ⟨hw.1, hw.2⟩).2.1⟩)
      have hx_c : ContinuousOn x (Icc 0 u₀) :=
        hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr
          K.horizon_pos.le)))
      have h1 := continuous_fst.continuousOn.comp hx_c (fun _ _ => mem_univ _)
      have h2 := continuous_fst.continuousOn.comp (continuous_snd.continuousOn.comp hx_c
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
      have h3 := continuous_snd.continuousOn.comp (continuous_snd.continuousOn.comp hx_c
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
      exact ContinuousOn.prodMk ((continuousOn_const.sub (continuousOn_const.mul h1)).sub h_fl_c)
        (ContinuousOn.prodMk ((h_fl_c.sub (continuousOn_const.mul h2)).add (continuousOn_const.mul
          h3))
          ((continuousOn_const.mul h2).sub (continuousOn_const.mul h3)))
    have h_ftc : x u₀ - x 0 = ∫ v in (0 : ℝ)..u₀, field p (x v) (flow p K f x v) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu₀_pos.le
        (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr
          K.horizon_pos.le))))
        (fun v hv => (hx.1.2 v hv.1.le).hasDerivAt (Ici_mem_nhds (a := 0) hv.1))
        (h_fld_c.intervalIntegrable_of_Icc (μ := volume) hu₀_pos.le)).symm
    have h_nrm_x : dist (x u₀) e ≤ dist (x 0) e +
        ∫ v in (0 : ℝ)..u₀, ‖field p (x v) (flow p K f x v)‖ := by
      have h1 : dist (x u₀) e ≤ dist (x u₀) (x 0) + dist (x 0) e := dist_triangle _ _ _
      have h2 : dist (x u₀) (x 0) = ‖x u₀ - x 0‖ := dist_eq_norm _ _
      rw [h2, h_ftc] at h1
      have h_nrm_i := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun v => field p (x v) (flow p K f x v)) hu₀_pos.le
      exact h1.trans (by linarith)
    have h_int_exp : ∫ v in (0 : ℝ)..u₀, ‖field p (x v) (flow p K f x v)‖ ≤
        L_sys * η / (L_sys + 1) * (Real.exp ((L_sys + 1) * u₀) - 1) := by
      have h_mono := intervalIntegral.integral_mono_on hu₀_pos.le
        (h_fld_c.norm.intervalIntegrable_of_Icc (μ := volume) hu₀_pos.le)
        ((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable_of_Icc
          (μ := volume) hu₀_pos.le)
        h_fld_bd
      have h_ev : ∫ v in (0 : ℝ)..u₀, L_sys * (η * Real.exp ((L_sys + 1) * v)) =
          L_sys * η / (L_sys + 1) * (Real.exp ((L_sys + 1) * u₀) - 1) := by
        have h_eq_fn : (fun v => L_sys * (η * Real.exp ((L_sys + 1) * v))) =
            (fun v => L_sys * η / (L_sys + 1) * (Real.exp ((L_sys + 1) * v) * (L_sys + 1))) := by
          ext v; field_simp [(by linarith : L_sys + 1 ≠ 0)]
        rw [h_eq_fn, intervalIntegral.integral_const_mul]
        have h_ftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u₀)
          (f := fun v => Real.exp ((L_sys + 1) * v))
          (fun v _ => by simpa using ((hasDerivAt_id v).const_mul (L_sys + 1)).exp)
          ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc
            (μ := volume) hu₀_pos.le)
        rw [h_ftc2, mul_zero, Real.exp_zero]
      exact h_mono.trans_eq h_ev
    have h_d0 := hclose 0 ⟨by linarith [K.horizon_pos], le_rfl⟩
    have h_strict : dist (x u₀) e < η * Real.exp ((L_sys + 1) * u₀) := by
      have h_exp_ge1 : 1 ≤ Real.exp ((L_sys + 1) * u₀) :=
        Real.one_le_exp (mul_nonneg (by linarith) hu₀_pos.le)
      have h_frac : L_sys / (L_sys + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h_prod : L_sys * η / (L_sys + 1) * (Real.exp ((L_sys + 1) * u₀) - 1) ≤
          η * (Real.exp ((L_sys + 1) * u₀) - 1) := by
        rw [show L_sys * η / (L_sys + 1) = (L_sys / (L_sys + 1)) * η by ring, mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg hη.le (sub_nonneg.mpr h_exp_ge1)) h_frac.le
      have h_d0' : dist (x 0) e < η := h_d0
      linarith [hu₀_mem.2, h_d0']
    linarith [hu₀_mem.2]
  have h_bd_t : dist (x t_star) e ≤ η₁ / 2 := by
    have hexp : Real.exp ((L_sys + 1) * t_star) ≤ Real.exp ((L_sys + 1) * K.h) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le_Kh (by linarith))
    have h_eq : η * Real.exp ((L_sys + 1) * K.h) = η₁ / 2 := by
      dsimp [η]
      rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, neg_mul,
        neg_add_cancel, Real.exp_zero, mul_one]
    exact (h_exp_bd t_star ⟨ht_ge0, le_rfl⟩).trans
      ((mul_le_mul_of_nonneg_left hexp hη.le).trans_eq h_eq)
  linarith [ht_mem.2]

private lemma endemic_lyapunov_stable (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (e : State) (he : IsEndemic p f e) :
    ∀ ε > 0, ∃ η > 0, ∀ x : ℝ → State, InteriorSolution p K f x →
      (∀ θ ∈ Icc (-K.h) 0, dist (x θ) e < η) →
      ∀ t ≥ 0, dist (x t) e < ε := by
  intro ε hε
  have hs_e : 0 < e.1 := he.2.1
  have hi_e : 0 < e.2.1 := he.2.2.1
  have hr_e : 0 < e.2.2 := he.2.2.2
  have hf_e : 0 < f (e.1, e.2.1) := f_pos_of_pos hf hs_e hi_e
  have h_ex : 0 < p.μ + p.δ := add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg
  let ε_i : ℝ := min (ε / 2) ((p.μ + p.δ) * ε / (4 * p.γ))
  have hε_i : 0 < ε_i := lt_min (half_pos hε)
    (div_pos (mul_pos h_ex hε) (mul_pos (by norm_num) p.recovery_pos))
  let ε_si : ℝ := min (ε / 2) (min ε_i (min (e.1 / 2) (e.2.1 / 2)))
  have hε_si : 0 < ε_si := lt_min (half_pos hε)
    (lt_min hε_i (lt_min (half_pos hs_e) (half_pos hi_e)))
  obtain ⟨δ_S, hδ_S, hδ_S_spec⟩ := gS_coercive f hf e hs_e hi_e hε_si
  obtain ⟨δ_Φ, hδ_Φ, hδ_Φ_spec⟩ := Phi_coercive (div_pos hε_si hi_e)
  let δ_V : ℝ := min δ_S (e.2.1 * δ_Φ)
  have hδ_V : 0 < δ_V := lt_min hδ_S (mul_pos hi_e hδ_Φ)
  -- Local Lipschitz bound for `f` on `B_si := [e.1/2, e.1+1] × [e.2.1/2, e.2.1+1]`
  let B_si : Set (ℝ × ℝ) := Icc (e.1 / 2) (e.1 + 1) ×ˢ Icc (e.2.1 / 2) (e.2.1 + 1)
  have hB_sub : B_si ⊆ Ioi 0 ×ˢ Ioi 0 :=
    prod_mono (fun _ hz => Set.mem_Ioi.mpr (by linarith [hz.1]))
      (fun _ hz => Set.mem_Ioi.mpr (by linarith [hz.1]))
  have hB_cpt : IsCompact B_si := isCompact_Icc.prod isCompact_Icc
  have hf_diff_on : ∀ z ∈ B_si, DifferentiableWithinAt ℝ f (Ioi 0 ×ˢ Ioi 0) z :=
    fun z hz => (hf.smooth.contDiffWithinAt (hB_sub hz)).differentiableWithinAt (by norm_num)
  -- Bounded derivative on `B_si` via continuity of `fderivWithin` on `Ioi 0 ×ˢ Ioi 0`
  have hf_cont_deriv : ContinuousOn (fun z => ‖fderivWithin ℝ f (Ioi 0 ×ˢ Ioi 0) z‖) B_si :=
    (hf.smooth.continuousOn_fderivWithin ((uniqueDiffOn_Ioi (0 : ℝ)).prod (uniqueDiffOn_Ioi (0 :
      ℝ)))
      le_rfl).norm.mono hB_sub
  obtain ⟨L_f0, hL_f0⟩ := hB_cpt.bddAbove_image hf_cont_deriv
  let L_f : ℝ := max L_f0 0
  have hL_f_nn : 0 ≤ L_f := le_max_right _ _
  have hf_lip : ∀ a ∈ B_si, ∀ b ∈ B_si, |f a - f b| ≤ L_f * dist a b := by
    intro a ha b hb
    have h_cvx : Convex ℝ B_si := (convex_Icc _ _).prod (convex_Icc _ _)
    have h_seg : ∀ z ∈ segment ℝ a b, z ∈ B_si := fun z hz => h_cvx.segment_subset ha hb hz
    have h_mvt := Convex.norm_image_sub_le_of_norm_fderivWithin_le
      (f := f) (s := B_si) (C := L_f)
      (fun z hz => (hf_diff_on z hz).mono hB_sub)
      (fun z hz => by
        have h_eq : fderivWithin ℝ f B_si z = fderivWithin ℝ f (Ioi 0 ×ˢ Ioi 0) z :=
          fderivWithin_subset hB_sub
            (((uniqueDiffOn_Icc (by linarith : e.1 / 2 < e.1 + 1)).prod
              (uniqueDiffOn_Icc (by linarith : e.2.1 / 2 < e.2.1 + 1))) z hz)
            (hf_diff_on z hz)
        rw [h_eq]
        exact (hL_f0 ⟨z, hz, rfl⟩).trans (le_max_left _ _))
      h_cvx hb ha
    simpa [Real.norm_eq_abs, dist_eq_norm] using h_mvt
  -- Constant `L_sys` bounding `‖field p z (flow ...) - field p e (p.β * f (e.1, e.2.1))‖`
  let L_sys : ℝ := max (p.μ + p.β * L_f + p.μ + p.c + p.γ + p.δ) 1
  have hL_sys : 1 ≤ L_sys := le_max_right _ _
  -- Use uniform bound `M_gS := max (f (e.1, e.2.1) / f (e.1 / 2, e.2.1)) 1`
  let M_gS : ℝ := max (f (e.1, e.2.1) / f (e.1 / 2, e.2.1)) 1
  have hM_gS : 1 ≤ M_gS := le_max_right _ _
  have h_gS_le : ∀ s ∈ Icc (e.1 / 2) (e.1 + 1),
      (∫ z in e.1..s, (1 - f (e.1, e.2.1) / f (z, e.2.1))) ≤ M_gS * |s - e.1| := by
    intro s hs
    have hf_min : 0 < f (e.1 / 2, e.2.1) := f_pos_of_pos hf (half_pos hs_e) hi_e
    rcases le_total e.1 s with hes | hse
    · calc ∫ z in e.1..s, (1 - f (e.1, e.2.1) / f (z, e.2.1))
          ≤ ∫ _ in e.1..s, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on hes ?_
              (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hes) fun z hz => ?_
            · refine (continuousOn_const.sub (continuousOn_const.div ?_ fun z (hz : z ∈ Icc e.1 s)
              =>
                (f_pos_of_pos hf (hs_e.trans_le hz.1) hi_e).ne')).intervalIntegrable_of_Icc
                  (μ := volume) hes
              exact hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
                fun z hz => ⟨(hs_e.trans_le hz.1).le, hi_e.le⟩
            · have hfz := f_pos_of_pos hf (hs_e.trans_le hz.1) hi_e
              linarith [div_pos hf_e hfz]
        _ = 1 * |s - e.1| := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, one_mul,
            abs_of_nonneg (sub_nonneg.mpr hes)]
        _ ≤ M_gS * |s - e.1| := mul_le_mul_of_nonneg_right hM_gS (abs_nonneg _)
    · have h_ic : ContinuousOn (fun z => -(1 - f (e.1, e.2.1) / f (z, e.2.1))) (Icc s e.1) := by
        refine (continuousOn_const.sub (continuousOn_const.div ?_ fun z (hz : z ∈ Icc s e.1) =>
          (f_pos_of_pos hf (by linarith [hs.1, hz.1, hs_e]) hi_e).ne')).neg
        exact hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun z (hz : z ∈ Icc s e.1) =>
            Set.mem_prod.mpr ⟨Set.mem_Ici.mpr (by linarith [hs.1, hz.1, hs_e]),
              Set.mem_Ici.mpr hi_e.le⟩
      have h_eq : ∫ z in e.1..s, (1 - f (e.1, e.2.1) / f (z, e.2.1)) =
          ∫ z in s..e.1, -(1 - f (e.1, e.2.1) / f (z, e.2.1)) := by
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_neg]
      rw [h_eq]
      calc ∫ z in s..e.1, -(1 - f (e.1, e.2.1) / f (z, e.2.1))
          ≤ ∫ _ in s..e.1, (f (e.1, e.2.1) / f (e.1 / 2, e.2.1)) :=
            intervalIntegral.integral_mono_on hse (h_ic.intervalIntegrable_of_Icc (μ := volume) hse)
              (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hse) fun z hz => by
                have hfz := f_pos_of_pos hf ((half_pos hs_e).trans_le (hs.1.trans hz.1)) hi_e
                have h_le : f (e.1 / 2, e.2.1) ≤ f (z, e.2.1) :=
                  (hf.susceptible e.2.1 hi_e).monotoneOn (Set.mem_Ici.mpr (half_pos hs_e).le)
                    (Set.mem_Ici.mpr ((half_pos hs_e).le.trans (hs.1.trans hz.1)))
                    (hs.1.trans hz.1)
                have h_div := div_le_div_of_nonneg_left hf_e.le hf_min h_le
                linarith
        _ = (f (e.1, e.2.1) / f (e.1 / 2, e.2.1)) * |s - e.1| := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm,
              abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hse)]
        _ ≤ M_gS * |s - e.1| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have h_Phi_le : ∀ z : ℝ, 1 / 2 ≤ z → Φ z ≤ 2 * |z - 1| := by
    intro z hz
    dsimp [Φ]
    rcases le_total z 1 with hz1 | hz1
    · have h_log : -Real.log z ≤ 1 / z - 1 := by
        have := Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith : 0 < z))
        rw [Real.log_div one_ne_zero (by linarith : z ≠ 0), Real.log_one, zero_sub] at this
        linarith
      have h_div : 1 / z - 1 = (1 - z) / z := by field_simp [(by linarith : z ≠ 0)]
      have h_inv_le : (1 - z) / z ≤ 2 * |z - 1| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hz1), neg_sub, div_eq_mul_inv]
        have h_z_inv : z⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        nlinarith [sub_nonneg.mpr hz1]
      linarith
    · have h_log_nn : 0 ≤ Real.log z := Real.log_nonneg hz1
      rw [abs_of_nonneg (sub_nonneg.mpr hz1)]
      linarith [sub_nonneg.mpr hz1]
  let C_V : ℝ := M_gS + 2 + 2 * (p.δ / (p.μ + p.δ)) + 2 * p.β * f (e.1, e.2.1) * K.h / e.2.1 + 1
  have hC_V : 0 < C_V := by
    have h1 : 0 ≤ 2 * (p.δ / (p.μ + p.δ)) := mul_nonneg two_pos.le
      (div_nonneg p.relapse_nonneg h_ex.le)
    have h2 : 0 ≤ 2 * p.β * f (e.1, e.2.1) * K.h / e.2.1 :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le p.transmission_pos.le) hf_e.le)
        K.horizon_pos.le) hi_e.le
    dsimp [C_V]; linarith
  obtain ⟨η₁, hη₁, hη₁_ε, hη₁_si, hη₁_δ, hη₁_s, hη₁_i, hη₁_r, hη₁_1⟩ :
      ∃ η₁ > 0, η₁ ≤ ε / 4 ∧ η₁ ≤ ε_si ∧ η₁ ≤ δ_V / (2 * C_V) ∧
        η₁ ≤ e.1 / 2 ∧ η₁ ≤ e.2.1 / 2 ∧ η₁ ≤ e.2.2 / 2 ∧ η₁ ≤ 1 / 2 :=
    ⟨min (min (ε / 4) ε_si) (min (δ_V / (2 * C_V))
        (min (e.1 / 2) (min (e.2.1 / 2) (min (e.2.2 / 2) (1 / 2))))),
      lt_min (lt_min (by linarith) hε_si) (lt_min (div_pos hδ_V (mul_pos two_pos hC_V))
        (lt_min (half_pos hs_e) (lt_min (half_pos hi_e) (lt_min (half_pos hr_e) (by norm_num))))),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _
        _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))⟩
  let η : ℝ := η₁ * Real.exp (-(L_sys + 1) * K.h) / 2
  have hη : 0 < η := div_pos (mul_pos hη₁ (Real.exp_pos _)) two_pos
  refine ⟨η, hη, fun x hx hclose => ?_⟩
  -- Step 1: On `[0, K.h]`, `dist (x t) e < η₁`
  have hx_Kh : ∀ t ∈ Icc 0 K.h, dist (x t) e < η₁ :=
    endemic_Kh_gronwall p K f hf e he x hx L_f L_sys η₁ hL_f_nn hL_sys hη₁
      hη₁_s hη₁_i hη₁_1 hf_lip (le_max_left _ _) hclose
  -- Combine `[-K.h, K.h]` bound to get `lyapEndemic x K.h < δ_V`
  have h_bd_Kh : ∀ t ∈ Icc (-K.h) K.h, dist (x t) e < η₁ := by
    intro t ht
    by_cases ht0 : 0 ≤ t
    · exact hx_Kh t ⟨ht0, ht.2⟩
    · have h_lt : η < η₁ := by
        have hexp : Real.exp (-(L_sys + 1) * K.h) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [K.horizon_pos])
        dsimp [η]; nlinarith
      exact (hclose t ⟨ht.1, le_of_not_ge ht0⟩).trans h_lt
  have h_V_Kh : lyapEndemic p K f e x K.h < δ_V := by
    have h_dKh := h_bd_Kh K.h ⟨by linarith [K.horizon_pos], le_rfl⟩
    have h_s1 : |(x K.h).1 - e.1| < η₁ := by
      simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp h_dKh).1
    have h_i1 : |(x K.h).2.1 - e.2.1| < η₁ := by
      simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_dKh).2).1
    have h_r1 : |(x K.h).2.2 - e.2.2| < η₁ := by
      simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_dKh).2).2
    have h_gS : (∫ z in e.1..(x K.h).1, (1 - f (e.1, e.2.1) / f (z, e.2.1))) ≤ M_gS * η₁ :=
      (h_gS_le (x K.h).1 ⟨by linarith [abs_lt.mp h_s1, hη₁_s],
        by linarith [abs_lt.mp h_s1, hη₁_1]⟩).trans
        (mul_le_mul_of_nonneg_left h_s1.le (by linarith))
    have h_vi : e.2.1 * Φ ((x K.h).2.1 / e.2.1) ≤ 2 * η₁ := by
      have hz : 1 / 2 ≤ (x K.h).2.1 / e.2.1 := by
        rw [le_div_iff₀ hi_e]; linarith [abs_lt.mp h_i1, hη₁_i]
      have hΦ := h_Phi_le ((x K.h).2.1 / e.2.1) hz
      rw [show |(x K.h).2.1 / e.2.1 - 1| = |(x K.h).2.1 - e.2.1| / e.2.1 by
        rw [show (x K.h).2.1 / e.2.1 - 1 = ((x K.h).2.1 - e.2.1) / e.2.1 by field_simp [hi_e.ne'],
          abs_div, abs_of_pos hi_e]] at hΦ
      calc e.2.1 * Φ ((x K.h).2.1 / e.2.1)
          ≤ e.2.1 * (2 * (|(x K.h).2.1 - e.2.1| / e.2.1)) :=
            mul_le_mul_of_nonneg_left hΦ hi_e.le
        _ = 2 * |(x K.h).2.1 - e.2.1| := by field_simp [hi_e.ne']
        _ ≤ 2 * η₁ := mul_le_mul_of_nonneg_left h_i1.le two_pos.le
    have h_vr : (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x K.h).2.2 / e.2.2) ≤
        2 * (p.δ / (p.μ + p.δ)) * η₁ := by
      have hz : 1 / 2 ≤ (x K.h).2.2 / e.2.2 := by
        rw [le_div_iff₀ hr_e]; linarith [abs_lt.mp h_r1, hη₁_r]
      have hΦ := h_Phi_le ((x K.h).2.2 / e.2.2) hz
      rw [show |(x K.h).2.2 / e.2.2 - 1| = |(x K.h).2.2 - e.2.2| / e.2.2 by
        rw [show (x K.h).2.2 / e.2.2 - 1 = ((x K.h).2.2 - e.2.2) / e.2.2 by field_simp [hr_e.ne'],
          abs_div, abs_of_pos hr_e]] at hΦ
      have h_mul : e.2.2 * Φ ((x K.h).2.2 / e.2.2) ≤ 2 * |(x K.h).2.2 - e.2.2| := by
        calc e.2.2 * Φ ((x K.h).2.2 / e.2.2)
            ≤ e.2.2 * (2 * (|(x K.h).2.2 - e.2.2| / e.2.2)) :=
              mul_le_mul_of_nonneg_left hΦ hr_e.le
          _ = 2 * |(x K.h).2.2 - e.2.2| := by field_simp [hr_e.ne']
      have h_rel_nn : 0 ≤ p.δ / (p.μ + p.δ) := div_nonneg p.relapse_nonneg h_ex.le
      calc (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x K.h).2.2 / e.2.2)
          = (p.δ / (p.μ + p.δ)) * (e.2.2 * Φ ((x K.h).2.2 / e.2.2)) := by ring
        _ ≤ (p.δ / (p.μ + p.δ)) * (2 * |(x K.h).2.2 - e.2.2|) :=
            mul_le_mul_of_nonneg_left h_mul h_rel_nn
        _ ≤ (p.δ / (p.μ + p.δ)) * (2 * η₁) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_r1.le two_pos.le) h_rel_nn
        _ = 2 * (p.δ / (p.μ + p.δ)) * η₁ := by ring
    have h_vd : p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
        ∫ u in (K.h - τ)..K.h, Φ ((x u).2.1 / e.2.1) ≤
        (2 * p.β * f (e.1, e.2.1) * K.h / e.2.1) * η₁ := by
      have h_pt : ∀ τ ∈ Icc (0 : ℝ) K.h, K.density τ * ∫ u in (K.h - τ)..K.h, Φ ((x u).2.1 / e.2.1)
        ≤
          K.density τ * (2 * K.h * η₁ / e.2.1) := by
        intro τ hτ
        refine mul_le_mul_of_nonneg_left ?_ (K.nonneg τ hτ)
        have h_ic : ContinuousOn (fun u => Φ ((x u).2.1 / e.2.1)) (Icc (K.h - τ) K.h) := by
          refine Φ_continuousOn.comp (((continuous_fst.comp continuous_snd).continuousOn.comp
            (hx.1.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1, hτ.2, K.horizon_pos]))
            (mapsTo_univ _ _)).div_const _) fun u hu => ?_
          have h_du := h_bd_Kh u ⟨by linarith [hu.1, hτ.2, K.horizon_pos], hu.2⟩
          have h_iu : |(x u).2.1 - e.2.1| < η₁ := by
            simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_du).2).1
          exact div_pos (by linarith [abs_lt.mp h_iu, hη₁_i]) hi_e
        have h_mono := intervalIntegral.integral_mono_on (by linarith [hτ.1])
          (h_ic.intervalIntegrable_of_Icc (μ := volume) (by linarith [hτ.1]))
          (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) (by linarith [hτ.1]))
          fun u hu => by
            have h_du := h_bd_Kh u ⟨by linarith [hu.1, hτ.2, K.horizon_pos], hu.2⟩
            have h_iu : |(x u).2.1 - e.2.1| < η₁ := by
              simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_du).2).1
            have hz : 1 / 2 ≤ (x u).2.1 / e.2.1 := by
              rw [le_div_iff₀ hi_e]; linarith [abs_lt.mp h_iu, hη₁_i]
            have hΦ := h_Phi_le ((x u).2.1 / e.2.1) hz
            rw [show |(x u).2.1 / e.2.1 - 1| = |(x u).2.1 - e.2.1| / e.2.1 by
              rw [show (x u).2.1 / e.2.1 - 1 = ((x u).2.1 - e.2.1) / e.2.1 by
                field_simp [hi_e.ne'], abs_div, abs_of_pos hi_e]] at hΦ
            calc Φ ((x u).2.1 / e.2.1) ≤ 2 * (|(x u).2.1 - e.2.1| / e.2.1) := hΦ
              _ ≤ 2 * (η₁ / e.2.1) := mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right h_iu.le hi_e.le) two_pos.le
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h_mono
        calc ∫ u in (K.h - τ)..K.h, Φ ((x u).2.1 / e.2.1) ≤ τ * (2 * (η₁ / e.2.1)) := h_mono
          _ ≤ K.h * (2 * (η₁ / e.2.1)) := mul_le_mul_of_nonneg_right hτ.2
              (mul_nonneg two_pos.le (div_nonneg hη₁.le hi_e.le))
          _ = 2 * K.h * η₁ / e.2.1 := by ring
      have h_ic_l : ContinuousOn (fun τ => K.density τ * ∫ u in (K.h - τ)..K.h, Φ ((x u).2.1 /
        e.2.1))
          (Icc 0 K.h) := by
        have h_Φ_c : ContinuousOn (fun u => Φ ((x u).2.1 / e.2.1)) (Icc 0 K.h) := by
          refine Φ_continuousOn.comp (((continuous_fst.comp continuous_snd).continuousOn.comp
            (hx.1.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1, K.horizon_pos]))
            (mapsTo_univ _ _)).div_const _) fun u hu => ?_
          have h_du := h_bd_Kh u ⟨by linarith [hu.1, K.horizon_pos], hu.2⟩
          have h_iu : |(x u).2.1 - e.2.1| < η₁ := by
            simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_du).2).1
          exact div_pos (by linarith [abs_lt.mp h_iu, hη₁_i]) hi_e
        exact K.continuousOn.mul (continuousOn_delay_integral _ K.h K.horizon_pos.le h_Φ_c)
      have h_int_le := intervalIntegral.integral_mono_on K.horizon_pos.le
        (h_ic_l.intervalIntegrable_of_Icc (μ := volume) K.horizon_pos.le)
        ((K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume)
          K.horizon_pos.le : IntervalIntegrable (fun τ => K.density τ * (2 * K.h * η₁ / e.2.1))
            volume 0 K.h) h_pt
      rw [intervalIntegral.integral_mul_const, K.normalized, one_mul] at h_int_le
      have h_m := mul_le_mul_of_nonneg_left h_int_le (mul_nonneg p.transmission_pos.le hf_e.le)
      calc p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
            ∫ u in (K.h - τ)..K.h, Φ ((x u).2.1 / e.2.1)
          ≤ p.β * f (e.1, e.2.1) * (2 * K.h * η₁ / e.2.1) := h_m
        _ = (2 * p.β * f (e.1, e.2.1) * K.h / e.2.1) * η₁ := by ring
    dsimp [lyapEndemic]
    have h_sum_lt : C_V * η₁ < δ_V := by
      have : C_V * η₁ ≤ C_V * (δ_V / (2 * C_V)) := mul_le_mul_of_nonneg_left hη₁_δ hC_V.le
      rw [show C_V * (δ_V / (2 * C_V)) = δ_V / 2 by field_simp [hC_V.ne']] at this
      linarith
    have h_Kh_pos := positive_invariant p K f hf x hx.1 hx.2.1 K.h K.horizon_pos.le
    rw [gS_eq_integral f hf e hs_e hi_e h_Kh_pos.1]
    have h_cv_eq : C_V * η₁ = M_gS * η₁ + 2 * η₁ + 2 * (p.δ / (p.μ + p.δ)) * η₁ +
        (2 * p.β * f (e.1, e.2.1) * K.h / e.2.1) * η₁ + η₁ := by dsimp [C_V]; ring
    linarith [h_gS, h_vi, h_vr, h_vd, h_sum_lt, h_cv_eq, hη₁]
  -- Step 2: For all `t ≥ 0`, `|(x t).1 - e.1| < ε_si` and `|(x t).2.1 - e.2.1| < ε_si`
  have h_si_all : ∀ t ≥ 0, |(x t).1 - e.1| < ε_si ∧ |(x t).2.1 - e.2.1| < ε_si := by
    intro t ht
    by_cases ht_Kh : t ≤ K.h
    · have h_d := hx_Kh t ⟨ht, ht_Kh⟩
      have h1 : |(x t).1 - e.1| < η₁ := by
        simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp h_d).1
      have h2 : |(x t).2.1 - e.2.1| < η₁ := by
        simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_d).2).1
      have hη₁_εsi : η₁ ≤ ε_si := hη₁_si
      exact ⟨h1.trans_le hη₁_εsi, h2.trans_le hη₁_εsi⟩
    · push Not at ht_Kh
      have h_Vt := (lyapEndemic_antitone p K f hf e he x hx le_rfl ht_Kh.le).trans_lt h_V_Kh
      have hpi := positive_invariant p K f hf x hx.1 hx.2.1 t ht
      have ht_mem : t ∈ Icc (t - K.h) t := ⟨by linarith [K.horizon_pos], le_rfl⟩
      have h2_nn : 0 ≤ e.2.1 * Φ ((x t).2.1 / e.2.1) :=
        mul_nonneg hi_e.le (Φ_nonneg (div_pos hpi.2.1 hi_e))
      have h3_nn : 0 ≤ (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x t).2.2 / e.2.2) :=
        mul_nonneg (mul_nonneg (div_nonneg p.relapse_nonneg h_ex.le) hr_e.le)
          (Φ_nonneg (div_pos hpi.2.2.1 hr_e))
      have h4_nn : 0 ≤ p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
          ∫ u in (t - τ)..t, Φ ((x u).2.1 / e.2.1) := by
        refine mul_nonneg (mul_nonneg p.transmission_pos.le hf_e.le)
          (intervalIntegral.integral_nonneg K.horizon_pos.le fun τ hτ =>
            mul_nonneg (K.nonneg τ hτ) (intervalIntegral.integral_nonneg (by linarith [hτ.1])
              fun u hu => Φ_nonneg (div_pos (positive_invariant p K f hf x hx.1 hx.2.1 u
                (by linarith [ht_Kh, hu.1, hτ.2])).2.1 hi_e)))
      have h_gS_nn : 0 ≤ ∫ z in e.1..(x t).1, (1 - f (e.1, e.2.1) / f (z, e.2.1)) :=
        gS_nonneg f hf e hs_e hi_e hpi.1
      have h_s_lt : (∫ z in e.1..(x t).1, (1 - f (e.1, e.2.1) / f (z, e.2.1))) < δ_S := by
        dsimp [lyapEndemic] at h_Vt
        rw [gS_eq_integral f hf e hs_e hi_e hpi.1] at h_Vt
        exact lt_of_le_of_lt (by linarith) (h_Vt.trans_le (min_le_left _ _))
      have h_i_lt : Φ ((x t).2.1 / e.2.1) < δ_Φ := by
        have h_mul_lt : e.2.1 * Φ ((x t).2.1 / e.2.1) < e.2.1 * δ_Φ := by
          dsimp [lyapEndemic] at h_Vt
          rw [gS_eq_integral f hf e hs_e hi_e hpi.1] at h_Vt
          exact lt_of_le_of_lt (by linarith) (h_Vt.trans_le (min_le_right _ _))
        exact lt_of_mul_lt_mul_left h_mul_lt hi_e.le
      refine ⟨hδ_S_spec (x t).1 hpi.1 h_s_lt, ?_⟩
      have h_div := hδ_Φ_spec ((x t).2.1 / e.2.1) (div_pos hpi.2.1 hi_e) h_i_lt
      rw [show (x t).2.1 / e.2.1 - 1 = ((x t).2.1 - e.2.1) / e.2.1 by field_simp [hi_e.ne'],
        abs_div, abs_of_pos hi_e, div_lt_div_iff_of_pos_right hi_e] at h_div
      exact h_div
  -- Step 3: Bound `|(x t).2.2 - e.2.2| < ε` via `linear_damping_abs`
  intro t ht
  have h_si_t := h_si_all t ht
  have hε_si_half : ε_si ≤ ε / 2 := min_le_left _ _
  have h_r_lt : |(x t).2.2 - e.2.2| < ε := by
    let y : ℝ → ℝ := fun u => (x u).2.2 - e.2.2
    have hy_cont : ContinuousOn y (Icc 0 t) :=
      ((continuous_snd.comp continuous_snd).continuousOn.comp
        (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr
          K.horizon_pos.le))))
        (mapsTo_univ _ _)).sub continuousOn_const
    have hb_cont : ContinuousOn (fun u => p.γ * ((x u).2.1 - e.2.1)) (Icc 0 t) :=
      continuousOn_const.mul (((continuous_fst.comp continuous_snd).continuousOn.comp
        (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr
          K.horizon_pos.le))))
        (mapsTo_univ _ _)).sub continuousOn_const)
    have hy_deriv : ∀ u ∈ Icc 0 t,
        HasDerivWithinAt y (p.γ * ((x u).2.1 - e.2.1) - (p.μ + p.δ) * y u) (Icc 0 t) u := by
      intro u hu
      have h_dx : HasDerivWithinAt x (field p (x u) (flow p K f x u)) (Icc 0 t) u :=
        (hx.1.2 u hu.1).mono Icc_subset_Ici_self
      have h_dr := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u h_dx).sub_const
        e.2.2
      have h_e3 : p.γ * e.2.1 = (p.μ + p.δ) * e.2.2 := by
        have := congrArg (fun z : State => z.2.2) he.1; dsimp [field] at this; linarith
      refine h_dr.congr_deriv ?_
      dsimp [y, field]; linarith
    have h_damp := linear_damping_abs h_ex (mul_nonneg p.recovery_pos.le hε_si.le) ht hy_cont
      hb_cont hy_deriv fun u hu => by
        rw [abs_mul, abs_of_pos p.recovery_pos]
        exact mul_le_mul_of_nonneg_left (h_si_all u hu.1).2.le p.recovery_pos.le
    have h_r0 : |y 0| < ε / 4 := by
      have h_d0 := hclose 0 ⟨by linarith [K.horizon_pos], le_rfl⟩
      have h_dr0 : |(x 0).2.2 - e.2.2| < η := by
        simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_d0).2).2
      have hη_lt : η < η₁ := by
        have hexp : Real.exp (-(L_sys + 1) * K.h) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [K.horizon_pos])
        dsimp [η]; nlinarith
      exact h_dr0.trans (hη_lt.trans_le hη₁_ε)
    have h_exp_le : |y 0| * Real.exp (-(p.μ + p.δ) * t) ≤ |y 0| :=
      mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [h_ex, ht]))
    have h_εsi_εi : ε_si ≤ ε_i := (min_le_right _ _).trans (min_le_left _ _)
    have h_εi_b : ε_i ≤ (p.μ + p.δ) * ε / (4 * p.γ) := min_le_right _ _
    have h_b2 : p.γ * ε_si / (p.μ + p.δ) ≤ ε / 4 := by
      rw [div_le_iff₀ h_ex]
      calc p.γ * ε_si ≤ p.γ * ((p.μ + p.δ) * ε / (4 * p.γ)) :=
            mul_le_mul_of_nonneg_left (h_εsi_εi.trans h_εi_b) p.recovery_pos.le
        _ = ε / 4 * (p.μ + p.δ) := by field_simp [p.recovery_pos.ne']
    have h_mul_le : p.γ * ε_si / (p.μ + p.δ) * (1 - Real.exp (-(p.μ + p.δ) * t)) ≤
        p.γ * ε_si / (p.μ + p.δ) :=
      mul_le_of_le_one_right (div_nonneg (mul_nonneg p.recovery_pos.le hε_si.le) h_ex.le)
        (by linarith [Real.exp_pos (-(p.μ + p.δ) * t)])
    rw [sub_zero] at h_damp
    dsimp [y] at h_damp h_exp_le h_r0
    linarith
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (by linarith [h_si_t.1, hε_si_half, hε])
    (max_lt (by linarith [h_si_t.2, hε_si_half, hε]) h_r_lt)

private lemma endemic_omega_limit_V_zero (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) (e : State) (he : IsEndemic p f e) (V_inf : ℝ)
    (y : ℝ → State)
    (hy_cont : ContinuousOn y (Icc (-K.h) (2 * K.h + 1)))
    (hy_pos : ∀ t ∈ Icc (-K.h) (2 * K.h + 1), 0 < (y t).1 ∧ 0 < (y t).2.1 ∧ 0 < (y t).2.2)
    (hy_deriv : ∀ t ∈ Icc 0 (2 * K.h + 1),
      HasDerivWithinAt y (field p (y t) (flow p K f y t)) (Icc 0 (2 * K.h + 1)) t)
    (hy_V : ∀ t ∈ Icc 0 (2 * K.h + 1), lyapEndemic p K f e y t = V_inf) :
    V_inf = 0 := by
  by_contra hV_ne
  have hs_e : 0 < e.1 := he.2.1
  have hi_e : 0 < e.2.1 := he.2.2.1
  have hr_e : 0 < e.2.2 := he.2.2.2
  have hf_e : 0 < f (e.1, e.2.1) := f_pos_of_pos hf hs_e hi_e
  have h_ex : 0 < p.μ + p.δ := add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg
  have h_diff_y := lyapEndemic_diff p K f hf e he y le_rfl (by linarith [K.horizon_pos])
    hy_cont hy_pos hy_deriv
  have h_lhs_0 : lyapEndemic p K f e y (2 * K.h + 1) - lyapEndemic p K f e y 0 = 0 := by
    rw [hy_V (2 * K.h + 1) ⟨by linarith [K.horizon_pos], le_rfl⟩,
      hy_V 0 ⟨le_rfl, by linarith [K.horizon_pos]⟩, sub_self]
  rw [h_lhs_0] at h_diff_y
  let G : ℝ → ℝ := fun u =>
    p.μ * (e.1 - (y u).1) * (1 - f (e.1, e.2.1) / f ((y u).1, e.2.1)) +
      p.δ * e.2.2 *
        (2 - (e.2.1 * (y u).2.2) / ((y u).2.1 * e.2.2) -
          ((y u).2.1 * e.2.2) / (e.2.1 * (y u).2.2)) +
      p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
        (-Φ (f (e.1, e.2.1) / f ((y u).1, e.2.1)) -
          Φ ((e.2.1 / (y u).2.1) * (f ((y u).1, (y (u - τ)).2.1) / f (e.1, e.2.1))) +
          (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1) - (y (u - τ)).2.1 / e.2.1 +
            Real.log (((y (u - τ)).2.1 / e.2.1) /
              (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1)))))
  have hG_np : ∀ u ∈ Icc 0 (2 * K.h + 1), G u ≤ 0 := by
    intro u hu
    have hu_pos := hy_pos u ⟨by linarith [hu.1, K.horizon_pos], hu.2⟩
    have hi_del_cont : ContinuousOn (fun τ => (y (u - τ)).2.1) (Icc 0 K.h) :=
      (continuous_fst.comp continuous_snd).continuousOn.comp
        (hy_cont.comp (continuousOn_const.sub continuousOn_id)
          fun τ hτ => ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩)
        (mapsTo_univ _ _)
    exact lyapEndemic_integrand_nonpos p K f hf e he (y u).1 (y u).2.1 (y u).2.2
      hu_pos.1 hu_pos.2.1 hu_pos.2.2 (fun τ => (y (u - τ)).2.1)
      (fun τ hτ => (hy_pos (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2.1)
      hi_del_cont
  have hG_cont : ContinuousOn G (Icc 0 (2 * K.h + 1)) := by
    have hy_c : ContinuousOn y (Icc 0 (2 * K.h + 1)) :=
      hy_cont.mono (Icc_subset_Icc_left (by linarith [K.horizon_pos]))
    have hy_s_c : ContinuousOn (fun u => (y u).1) (Icc 0 (2 * K.h + 1)) :=
      continuous_fst.continuousOn.comp hy_c (mapsTo_univ _ _)
    have hy_i_c : ContinuousOn (fun u => (y u).2.1) (Icc 0 (2 * K.h + 1)) :=
      (continuous_fst.comp continuous_snd).continuousOn.comp hy_c (mapsTo_univ _ _)
    have hy_r_c : ContinuousOn (fun u => (y u).2.2) (Icc 0 (2 * K.h + 1)) :=
      (continuous_snd.comp continuous_snd).continuousOn.comp hy_c (mapsTo_univ _ _)
    have hf_su_c : ContinuousOn (fun u => f ((y u).1, e.2.1)) (Icc 0 (2 * K.h + 1)) :=
      hf.continuousOn.comp (hy_s_c.prodMk continuousOn_const)
        fun u hu => ⟨(hy_pos u ⟨by linarith [hu.1, K.horizon_pos], hu.2⟩).1.le, hi_e.le⟩
    have h_t1 : ContinuousOn (fun u => p.μ * (e.1 - (y u).1) *
        (1 - f (e.1, e.2.1) / f ((y u).1, e.2.1))) (Icc 0 (2 * K.h + 1)) :=
      (continuousOn_const.mul (continuousOn_const.sub hy_s_c)).mul
        (continuousOn_const.sub (continuousOn_const.div hf_su_c fun u hu =>
          (f_pos_of_pos hf (hy_pos u ⟨by linarith [hu.1, K.horizon_pos], hu.2⟩).1 hi_e).ne'))
    have h_t2 : ContinuousOn (fun u => p.δ * e.2.2 *
        (2 - (e.2.1 * (y u).2.2) / ((y u).2.1 * e.2.2) -
          ((y u).2.1 * e.2.2) / (e.2.1 * (y u).2.2))) (Icc 0 (2 * K.h + 1)) := by
      refine continuousOn_const.mul ((continuousOn_const.sub ?_).sub ?_)
      · exact (continuousOn_const.mul hy_r_c).div (hy_i_c.mul continuousOn_const)
          fun u hu => (mul_pos (hy_pos u ⟨by linarith [hu.1, K.horizon_pos], hu.2⟩).2.1 hr_e).ne'
      · exact (hy_i_c.mul continuousOn_const).div (continuousOn_const.mul hy_r_c)
          fun u hu => (mul_pos hi_e (hy_pos u ⟨by linarith [hu.1, K.horizon_pos], hu.2⟩).2.2).ne'
    have h_t3 : ContinuousOn (fun u => p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
        (-Φ (f (e.1, e.2.1) / f ((y u).1, e.2.1)) -
          Φ ((e.2.1 / (y u).2.1) * (f ((y u).1, (y (u - τ)).2.1) / f (e.1, e.2.1))) +
          (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1) - (y (u - τ)).2.1 / e.2.1 +
            Real.log (((y (u - τ)).2.1 / e.2.1) /
              (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1)))))) (Icc 0 (2 * K.h + 1)) := by
      refine continuousOn_const.mul ?_
      let H : ℝ × ℝ → ℝ := fun q => K.density q.2 *
        (-Φ (f (e.1, e.2.1) / f ((y q.1).1, e.2.1)) -
          Φ ((e.2.1 / (y q.1).2.1) * (f ((y q.1).1, (y (q.1 - q.2)).2.1) / f (e.1, e.2.1))) +
          (f ((y q.1).1, (y (q.1 - q.2)).2.1) / f ((y q.1).1, e.2.1) -
            (y (q.1 - q.2)).2.1 / e.2.1 +
            Real.log (((y (q.1 - q.2)).2.1 / e.2.1) /
              (f ((y q.1).1, (y (q.1 - q.2)).2.1) / f ((y q.1).1, e.2.1)))))
      have hH_cont : ContinuousOn H (Icc 0 (2 * K.h + 1) ×ˢ Icc 0 K.h) := by
        have hq1_s : ContinuousOn (fun q : ℝ × ℝ => (y q.1).1) (Icc 0 (2 * K.h + 1) ×ˢ Icc 0 K.h) :=
          hy_s_c.comp continuous_fst.continuousOn (fun q hq => hq.1)
        have hq1_i : ContinuousOn (fun q : ℝ × ℝ => (y q.1).2.1) (Icc 0 (2 * K.h + 1) ×ˢ Icc 0 K.h)
          :=
          hy_i_c.comp continuous_fst.continuousOn (fun q hq => hq.1)
        have hq_del_i : ContinuousOn (fun q : ℝ × ℝ => (y (q.1 - q.2)).2.1)
            (Icc 0 (2 * K.h + 1) ×ˢ Icc 0 K.h) :=
          (continuous_fst.comp continuous_snd).continuousOn.comp
            (hy_cont.comp (continuous_fst.sub continuous_snd).continuousOn
              fun q hq => ⟨by linarith [hq.1.1, hq.2.2], by linarith [hq.1.2, hq.2.1]⟩)
            (mapsTo_univ _ _)
        have hq_fsu : ContinuousOn (fun q : ℝ × ℝ => f ((y q.1).1, e.2.1))
            (Icc 0 (2 * K.h + 1) ×ˢ Icc 0 K.h) :=
          hf_su_c.comp continuous_fst.continuousOn (fun q hq => hq.1)
        have hq_fsτ : ContinuousOn (fun q : ℝ × ℝ => f ((y q.1).1, (y (q.1 - q.2)).2.1))
            (Icc 0 (2 * K.h + 1) ×ˢ Icc 0 K.h) :=
          hf.continuousOn.comp (hq1_s.prodMk hq_del_i) fun q hq =>
            ⟨(hy_pos q.1 ⟨by linarith [hq.1.1, K.horizon_pos], hq.1.2⟩).1.le,
              (hy_pos (q.1 - q.2) ⟨by linarith [hq.1.1, hq.2.2], by linarith [hq.1.2,
                hq.2.1]⟩).2.1.le⟩
        have hΦ1 : ContinuousOn (fun q : ℝ × ℝ => Φ (f (e.1, e.2.1) / f ((y q.1).1, e.2.1)))
            (Icc 0 (2 * K.h + 1) ×ˢ Icc 0 K.h) :=
          Φ_continuousOn.comp (continuousOn_const.div hq_fsu fun q hq =>
            (f_pos_of_pos hf (hy_pos q.1 ⟨by linarith [hq.1.1, K.horizon_pos], hq.1.2⟩).1 hi_e).ne')
            fun q hq => div_pos hf_e (f_pos_of_pos hf
              (hy_pos q.1 ⟨by linarith [hq.1.1, K.horizon_pos], hq.1.2⟩).1 hi_e)
        have hΦ2 : ContinuousOn (fun q : ℝ × ℝ =>
            Φ ((e.2.1 / (y q.1).2.1) * (f ((y q.1).1, (y (q.1 - q.2)).2.1) / f (e.1, e.2.1))))
            (Icc 0 (2 * K.h + 1) ×ˢ Icc 0 K.h) :=
          Φ_continuousOn.comp ((continuousOn_const.div hq1_i fun q hq =>
            (hy_pos q.1 ⟨by linarith [hq.1.1, K.horizon_pos], hq.1.2⟩).2.1.ne').mul
            (hq_fsτ.div_const _)) fun q hq =>
            mul_pos (div_pos hi_e (hy_pos q.1 ⟨by linarith [hq.1.1, K.horizon_pos], hq.1.2⟩).2.1)
              (div_pos (f_pos_of_pos hf (hy_pos q.1 ⟨by linarith [hq.1.1, K.horizon_pos], hq.1.2⟩).1
                (hy_pos (q.1 - q.2) ⟨by linarith [hq.1.1, hq.2.2],
                  by linarith [hq.1.2, hq.2.1]⟩).2.1) hf_e)
        have hlog : ContinuousOn (fun q : ℝ × ℝ =>
            Real.log (((y (q.1 - q.2)).2.1 / e.2.1) /
              (f ((y q.1).1, (y (q.1 - q.2)).2.1) / f ((y q.1).1, e.2.1))))
            (Icc 0 (2 * K.h + 1) ×ˢ Icc 0 K.h) := by
          refine Real.continuousOn_log.comp ((hq_del_i.div_const _).div (hq_fsτ.div hq_fsu fun q hq
            =>
            (f_pos_of_pos hf (hy_pos q.1 ⟨by linarith [hq.1.1, K.horizon_pos], hq.1.2⟩).1 hi_e).ne')
            fun q hq => ?_) fun q hq => ?_
          · exact (div_pos (f_pos_of_pos hf (hy_pos q.1 ⟨by linarith [hq.1.1, K.horizon_pos],
            hq.1.2⟩).1
              (hy_pos (q.1 - q.2) ⟨by linarith [hq.1.1, hq.2.2], by linarith [hq.1.2, hq.2.1]⟩).2.1)
              (f_pos_of_pos hf (hy_pos q.1 ⟨by linarith [hq.1.1, K.horizon_pos], hq.1.2⟩).1
                hi_e)).ne'
          · exact (div_pos (div_pos (hy_pos (q.1 - q.2)
              ⟨by linarith [hq.1.1, hq.2.2], by linarith [hq.1.2, hq.2.1]⟩).2.1 hi_e)
              (div_pos (f_pos_of_pos hf (hy_pos q.1 ⟨by linarith [hq.1.1, K.horizon_pos], hq.1.2⟩).1
                (hy_pos (q.1 - q.2) ⟨by linarith [hq.1.1, hq.2.2], by linarith [hq.1.2,
                  hq.2.1]⟩).2.1)
                (f_pos_of_pos hf (hy_pos q.1 ⟨by linarith [hq.1.1, K.horizon_pos], hq.1.2⟩).1
                  hi_e))).ne'
        refine (K.continuousOn.comp continuous_snd.continuousOn
          (fun q (hq : q ∈ Icc 0 (2 * K.h + 1) ×ˢ Icc 0 K.h) => hq.2)).mul ?_
        exact ((hΦ1.neg.sub hΦ2).add (((hq_fsτ.div hq_fsu fun q hq =>
          (f_pos_of_pos hf (hy_pos q.1 ⟨by linarith [hq.1.1, K.horizon_pos], hq.1.2⟩).1
            hi_e).ne').sub
          (hq_del_i.div_const _)).add hlog))
      have hH_uc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH_cont
      rw [Metric.continuousOn_iff]
      intro u hu ε hε
      rw [Metric.uniformContinuousOn_iff] at hH_uc
      obtain ⟨δ, hδ_pos, hδ⟩ := hH_uc (ε / (2 * K.h)) (div_pos hε (mul_pos two_pos K.horizon_pos))
      refine ⟨δ, hδ_pos, fun v hv hvu => ?_⟩
      have h_int_w : ∀ w ∈ Icc 0 (2 * K.h + 1), IntervalIntegrable (fun τ => H (w, τ)) volume 0 K.h
        :=
        fun w hw => (hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun τ hτ => ⟨hw, hτ⟩).intervalIntegrable_of_Icc (μ := volume) K.horizon_pos.le
      rw [Real.dist_eq, show (∫ τ in (0 : ℝ)..K.h, H (v, τ)) - (∫ τ in (0 : ℝ)..K.h, H (u, τ)) =
          ∫ τ in (0 : ℝ)..K.h, H (v, τ) - H (u, τ) from
        (intervalIntegral.integral_sub (h_int_w v hv) (h_int_w u hu)).symm]
      have h_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun τ => H (v, τ) - H (u, τ)) (a := (0 : ℝ)) (b := K.h) (C := ε / (2 * K.h))
        fun τ hτ => by
          rw [uIoc_of_le K.horizon_pos.le] at hτ
          have hτ' : τ ∈ Icc 0 K.h := ⟨hτ.1.le, hτ.2⟩
          have hd_prod : dist (v, τ) (u, τ) < δ := by
            rw [Prod.dist_eq, max_lt_iff]; exact ⟨hvu, by simpa using hδ_pos⟩
          simpa [Real.dist_eq] using (hδ (v, τ) ⟨hv, hτ'⟩ (u, τ) ⟨hu, hτ'⟩ hd_prod).le
      rw [Real.norm_eq_abs] at h_le
      calc |∫ τ in (0 : ℝ)..K.h, H (v, τ) - H (u, τ)|
          ≤ ε / (2 * K.h) * |K.h - 0| := h_le
        _ = ε / 2 := by rw [sub_zero, abs_of_pos K.horizon_pos]; field_simp [K.horizon_pos.ne']
        _ < ε := half_lt_self hε
    exact (h_t1.add h_t2).add h_t3
  have hG_zero : ∀ u ∈ Icc 0 (2 * K.h + 1), G u = 0 := by
    intro u hu
    by_contra h_ne
    have hG_neg : G u < 0 := lt_of_le_of_ne (hG_np u hu) h_ne
    have h_cont_u := hG_cont u hu
    rw [Metric.continuousWithinAt_iff] at h_cont_u
    obtain ⟨δ, hδ, hδ_spec⟩ := h_cont_u (-G u / 2) (by linarith)
    let a := max 0 (u - δ / 2)
    let b := min (2 * K.h + 1) (u + δ / 2)
    have hab : a < b := by
      dsimp [a, b]
      exact lt_min (max_lt (by linarith [K.horizon_pos]) (by linarith [hu.2, hδ]))
        (max_lt (by linarith [hu.1, hδ]) (by linarith [hδ]))
    have h_int_ab : ∫ v in a..b, G v < 0 := by
      have h_le_c : ∫ v in a..b, G v ≤ ∫ _ in a..b, (G u / 2) := by
        refine intervalIntegral.integral_mono_on hab.le
          ((hG_cont.mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _
            _))).intervalIntegrable_of_Icc
            (μ := volume) hab.le)
          (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hab.le) fun v hv => ?_
        have hv_icc : v ∈ Icc 0 (2 * K.h + 1) :=
          ⟨(le_max_left _ _).trans hv.1, hv.2.trans (min_le_left _ _)⟩
        have h_dv := hδ_spec hv_icc (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hv.1, hv.2, le_max_right 0 (u - δ / 2),
            min_le_right (2 * K.h + 1) (u + δ / 2)])
        linarith [abs_lt.mp h_dv]
      rw [intervalIntegral.integral_const, smul_eq_mul] at h_le_c
      nlinarith
    have h_int_0a : ∫ v in (0 : ℝ)..a, G v ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg (le_max_left _ _) fun v hv =>
        neg_nonneg.mpr (hG_np v ⟨hv.1, hv.2.trans ((min_le_left _ _).trans' hab.le)⟩)
    have h_int_b1 : ∫ v in b..(2 * K.h + 1), G v ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg (min_le_left _ _) fun v hv =>
        neg_nonneg.mpr (hG_np v ⟨(le_max_left _ _).trans (hab.le.trans hv.1), hv.2⟩)
    have h_split1 := intervalIntegral.integral_add_adjacent_intervals
      ((hG_cont.mono (Icc_subset_Icc_right (hab.le.trans (min_le_left _
        _)))).intervalIntegrable_of_Icc
        (μ := volume) (le_max_left _ _))
      ((hG_cont.mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))).intervalIntegrable_of_Icc
        (μ := volume) hab.le)
    have h_split2 := intervalIntegral.integral_add_adjacent_intervals
      ((hG_cont.mono (Icc_subset_Icc_right (min_le_left _ _))).intervalIntegrable_of_Icc
        (μ := volume) ((le_max_left _ _).trans hab.le))
      ((hG_cont.mono (Icc_subset_Icc_left ((le_max_left _ _).trans
        hab.le))).intervalIntegrable_of_Icc
        (μ := volume) (min_le_left _ _))
    have h_G_int0 : ∫ u in (0 : ℝ)..(2 * K.h + 1), G u = 0 := h_diff_y.symm
    linarith
  have h2_np : ∀ u ∈ Icc 0 (2 * K.h + 1), p.δ * e.2.2 *
      (2 - (e.2.1 * (y u).2.2) / ((y u).2.1 * e.2.2) -
        ((y u).2.1 * e.2.2) / (e.2.1 * (y u).2.2)) ≤ 0 := by
    intro u hu
    have hu_pos := hy_pos u ⟨by linarith [hu.1, K.horizon_pos], hu.2⟩
    let z := (e.2.1 * (y u).2.2) / ((y u).2.1 * e.2.2)
    have hz : 0 < z := div_pos (mul_pos hi_e hu_pos.2.2) (mul_pos hu_pos.2.1 hr_e)
    have h_amgm : 2 - z - z⁻¹ ≤ 0 := by
      have h_eq : 2 - z - z⁻¹ = -((z - 1) ^ 2 / z) := by field_simp [hz.ne']; ring
      rw [h_eq, neg_nonpos]; exact div_nonneg (sq_nonneg _) hz.le
    have h_inv : z⁻¹ = ((y u).2.1 * e.2.2) / (e.2.1 * (y u).2.2) := by simp [z]
    rw [← h_inv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.relapse_nonneg hr_e.le) h_amgm
  have h3_np : ∀ u ∈ Icc 0 (2 * K.h + 1), p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
      (-Φ (f (e.1, e.2.1) / f ((y u).1, e.2.1)) -
        Φ ((e.2.1 / (y u).2.1) * (f ((y u).1, (y (u - τ)).2.1) / f (e.1, e.2.1))) +
        (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1) - (y (u - τ)).2.1 / e.2.1 +
          Real.log (((y (u - τ)).2.1 / e.2.1) /
            (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1))))) ≤ 0 := by
    intro u hu
    have hu_pos := hy_pos u ⟨by linarith [hu.1, K.horizon_pos], hu.2⟩
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.transmission_pos.le hf_e.le) ?_
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg K.horizon_pos.le fun τ hτ => ?_
    rw [neg_nonneg]
    refine mul_nonpos_of_nonneg_of_nonpos (K.nonneg τ hτ) ?_
    have hi_τ := (hy_pos (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2.1
    exact endemic_term3_pt_nonpos f hf e hs_e hi_e (y u).1 (y u).2.1 (y (u - τ)).2.1
      hu_pos.1 hu_pos.2.1 hi_τ
  have hy_s_eq : ∀ u ∈ Icc 0 (2 * K.h + 1), (y u).1 = e.1 := by
    intro u hu
    have hG0 := hG_zero u hu
    have hu_pos := hy_pos u ⟨by linarith [hu.1, K.horizon_pos], hu.2⟩
    have h1_np : p.μ * (e.1 - (y u).1) * (1 - f (e.1, e.2.1) / f ((y u).1, e.2.1)) ≤ 0 := by
      have hf_su := f_pos_of_pos hf hu_pos.1 hi_e
      rcases le_total e.1 (y u).1 with hle | hge
      · have h_f := (hf.susceptible e.2.1 hi_e).monotoneOn hs_e.le hu_pos.1.le hle
        have h_f1 : 0 ≤ 1 - f (e.1, e.2.1) / f ((y u).1, e.2.1) := by
          rw [sub_nonneg, div_le_one hf_su]; exact h_f
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos p.death_pos.le
          (by linarith)) h_f1
      · have h_f := (hf.susceptible e.2.1 hi_e).monotoneOn hu_pos.1.le hs_e.le hge
        have h_f1 : 1 - f (e.1, e.2.1) / f ((y u).1, e.2.1) ≤ 0 := by
          rw [sub_nonpos, one_le_div hf_su]; exact h_f
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.death_pos.le (by linarith)) h_f1
    have h1_0 : p.μ * (e.1 - (y u).1) * (1 - f (e.1, e.2.1) / f ((y u).1, e.2.1)) = 0 := by
      have := h2_np u hu; have := h3_np u hu; dsimp [G] at hG0; linarith
    by_contra h_ne
    rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
    · have h_f := (hf.susceptible e.2.1 hi_e) hu_pos.1.le hs_e.le h_lt
      have hf_su := f_pos_of_pos hf hu_pos.1 hi_e
      have h_neg : 1 - f (e.1, e.2.1) / f ((y u).1, e.2.1) < 0 := by
        rw [sub_lt_zero, one_lt_div hf_su]; exact h_f
      have h_pos : 0 < p.μ * (e.1 - (y u).1) := mul_pos p.death_pos (by linarith)
      have := mul_neg_of_pos_of_neg h_pos h_neg
      linarith
    · have h_f := (hf.susceptible e.2.1 hi_e) hs_e.le hu_pos.1.le h_gt
      have hf_su := f_pos_of_pos hf hu_pos.1 hi_e
      have h_pos : 0 < 1 - f (e.1, e.2.1) / f ((y u).1, e.2.1) := by
        rw [sub_pos, div_lt_one hf_su]; exact h_f
      have h_neg : p.μ * (e.1 - (y u).1) < 0 := mul_neg_of_pos_of_neg p.death_pos (by linarith)
      have := mul_neg_of_neg_of_pos h_neg h_pos
      linarith
  have hy_fl_eq : ∀ u ∈ Icc 0 (2 * K.h + 1), flow p K f y u = p.β * f (e.1, e.2.1) := by
    have h_open : ∀ u ∈ Ioo 0 (2 * K.h + 1), flow p K f y u = p.β * f (e.1, e.2.1) := by
      intro u hu
      have h_const_d : HasDerivWithinAt (fun v => (y v).1) 0 (Icc 0 (2 * K.h + 1)) u :=
        (hasDerivWithinAt_const u (Icc 0 (2 * K.h + 1)) e.1).congr
          (fun v hv => hy_s_eq v hv) (hy_s_eq u ⟨hu.1.le, hu.2.le⟩)
      have h_y_d : HasDerivWithinAt (fun v => (y v).1) (field p (y u) (flow p K f y u)).1
          (Icc 0 (2 * K.h + 1)) u :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt u
          (hy_deriv u ⟨hu.1.le, hu.2.le⟩)
      have h_eq0 : (field p (y u) (flow p K f y u)).1 = 0 := by
        have h_u := uniqueDiffOn_Icc (by linarith [K.horizon_pos]) u ⟨hu.1.le, hu.2.le⟩
        rw [← h_y_d.derivWithin h_u, h_const_d.derivWithin h_u]
      have h_e1 : p.Λ = p.μ * e.1 + p.β * f (e.1, e.2.1) := by
        have := congrArg Prod.fst he.1; dsimp [field] at this; linarith
      dsimp [field] at h_eq0
      rw [hy_s_eq u ⟨hu.1.le, hu.2.le⟩, h_e1] at h_eq0
      linarith
    intro u hu
    have h_fl_c := flow_continuousOn_Icc p K f hf y le_rfl (by linarith [K.horizon_pos]) hy_cont
      fun w hw => ⟨(hy_pos w hw).1.le, (hy_pos w hw).2.1.le⟩
    have h_lim_c : Tendsto (fun v => flow p K f y v) (𝓝[Ioo 0 (2 * K.h + 1)] u)
        (𝓝 (flow p K f y u)) :=
      (h_fl_c u hu).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have h_lim_const : Tendsto (fun v => flow p K f y v) (𝓝[Ioo 0 (2 * K.h + 1)] u)
        (𝓝 (p.β * f (e.1, e.2.1))) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun v hv => (h_open v hv).symm)
    have : NeBot (𝓝[Ioo 0 (2 * K.h + 1)] u) := by
      rcases eq_or_lt_of_le hu.1 with rfl | hu1
      · exact mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo (by linarith [K.horizon_pos] :
          (0 : ℝ) ≠ 2 * K.h + 1) |>.symm ▸ ⟨le_rfl, by linarith [K.horizon_pos]⟩)
      · rcases eq_or_lt_of_le hu.2 with rfl | hu2
        · exact mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo (by linarith [K.horizon_pos] :
            (0 : ℝ) ≠ 2 * K.h + 1) |>.symm ▸ ⟨by linarith [K.horizon_pos], le_rfl⟩)
        · exact mem_closure_iff_nhdsWithin_neBot.mp (subset_closure ⟨hu1, hu2⟩)
    exact tendsto_nhds_unique h_lim_c h_lim_const
  have hy_i_eq : ∀ u ∈ Icc 0 (2 * K.h + 1), (y u).2.1 = e.2.1 := by
    intro u hu
    have hG0 := hG_zero u hu
    have hu_pos := hy_pos u ⟨by linarith [hu.1, K.horizon_pos], hu.2⟩
    have h_int_0 : ∫ τ in (0 : ℝ)..K.h, K.density τ *
        (-Φ (f (e.1, e.2.1) / f ((y u).1, e.2.1)) -
          Φ ((e.2.1 / (y u).2.1) * (f ((y u).1, (y (u - τ)).2.1) / f (e.1, e.2.1))) +
          (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1) - (y (u - τ)).2.1 / e.2.1 +
            Real.log (((y (u - τ)).2.1 / e.2.1) /
              (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1))))) = 0 := by
      have h_s_u := hy_s_eq u hu
      have h2 := h2_np u hu
      have h3_u := h3_np u hu
      dsimp [G] at hG0
      rw [h_s_u, sub_self, mul_zero, zero_mul, zero_add] at hG0
      rw [h_s_u] at h3_u
      have h_p3 : p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
          (-Φ (f (e.1, e.2.1) / f (e.1, e.2.1)) -
            Φ ((e.2.1 / (y u).2.1) * (f (e.1, (y (u - τ)).2.1) / f (e.1, e.2.1))) +
            (f (e.1, (y (u - τ)).2.1) / f (e.1, e.2.1) - (y (u - τ)).2.1 / e.2.1 +
              Real.log (((y (u - τ)).2.1 / e.2.1) /
                (f (e.1, (y (u - τ)).2.1) / f (e.1, e.2.1))))) = 0 := by linarith
      have h_int_e : ∫ τ in (0 : ℝ)..K.h, K.density τ *
          (-Φ (f (e.1, e.2.1) / f (e.1, e.2.1)) -
            Φ ((e.2.1 / (y u).2.1) * (f (e.1, (y (u - τ)).2.1) / f (e.1, e.2.1))) +
            (f (e.1, (y (u - τ)).2.1) / f (e.1, e.2.1) - (y (u - τ)).2.1 / e.2.1 +
              Real.log (((y (u - τ)).2.1 / e.2.1) /
                (f (e.1, (y (u - τ)).2.1) / f (e.1, e.2.1))))) = 0 :=
        (mul_eq_zero.mp h_p3).resolve_left (mul_pos p.transmission_pos hf_e).ne'
      simpa [← h_s_u] using h_int_e
    let R : ℝ → ℝ := fun τ => K.density τ *
      (-Φ (f (e.1, e.2.1) / f ((y u).1, e.2.1)) -
        Φ ((e.2.1 / (y u).2.1) * (f ((y u).1, (y (u - τ)).2.1) / f (e.1, e.2.1))) +
        (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1) - (y (u - τ)).2.1 / e.2.1 +
          Real.log (((y (u - τ)).2.1 / e.2.1) /
            (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1)))))
    have hR_cont : ContinuousOn R (Icc 0 K.h) := by
      have hy_del : ContinuousOn (fun τ => (y (u - τ)).2.1) (Icc 0 K.h) :=
        (continuous_fst.comp continuous_snd).continuousOn.comp
          (hy_cont.comp (continuousOn_const.sub continuousOn_id)
            fun τ hτ => ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩)
          (mapsTo_univ _ _)
      have hf_c : ContinuousOn (fun τ => f ((y u).1, (y (u - τ)).2.1)) (Icc 0 K.h) :=
        hf.continuousOn.comp (continuousOn_const.prodMk hy_del) fun τ hτ =>
          ⟨hu_pos.1.le, (hy_pos (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2,
            hτ.1]⟩).2.1.le⟩
      have hf_su := f_pos_of_pos hf hu_pos.1 hi_e
      have hΦ2 : ContinuousOn (fun τ => Φ ((e.2.1 / (y u).2.1) *
          (f ((y u).1, (y (u - τ)).2.1) / f (e.1, e.2.1)))) (Icc 0 K.h) :=
        Φ_continuousOn.comp (continuousOn_const.mul (hf_c.div_const _)) fun τ hτ =>
          mul_pos (div_pos hi_e hu_pos.2.1) (div_pos (f_pos_of_pos hf hu_pos.1
            (hy_pos (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2.1) hf_e)
      have hlog : ContinuousOn (fun τ => Real.log (((y (u - τ)).2.1 / e.2.1) /
          (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1)))) (Icc 0 K.h) :=
        Real.continuousOn_log.comp ((hy_del.div_const _).div (hf_c.div_const _) fun τ hτ =>
          (div_pos (f_pos_of_pos hf hu_pos.1 (hy_pos (u - τ)
            ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2.1) hf_su).ne')
          fun τ hτ => (div_pos (div_pos (hy_pos (u - τ) ⟨by linarith [hu.1, hτ.2],
            by linarith [hu.2, hτ.1]⟩).2.1 hi_e) (div_pos (f_pos_of_pos hf hu_pos.1
            (hy_pos (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2.1) hf_su)).ne'
      exact K.continuousOn.mul ((continuousOn_const.sub hΦ2).add
        (((hf_c.div_const _).sub (hy_del.div_const _)).add hlog))
    have hR_np : ∀ τ ∈ Icc 0 K.h, R τ ≤ 0 := by
      intro τ hτ
      refine mul_nonpos_of_nonneg_of_nonpos (K.nonneg τ hτ) ?_
      have hi_τ := (hy_pos (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2.1
      exact endemic_term3_pt_nonpos f hf e hs_e hi_e (y u).1 (y u).2.1 (y (u - τ)).2.1
        hu_pos.1 hu_pos.2.1 hi_τ
    have hR_zero : ∀ τ ∈ Icc 0 K.h, R τ = 0 := by
      intro τ hτ
      by_contra h_ne
      have hR_neg : R τ < 0 := lt_of_le_of_ne (hR_np τ hτ) h_ne
      have h_cont_τ := hR_cont τ hτ
      rw [Metric.continuousWithinAt_iff] at h_cont_τ
      obtain ⟨δ, hδ, hδ_spec⟩ := h_cont_τ (-R τ / 2) (by linarith)
      let a := max 0 (τ - δ / 2)
      let b := min K.h (τ + δ / 2)
      have hab : a < b := by
        dsimp [a, b]
        refine lt_min (max_lt K.horizon_pos (by linarith [hτ.2, hδ]))
          (max_lt (by linarith [hτ.1, hδ]) (by linarith [hδ]))
      have h_int_ab : ∫ s in a..b, R s < 0 := by
        have h_le_c : ∫ s in a..b, R s ≤ ∫ _ in a..b, (R τ / 2) := by
          refine intervalIntegral.integral_mono_on hab.le
            ((hR_cont.mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _
              _))).intervalIntegrable_of_Icc
              (μ := volume) hab.le)
            (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hab.le) fun s hs => ?_
          have hs_icc : s ∈ Icc 0 K.h :=
            ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
          have h_ds := hδ_spec hs_icc (by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hs.1, hs.2, le_max_right 0 (τ - δ / 2),
              min_le_right K.h (τ + δ / 2)])
          linarith [abs_lt.mp h_ds]
        rw [intervalIntegral.integral_const, smul_eq_mul] at h_le_c
        nlinarith
      have h_int_0a : ∫ s in (0 : ℝ)..a, R s ≤ 0 := by
        rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_nonneg (le_max_left _ _) fun s hs =>
          neg_nonneg.mpr (hR_np s ⟨hs.1, hs.2.trans ((min_le_left _ _).trans' hab.le)⟩)
      have h_int_b1 : ∫ s in b..K.h, R s ≤ 0 := by
        rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_nonneg (min_le_left _ _) fun s hs =>
          neg_nonneg.mpr (hR_np s ⟨(le_max_left _ _).trans (hab.le.trans hs.1), hs.2⟩)
      have h_split1 := intervalIntegral.integral_add_adjacent_intervals
        ((hR_cont.mono (Icc_subset_Icc_right (hab.le.trans (min_le_left _
          _)))).intervalIntegrable_of_Icc
          (μ := volume) (le_max_left _ _))
        ((hR_cont.mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _
          _))).intervalIntegrable_of_Icc
          (μ := volume) hab.le)
      have h_split2 := intervalIntegral.integral_add_adjacent_intervals
        ((hR_cont.mono (Icc_subset_Icc_right (min_le_left _ _))).intervalIntegrable_of_Icc
          (μ := volume) ((le_max_left _ _).trans hab.le))
        ((hR_cont.mono (Icc_subset_Icc_left ((le_max_left _ _).trans
          hab.le))).intervalIntegrable_of_Icc
          (μ := volume) (min_le_left _ _))
      have h_R_int0 : ∫ τ in (0 : ℝ)..K.h, R τ = 0 := h_int_0
      linarith
    have h_pt_f : ∀ τ ∈ Icc 0 K.h,
        K.density τ * f ((y u).1, (y (u - τ)).2.1) / f (e.1, e.2.1) =
          K.density τ * ((y u).2.1 / e.2.1) := by
      intro τ hτ
      have hR0 := hR_zero τ hτ
      by_cases hg0 : K.density τ = 0
      · simp [hg0]
      · have hg_pos : 0 < K.density τ := lt_of_le_of_ne (K.nonneg τ hτ) (Ne.symm hg0)
        have h_in0 : -Φ (f (e.1, e.2.1) / f ((y u).1, e.2.1)) -
            Φ ((e.2.1 / (y u).2.1) * (f ((y u).1, (y (u - τ)).2.1) / f (e.1, e.2.1))) +
            (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1) - (y (u - τ)).2.1 / e.2.1 +
              Real.log (((y (u - τ)).2.1 / e.2.1) /
                (f ((y u).1, (y (u - τ)).2.1) / f ((y u).1, e.2.1)))) = 0 :=
          (mul_eq_zero.mp hR0).resolve_left hg_pos.ne'
        have hi_τ := (hy_pos (u - τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, hτ.1]⟩).2.1
        have hf_su := f_pos_of_pos hf hu_pos.1 hi_e
        have hf_sτ := f_pos_of_pos hf hu_pos.1 hi_τ
        have h_s_u := hy_s_eq u hu
        have hΦ2 := Φ_nonneg (mul_pos (div_pos hi_e hu_pos.2.1) (div_pos hf_sτ hf_e))
        have h_uw := endemic_uw_nonpos f hf e hi_e (y u).1 (y (u - τ)).2.1 hu_pos.1 hi_τ
        have hΦ1_0 : Φ (f (e.1, e.2.1) / f ((y u).1, e.2.1)) = 0 := by
          rw [h_s_u, div_self hf_e.ne', (Φ_eq_zero_iff one_pos).mpr rfl]
        have hΦ2_0 : Φ ((e.2.1 / (y u).2.1) * (f ((y u).1, (y (u - τ)).2.1) / f (e.1, e.2.1))) = 0
          := by
          linarith
        have h_eq1 := (Φ_eq_zero_iff (mul_pos (div_pos hi_e hu_pos.2.1)
          (div_pos hf_sτ hf_e))).mp hΦ2_0
        have h_ratio_eq : f ((y u).1, (y (u - τ)).2.1) / f (e.1, e.2.1) = (y u).2.1 / e.2.1 := by
          field_simp [hi_e.ne', hu_pos.2.1.ne', hf_e.ne'] at h_eq1 ⊢; linarith
        rw [mul_div_assoc, h_ratio_eq]
    have h_int_eq := intervalIntegral.integral_congr (μ := volume) fun τ hτ =>
      h_pt_f τ (uIcc_of_le K.horizon_pos.le ▸ hτ)
    have h_lhs : (∫ τ in (0 : ℝ)..K.h, K.density τ * f ((y u).1, (y (u - τ)).2.1) / f (e.1, e.2.1))
      =
        flow p K f y u / (p.β * f (e.1, e.2.1)) := by
      dsimp [flow]
      rw [intervalIntegral.integral_div, mul_div_mul_left _ _ p.transmission_pos.ne']
    have h_rhs : (∫ τ in (0 : ℝ)..K.h, K.density τ * ((y u).2.1 / e.2.1)) = (y u).2.1 / e.2.1 := by
      rw [intervalIntegral.integral_mul_const, K.normalized, one_mul]
    rw [h_lhs, h_rhs, hy_fl_eq u hu, div_self (mul_pos p.transmission_pos hf_e).ne'] at h_int_eq
    field_simp [hi_e.ne'] at h_int_eq; linarith
  have hKh_icc : K.h ∈ Icc 0 (2 * K.h + 1) := ⟨K.horizon_pos.le, by linarith [K.horizon_pos]⟩
  have h_vR_0 : (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((y K.h).2.2 / e.2.2) = 0 := by
    by_cases hδ0 : p.δ = 0
    · simp [hδ0]
    · have hδ_pos : 0 < p.δ := lt_of_le_of_ne p.relapse_nonneg (Ne.symm hδ0)
      have h_const_d : HasDerivWithinAt (fun v => (y v).2.1) 0 (Icc 0 (2 * K.h + 1)) K.h :=
        (hasDerivWithinAt_const K.h (Icc 0 (2 * K.h + 1)) e.2.1).congr
          (fun v hv => hy_i_eq v hv) (hy_i_eq K.h hKh_icc)
      have h_y_d : HasDerivWithinAt (fun v => (y v).2.1) (field p (y K.h) (flow p K f y K.h)).2.1
          (Icc 0 (2 * K.h + 1)) K.h :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt K.h
          (hy_deriv K.h hKh_icc)
      have h_eq0 : (field p (y K.h) (flow p K f y K.h)).2.1 = 0 := by
        have h_u := uniqueDiffOn_Icc (by linarith [K.horizon_pos]) K.h hKh_icc
        rw [← h_y_d.derivWithin h_u, h_const_d.derivWithin h_u]
      have h_e2 : p.β * f (e.1, e.2.1) = (p.μ + p.c + p.γ) * e.2.1 - p.δ * e.2.2 := by
        have := congrArg (fun z : State => z.2.1) he.1; dsimp [field] at this; linarith
      dsimp [field] at h_eq0
      rw [hy_i_eq K.h hKh_icc, hy_fl_eq K.h hKh_icc, h_e2] at h_eq0
      have h_r_eq : (y K.h).2.2 = e.2.2 := by nlinarith
      rw [h_r_eq, div_self hr_e.ne', Φ_eq_zero_iff one_pos |>.mpr rfl, mul_zero]
  have h_V_y_0 : lyapEndemic p K f e y K.h = 0 := by
    dsimp [lyapEndemic]
    have h_int0 : ∫ τ in (0 : ℝ)..K.h, K.density τ * ∫ u in (K.h - τ)..K.h, Φ ((y u).2.1 / e.2.1) =
      0 := by
      trans (∫ _ in (0 : ℝ)..K.h, (0 : ℝ))
      · refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [uIcc_of_le K.horizon_pos.le] at hτ
        have h_in0 : ∫ u in (K.h - τ)..K.h, Φ ((y u).2.1 / e.2.1) = 0 := by
          trans (∫ _ in (K.h - τ)..K.h, (0 : ℝ))
          · refine intervalIntegral.integral_congr fun u hu => ?_
            rw [uIcc_of_le (by linarith [hτ.1])] at hu
            have hu_icc : u ∈ Icc 0 (2 * K.h + 1) :=
              ⟨by linarith [hu.1, hτ.2], by linarith [hu.2, K.horizon_pos]⟩
            rw [hy_i_eq u hu_icc, div_self hi_e.ne', (Φ_eq_zero_iff one_pos).mpr rfl]
          · exact intervalIntegral.integral_zero
        rw [h_in0, mul_zero]
      · exact intervalIntegral.integral_zero
    rw [hy_s_eq K.h hKh_icc, intervalIntegral.integral_same,
      hy_i_eq K.h hKh_icc, div_self hi_e.ne', (Φ_eq_zero_iff one_pos).mpr rfl, mul_zero,
      h_vR_0, h_int0]
    ring
  exact hV_ne ((hy_V K.h hKh_icc).symm.trans h_V_y_0)

private lemma endemic_hr_lim (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (e : State) (he : IsEndemic p f e) (x : ℝ → State) (hx : InteriorSolution p K f x)
    (hi_lim : Tendsto (fun t => (x t).2.1) atTop (𝓝 e.2.1)) :
    Tendsto (fun t => (x t).2.2) atTop (𝓝 e.2.2) := by
  have h_ex : 0 < p.μ + p.δ := add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε₁ : ℝ := (p.μ + p.δ) * ε / (2 * p.γ + 1)
  have hε₁ : 0 < ε₁ := div_pos (mul_pos h_ex hε) (by linarith [p.recovery_pos])
  rw [Metric.tendsto_atTop] at hi_lim
  obtain ⟨T₀, hT₀⟩ := hi_lim ε₁ hε₁
  let T := max T₀ 0
  have hT0 : 0 ≤ T := le_max_right _ _
  let y : ℝ → ℝ := fun u => (x u).2.2 - e.2.2
  have h_exp_lim : Tendsto (fun t => |y T| * Real.exp (-(p.μ + p.δ) * (t - T))) atTop (𝓝 0) := by
    have h_l1 : Tendsto (fun t => -(p.μ + p.δ) * (t - T)) atTop atBot := by
      have : Tendsto (fun t => t - T) atTop atTop :=
        tendsto_atTop_add_const_right _ (-T) tendsto_id
      exact tendsto_const_nhds.neg_mul_atTop (neg_neg_iff_pos.mpr h_ex) this
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h_l1)
  rw [Metric.tendsto_atTop] at h_exp_lim
  obtain ⟨T₁, hT₁⟩ := h_exp_lim (ε / 2) (half_pos hε)
  refine ⟨max T T₁, fun t ht => ?_⟩
  have htT : T ≤ t := (le_max_left T T₁).trans ht
  have htT₁ : T₁ ≤ t := (le_max_right T T₁).trans ht
  have hy_cont : ContinuousOn y (Icc T t) :=
    ((continuous_snd.comp continuous_snd).continuousOn.comp
      (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr
        ((neg_nonpos.mpr K.horizon_pos.le).trans hT0))))
      (mapsTo_univ _ _)).sub continuousOn_const
  have hb_cont : ContinuousOn (fun u => p.γ * ((x u).2.1 - e.2.1)) (Icc T t) :=
    continuousOn_const.mul (((continuous_fst.comp continuous_snd).continuousOn.comp
      (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr
        ((neg_nonpos.mpr K.horizon_pos.le).trans hT0))))
      (mapsTo_univ _ _)).sub continuousOn_const)
  have hy_deriv : ∀ u ∈ Icc T t,
      HasDerivWithinAt y (p.γ * ((x u).2.1 - e.2.1) - (p.μ + p.δ) * y u) (Icc T t) u := by
    intro u hu
    have h_dx : HasDerivWithinAt x (field p (x u) (flow p K f x u)) (Icc T t) u :=
      (hx.1.2 u (hT0.trans hu.1)).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT0))
    have h_dr := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u h_dx).sub_const
      e.2.2
    have h_e3 : p.γ * e.2.1 = (p.μ + p.δ) * e.2.2 := by
      have := congrArg (fun z : State => z.2.2) he.1; dsimp [field] at this; linarith
    refine h_dr.congr_deriv ?_
    dsimp [y, field]; linarith
  have h_damp := linear_damping_abs h_ex (mul_nonneg p.recovery_pos.le hε₁.le) htT hy_cont
    hb_cont hy_deriv fun u hu => by
      rw [abs_mul, abs_of_pos p.recovery_pos]
      exact mul_le_mul_of_nonneg_left (hT₀ u ((le_max_left T₀ 0).trans hu.1)).le p.recovery_pos.le
  have h_exp_term : |y T| * Real.exp (-(p.μ + p.δ) * (t - T)) < ε / 2 := by
    have h_d := hT₁ t htT₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
      at h_d
    exact h_d
  have h_b2 : p.γ * ε₁ / (p.μ + p.δ) < ε / 2 := by
    rw [div_lt_iff₀ h_ex]
    have h_eq : p.γ * ε₁ = (p.γ / (2 * p.γ + 1)) * ((p.μ + p.δ) * ε) := by dsimp [ε₁]; ring
    rw [h_eq]
    have h_lt1 : p.γ / (2 * p.γ + 1) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith [p.recovery_pos]) two_pos]; linarith [p.recovery_pos]
    nlinarith [mul_pos h_ex hε]
  have h_mul_le : p.γ * ε₁ / (p.μ + p.δ) * (1 - Real.exp (-(p.μ + p.δ) * (t - T))) ≤
      p.γ * ε₁ / (p.μ + p.δ) :=
    mul_le_of_le_one_right (div_nonneg (mul_nonneg p.recovery_pos.le hε₁.le) h_ex.le)
      (by linarith [Real.exp_pos (-(p.μ + p.δ) * (t - T))])
  dsimp [y] at h_damp h_exp_term
  rw [Real.dist_eq]
  linarith

private lemma endemic_attractive (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (e : State) (he : IsEndemic p f e) (x : ℝ → State) (hx : InteriorSolution p K f x) :
    Tendsto x atTop (𝓝 e) := by
  have hs_e : 0 < e.1 := he.2.1
  have hi_e : 0 < e.2.1 := he.2.2.1
  have hr_e : 0 < e.2.2 := he.2.2.2
  have hf_e : 0 < f (e.1, e.2.1) := f_pos_of_pos hf hs_e hi_e
  have h_ex : 0 < p.μ + p.δ := add_pos_of_pos_of_nonneg p.death_pos p.relapse_nonneg
  let s₀ : ℝ := p.Λ / p.μ
  have hs₀ : 0 < s₀ := div_pos p.recruitment_pos p.death_pos
  have h_pos_all : ∀ t ≥ K.h, 0 < (x (t - K.h + K.h)).1 ∧
      0 < (x (t - K.h + K.h)).2.1 ∧ 0 < (x (t - K.h + K.h)).2.2 := by
    intro t ht
    have hpi := positive_invariant p K f hf x hx.1 hx.2.1 t (by linarith [K.horizon_pos])
    simpa [sub_add_cancel] using ⟨hpi.1, hpi.2.1, hpi.2.2.1⟩
  let V : ℝ → ℝ := fun t => lyapEndemic p K f e x (K.h + t)
  have hV_nn : ∀ t ≥ 0, 0 ≤ V t := by
    intro t ht
    refine lyapEndemic_nonneg p K f hf e he x (K.h + t)
      (hx.1.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1, K.horizon_pos]))
      fun u hu => ?_
    have hpi := positive_invariant p K f hf x hx.1 hx.2.1 u (by linarith [hu.1, ht])
    exact ⟨hpi.1, hpi.2.1, hpi.2.2.1⟩
  let V_inf : ℝ := sInf (V '' Ici 0)
  have hV_bdd : BddBelow (V '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hV_nn t ht⟩
  have hV_inf_nn : 0 ≤ V_inf := le_csInf ⟨V 0, 0, le_rfl, rfl⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact hV_nn t ht)
  have hV_lim : Tendsto V atTop (𝓝 V_inf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨T, hT, rfl⟩, hVT⟩ := exists_lt_of_csInf_lt
      (⟨V 0, ⟨0, le_rfl, rfl⟩⟩ : (V '' Ici 0).Nonempty) (lt_add_of_pos_right V_inf hε)
    refine ⟨T, fun t ht => ?_⟩
    have h_le : V t ≤ V T := by
      dsimp [V]
      exact lyapEndemic_antitone p K f hf e he x hx (le_add_of_nonneg_right hT)
        (add_le_add_right ht K.h)
    have h_ge : V_inf ≤ V t := csInf_le hV_bdd ⟨t, hT.trans ht, rfl⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_ge)]
    linarith
  -- Uniform positive lower bounds on `x t` for `t ≥ K.h`
  have h_s_min_ex : ∃ s_min > 0, ∀ t ≥ K.h, s_min ≤ (x t).1 := by
    have h_cont_f0 : ContinuousWithinAt (fun s => f (s, s₀)) (Ici 0) 0 :=
      (hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun s (hs : s ∈ Ici 0) => ⟨Set.mem_Ici.mp hs, hs₀.le⟩).continuousWithinAt
        (Set.mem_Ici.mpr le_rfl)
    rw [Metric.continuousWithinAt_iff] at h_cont_f0
    obtain ⟨δ_s, hδ_s, hδ_s_spec⟩ := h_cont_f0 (p.Λ / (2 * p.β))
      (div_pos p.recruitment_pos (mul_pos two_pos p.transmission_pos))
    let s_min : ℝ := min (δ_s / 2) (min (p.Λ / (4 * p.μ)) ((x K.h).1 / 2))
    have hs_min : 0 < s_min := lt_min (half_pos hδ_s) (lt_min
      (div_pos p.recruitment_pos (mul_pos (by norm_num) p.death_pos))
      (half_pos (positive_invariant p K f hf x hx.1 hx.2.1 K.h K.horizon_pos.le).1))
    refine ⟨s_min, hs_min, fun t ht => ?_⟩
    by_contra h_lt
    push Not at h_lt
    let S_s : Set ℝ := {u ∈ Icc K.h t | (x u).1 ≤ s_min}
    have hS_ne : S_s.Nonempty := ⟨t, ⟨ht, le_rfl⟩, h_lt.le⟩
    let t_star : ℝ := sInf S_s
    have ht_mem : t_star ∈ S_s := by
      have h_cl : IsClosed S_s :=
        (continuous_fst.continuousOn.comp ((hx.1.1.mono fun w hw =>
          Set.mem_Ici.mpr (by linarith [hw.1, K.horizon_pos])) : ContinuousOn x (Icc K.h t))
          (mapsTo_univ _ _)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      exact h_cl.csInf_mem hS_ne ⟨K.h, fun _ h => h.1.1⟩
    have ht_gt : K.h < t_star := by
      rcases eq_or_lt_of_le ht_mem.1.1 with h_eq | h_gt
      · have hs_Kh : s_min ≤ (x K.h).1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have h_pos := (positive_invariant p K f hf x hx.1 hx.2.1 K.h K.horizon_pos.le).1
        rw [← h_eq] at ht_mem
        linarith [ht_mem.2]
      · exact h_gt
    have hs_eq : (x t_star).1 = s_min := by
      by_contra h_ne
      have h_lt' : (x t_star).1 < s_min := lt_of_le_of_ne ht_mem.2 h_ne
      have h_cont_s : ContinuousWithinAt (fun u => (x u).1) (Icc K.h t) t_star :=
        (continuous_fst.continuousOn.comp (hx.1.1.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr (by linarith [K.horizon_pos])))) (mapsTo_univ _ _)) t_star ht_mem.1
      rw [Metric.continuousWithinAt_iff] at h_cont_s
      obtain ⟨δ, hδ, hδ_spec⟩ := h_cont_s ((s_min - (x t_star).1) / 2) (by linarith)
      let u₀ := max K.h (t_star - δ / 2)
      have hu₀_mem : u₀ ∈ S_s := by
        have hu₀_le : u₀ ≤ t := (max_le ht_gt.le (by linarith [hδ])).trans ht_mem.1.2
        refine ⟨⟨le_max_left _ _, hu₀_le⟩, ?_⟩
        have h_du := hδ_spec ⟨le_max_left _ _, hu₀_le⟩ (by
          rw [Real.dist_eq, abs_lt]
          constructor
          · linarith [le_max_right K.h (t_star - δ / 2), hδ]
          · linarith [max_le ht_gt.le (by linarith [hδ] : t_star - δ / 2 ≤ t_star)])
        rw [Real.dist_eq, abs_lt] at h_du; linarith [h_du.2, h_lt']
      have : t_star ≤ u₀ := csInf_le ⟨K.h, fun _ h => h.1.1⟩ hu₀_mem
      have hu₀_lt : u₀ < t_star := max_lt ht_gt (by linarith [hδ])
      linarith
    have h_deriv_pos : 0 < (field p (x t_star) (flow p K f x t_star)).1 := by
      dsimp [field]
      have h_fl_le : flow p K f x t_star ≤ p.β * f (s_min, s₀) := by
        dsimp [flow]
        have h_ic : ContinuousOn (fun τ => K.density τ * f ((x t_star).1, (x (t_star - τ)).2.1))
            (Icc 0 K.h) :=
          flow_integrand_continuousOn p K f hf x
            (hx.1.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1]))
            (fun w hw => by
              by_cases hw0 : 0 ≤ w
              · have hpi := positive_invariant p K f hf x hx.1 hx.2.1 w hw0
                exact ⟨hpi.1.le, hpi.2.1.le⟩
              · have ha_w := hx.2.1.1 w ⟨by linarith [hw.1], le_of_not_ge hw0⟩
                exact ⟨ha_w.1, ha_w.2.1⟩)
            t_star ⟨ht_gt.le.trans' K.horizon_pos.le, le_rfl⟩
        have h_mono := intervalIntegral.integral_mono_on K.horizon_pos.le
          (h_ic.intervalIntegrable_of_Icc (μ := volume) K.horizon_pos.le)
          ((K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume)
            K.horizon_pos.le : IntervalIntegrable (fun τ => K.density τ * f (s_min, s₀)) volume 0
              K.h)
          fun τ hτ => by
            refine mul_le_mul_of_nonneg_left ?_ (K.nonneg τ hτ)
            have hpi := positive_invariant p K f hf x hx.1 hx.2.1 (t_star - τ)
              (by linarith [ht_gt, hτ.2])
            have h_sum := hpi.2.2.2 hx.2.2.le
            rw [hs_eq]
            exact (hf.infective s_min hs_min.le) hpi.2.1 hs₀ (by linarith [hpi.1, hpi.2.2.1])
        rw [intervalIntegral.integral_mul_const, K.normalized, one_mul] at h_mono
        exact mul_le_mul_of_nonneg_left h_mono p.transmission_pos.le
      have h_f_lt : f (s_min, s₀) < p.Λ / (2 * p.β) := by
        have h_d := hδ_s_spec hs_min.le (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs_min]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ_s))
        rw [Real.dist_eq, hf.zero_left s₀ hs₀.le, sub_zero, abs_of_nonneg
          (hf.nonneg _ hs_min.le _ hs₀.le)] at h_d
        exact h_d
      have h_μ_le : p.μ * s_min ≤ p.Λ / 4 := by
        have h1 : s_min ≤ p.Λ / (4 * p.μ) := (min_le_right _ _).trans (min_le_left _ _)
        nlinarith [mul_le_mul_of_nonneg_left h1 p.death_pos.le,
          show p.μ * (p.Λ / (4 * p.μ)) = p.Λ / 4 by field_simp [p.death_pos.ne']]
      have h_β_lt : p.β * f (s_min, s₀) < p.Λ / 2 := by
        have h1 := mul_lt_mul_of_pos_left h_f_lt p.transmission_pos
        rw [show p.β * (p.Λ / (2 * p.β)) = p.Λ / 2 by field_simp [p.transmission_pos.ne']] at h1
        exact h1
      rw [hs_eq]
      linarith [h_fl_le, h_μ_le, h_β_lt, p.recruitment_pos]
    have h_ds : HasDerivWithinAt (fun u => (x u).1) (field p (x t_star) (flow p K f x t_star)).1
        (Icc K.h t) t_star :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t_star
        ((hx.1.2 t_star (by linarith [ht_gt, K.horizon_pos])).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr K.horizon_pos.le)))
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at h_ds
    obtain ⟨δ, hδ, hδ_spec⟩ := h_ds ((field p (x t_star) (flow p K f x t_star)).1 / 2)
      (half_pos h_deriv_pos)
    let u₁ := max K.h (t_star - δ / 2)
    have hu₁_lt : u₁ < t_star := max_lt ht_gt (by linarith)
    have hu₁_mem : u₁ ∈ Icc K.h t := ⟨le_max_left _ _, hu₁_lt.le.trans ht_mem.1.2⟩
    have h_sl := hδ_spec ⟨hu₁_mem, hu₁_lt.ne⟩ (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu₁_lt)]
      linarith [le_max_right K.h (t_star - δ / 2)])
    rw [slope_def_field, Real.dist_eq, abs_lt] at h_sl
    have h_sl_pos : 0 < ((x u₁).1 - (x t_star).1) / (u₁ - t_star) := by linarith [h_sl.1]
    have h_gt_s : s_min < (x u₁).1 := by
      by_contra hle
      push Not at hle
      have : t_star ≤ u₁ := csInf_le ⟨K.h, fun _ h => h.1.1⟩ ⟨hu₁_mem, hle⟩
      linarith
    rw [hs_eq] at h_sl_pos
    have h_num_neg : (x u₁).1 - s_min > 0 := by linarith
    have h_den_neg : u₁ - t_star < 0 := sub_neg.mpr hu₁_lt
    have := div_neg_of_pos_of_neg h_num_neg h_den_neg
    linarith
  obtain ⟨s_min, hs_min, hs_lb⟩ := h_s_min_ex
  let i_min : ℝ := e.2.1 * Real.exp (-(V 0 / e.2.1 + 1))
  have hi_min : 0 < i_min := mul_pos hi_e (Real.exp_pos _)
  have hi_lb : ∀ t ≥ K.h, i_min ≤ (x t).2.1 := by
    intro t ht
    have h_Vt' : lyapEndemic p K f e x t ≤ V 0 := by
      dsimp [V]; rw [add_zero]
      exact lyapEndemic_antitone p K f hf e he x hx le_rfl ht
    have hpi := positive_invariant p K f hf x hx.1 hx.2.1 t (by linarith [K.horizon_pos])
    have h_gS_nn : 0 ≤ ∫ z in e.1..(x t).1, (1 - f (e.1, e.2.1) / f (z, e.2.1)) :=
      gS_nonneg f hf e hs_e hi_e hpi.1
    have h3_nn : 0 ≤ (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x t).2.2 / e.2.2) :=
      mul_nonneg (mul_nonneg (div_nonneg p.relapse_nonneg h_ex.le) hr_e.le)
        (Φ_nonneg (div_pos hpi.2.2.1 hr_e))
    have h4_nn : 0 ≤ p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
        ∫ u in (t - τ)..t, Φ ((x u).2.1 / e.2.1) := by
      refine mul_nonneg (mul_nonneg p.transmission_pos.le hf_e.le)
        (intervalIntegral.integral_nonneg K.horizon_pos.le fun τ hτ =>
          mul_nonneg (K.nonneg τ hτ) (intervalIntegral.integral_nonneg (by linarith [hτ.1])
            fun u hu => Φ_nonneg (div_pos (positive_invariant p K f hf x hx.1 hx.2.1 u
              (by linarith [ht, hu.1, hτ.2])).2.1 hi_e)))
    have h_Φ_le : Φ ((x t).2.1 / e.2.1) ≤ V 0 / e.2.1 := by
      rw [le_div_iff₀ hi_e]
      dsimp [lyapEndemic] at h_Vt'
      rw [gS_eq_integral f hf e hs_e hi_e hpi.1] at h_Vt'
      linarith
    have h_log_ge : -(V 0 / e.2.1 + 1) ≤ Real.log ((x t).2.1 / e.2.1) := by
      dsimp [Φ] at h_Φ_le
      have h_pos_div : 0 ≤ (x t).2.1 / e.2.1 := (div_pos hpi.2.1 hi_e).le
      linarith
    have h_exp_le := Real.exp_le_exp.mpr h_log_ge
    rw [Real.exp_log (div_pos hpi.2.1 hi_e), le_div_iff₀ hi_e] at h_exp_le
    simpa [i_min, mul_comm] using h_exp_le
  let r_min : ℝ := min ((x K.h).2.2 / 2) (p.γ * i_min / (2 * (p.μ + p.δ)))
  have hr_min : 0 < r_min := lt_min
    (half_pos (positive_invariant p K f hf x hx.1 hx.2.1 K.h K.horizon_pos.le).2.2.1)
    (div_pos (mul_pos p.recovery_pos hi_min) (mul_pos two_pos h_ex))
  have hr_lb : ∀ t ≥ K.h, r_min ≤ (x t).2.2 := by
    intro t ht
    by_contra h_lt
    push Not at h_lt
    let S_r : Set ℝ := {u ∈ Icc K.h t | (x u).2.2 ≤ r_min}
    have hS_ne : S_r.Nonempty := ⟨t, ⟨ht, le_rfl⟩, h_lt.le⟩
    let t_star : ℝ := sInf S_r
    have ht_mem : t_star ∈ S_r := by
      have h_cl : IsClosed S_r :=
        ((continuous_snd.comp continuous_snd).continuousOn.comp
          ((hx.1.1.mono fun w hw => Set.mem_Ici.mpr (by linarith [hw.1, K.horizon_pos])) :
            ContinuousOn x (Icc K.h t))
          (mapsTo_univ _ _)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      exact h_cl.csInf_mem hS_ne ⟨K.h, fun _ h => h.1.1⟩
    have ht_gt : K.h < t_star := by
      rcases eq_or_lt_of_le ht_mem.1.1 with h_eq | h_gt
      · have hr_Kh : r_min ≤ (x K.h).2.2 / 2 := min_le_left _ _
        have h_pos := (positive_invariant p K f hf x hx.1 hx.2.1 K.h K.horizon_pos.le).2.2.1
        rw [← h_eq] at ht_mem
        linarith [ht_mem.2, hr_Kh, h_pos]
      · exact h_gt
    have hr_eq : (x t_star).2.2 = r_min := by
      by_contra h_ne
      have h_lt' : (x t_star).2.2 < r_min := lt_of_le_of_ne ht_mem.2 h_ne
      have h_cont_r : ContinuousWithinAt (fun u => (x u).2.2) (Icc K.h t) t_star :=
        ((continuous_snd.comp continuous_snd).continuousOn.comp
          (hx.1.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith
            [K.horizon_pos]))))
          (mapsTo_univ _ _)) t_star ht_mem.1
      rw [Metric.continuousWithinAt_iff] at h_cont_r
      obtain ⟨δ, hδ, hδ_spec⟩ := h_cont_r ((r_min - (x t_star).2.2) / 2) (by linarith)
      let u₀ := max K.h (t_star - δ / 2)
      have hu₀_mem : u₀ ∈ S_r := by
        have hu₀_le : u₀ ≤ t := (max_le ht_gt.le (by linarith [hδ])).trans ht_mem.1.2
        refine ⟨⟨le_max_left _ _, hu₀_le⟩, ?_⟩
        have h_du := hδ_spec ⟨le_max_left _ _, hu₀_le⟩ (by
          rw [Real.dist_eq, abs_lt]
          constructor
          · linarith [le_max_right K.h (t_star - δ / 2), hδ]
          · linarith [max_le ht_gt.le (by linarith [hδ] : t_star - δ / 2 ≤ t_star)])
        rw [Real.dist_eq, abs_lt] at h_du; linarith [h_du.2, h_lt']
      have : t_star ≤ u₀ := csInf_le ⟨K.h, fun _ h => h.1.1⟩ hu₀_mem
      have hu₀_lt : u₀ < t_star := max_lt ht_gt (by linarith [hδ])
      linarith
    have h_deriv_pos : 0 < (field p (x t_star) (flow p K f x t_star)).2.2 := by
      dsimp [field]
      have h_i_ge := hi_lb t_star ht_mem.1.1
      have h_r_le : r_min ≤ p.γ * i_min / (2 * (p.μ + p.δ)) := min_le_right _ _
      have h_mul : (p.μ + p.δ) * r_min ≤ p.γ * i_min / 2 := by
        have := mul_le_mul_of_nonneg_left h_r_le h_ex.le
        rw [show (p.μ + p.δ) * (p.γ * i_min / (2 * (p.μ + p.δ))) = p.γ * i_min / 2 by
          field_simp [h_ex.ne']] at this
        exact this
      rw [hr_eq]
      nlinarith [p.recovery_pos, hi_min]
    have h_dr : HasDerivWithinAt (fun u => (x u).2.2) (field p (x t_star) (flow p K f x t_star)).2.2
        (Icc K.h t) t_star :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t_star
        ((hx.1.2 t_star (by linarith [ht_gt, K.horizon_pos])).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr K.horizon_pos.le)))
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at h_dr
    obtain ⟨δ, hδ, hδ_spec⟩ := h_dr ((field p (x t_star) (flow p K f x t_star)).2.2 / 2)
      (half_pos h_deriv_pos)
    let u₁ := max K.h (t_star - δ / 2)
    have hu₁_lt : u₁ < t_star := max_lt ht_gt (by linarith)
    have hu₁_mem : u₁ ∈ Icc K.h t := ⟨le_max_left _ _, hu₁_lt.le.trans ht_mem.1.2⟩
    have h_sl := hδ_spec ⟨hu₁_mem, hu₁_lt.ne⟩ (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu₁_lt)]
      linarith [le_max_right K.h (t_star - δ / 2)])
    rw [slope_def_field, Real.dist_eq, abs_lt] at h_sl
    have h_sl_pos : 0 < ((x u₁).2.2 - (x t_star).2.2) / (u₁ - t_star) := by linarith [h_sl.1]
    have h_gt_r : r_min < (x u₁).2.2 := by
      by_contra hle
      push Not at hle
      have : t_star ≤ u₁ := csInf_le ⟨K.h, fun _ h => h.1.1⟩ ⟨hu₁_mem, hle⟩
      linarith
    rw [hr_eq] at h_sl_pos
    have h_num_neg : (x u₁).2.2 - r_min > 0 := by linarith
    have h_den_neg : u₁ - t_star < 0 := sub_neg.mpr hu₁_lt
    have := div_neg_of_pos_of_neg h_num_neg h_den_neg
    linarith
  -- Step 1: Prove `V_inf = 0` via `omega_limit_shift`
  have hV_inf_zero : V_inf = 0 := by
    by_contra h_ne0
    have hV_inf_pos : 0 < V_inf := lt_of_le_of_ne hV_inf_nn (Ne.symm h_ne0)
    obtain ⟨y, φ, hφ_mono, hy_cont, hy_inv, hy_unif, hy_deriv⟩ := omega_limit_shift p K f hf hx
    have hy_lb : ∀ u ∈ Icc (-K.h) (2 * K.h + 1),
        s_min ≤ (y u).1 ∧ i_min ≤ (y u).2.1 ∧ r_min ≤ (y u).2.2 := by
      intro u hu
      have h_ge : ∀ n, K.h ≤ ↑(φ n) + 2 * K.h + u := fun n => by
        linarith [hu.1, K.horizon_pos, (Nat.cast_nonneg (φ n) : (0 : ℝ) ≤ ↑(φ n))]
      have h_lim : Tendsto (fun n => x (↑(φ n) + 2 * K.h + u)) atTop (𝓝 (y u)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := hy_unif ε hε
        exact ⟨N, fun n hn => hN n hn u hu⟩
      have h1 : s_min ≤ (y u).1 := ge_of_tendsto
        (continuous_fst.continuousAt.tendsto.comp h_lim)
        (Eventually.of_forall fun n => hs_lb _ (h_ge n))
      have h2 : i_min ≤ (y u).2.1 := ge_of_tendsto
        (((continuous_fst.comp continuous_snd).continuousAt).tendsto.comp h_lim)
        (Eventually.of_forall fun n => hi_lb _ (h_ge n))
      have h3 : r_min ≤ (y u).2.2 := ge_of_tendsto
        (((continuous_snd.comp continuous_snd).continuousAt).tendsto.comp h_lim)
        (Eventually.of_forall fun n => hr_lb _ (h_ge n))
      exact ⟨h1, h2, h3⟩
    have hy_pos : ∀ u ∈ Icc (-K.h) (2 * K.h + 1),
        0 < (y u).1 ∧ 0 < (y u).2.1 ∧ 0 < (y u).2.2 := fun u hu =>
      ⟨hs_min.trans_le (hy_lb u hu).1, hi_min.trans_le (hy_lb u hu).2.1,
        hr_min.trans_le (hy_lb u hu).2.2⟩
    -- `lyapEndemic p K f e y t = V_inf` for all `t ∈ [0, 2 * K.h + 1]`
    have hy_V : ∀ t ∈ Icc 0 (2 * K.h + 1), lyapEndemic p K f e y t = V_inf := by
      intro t ht
      have h_lim1 : Tendsto (fun n => V (↑(φ n) + K.h + t)) atTop (𝓝 V_inf) := by
        refine hV_lim.comp (tendsto_atTop_mono (fun n => ?_)
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
        dsimp; linarith [ht.1, K.horizon_pos]
      have h_eq_V : ∀ n, V (↑(φ n) + K.h + t) =
          lyapEndemic p K f e (fun u => x (↑(φ n) + 2 * K.h + u)) t := by
        intro n
        dsimp [V, lyapEndemic]
        rw [show K.h + (↑(φ n) + K.h + t) = ↑(φ n) + 2 * K.h + t by ring]
        congr 2
        refine intervalIntegral.integral_congr fun τ _ => ?_
        congr 1
        simpa only [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          (intervalIntegral.integral_comp_add_left (fun u => Φ ((x u).2.1 / e.2.1))
            (↑(φ n) + 2 * K.h) (a := t - τ) (b := t)).symm
      have h_lim2 : Tendsto (fun n => lyapEndemic p K f e (fun u => x (↑(φ n) + 2 * K.h + u)) t)
          atTop (𝓝 (lyapEndemic p K f e y t)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hf_min_s : 0 < f (s_min, e.2.1) := f_pos_of_pos hf hs_min hi_e
        let M_g : ℝ := max (f (e.1, e.2.1) / f (s_min, e.2.1)) 1
        have hM_g : 0 < M_g := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        let m_ir : ℝ := min (i_min / e.2.1) (r_min / e.2.2)
        have hm_ir : 0 < m_ir := lt_min (div_pos hi_min hi_e) (div_pos hr_min hr_e)
        let M_Φ : ℝ := 1 + 1 / m_ir
        have hM_Φ : 0 < M_Φ := by positivity
        let C_lip : ℝ := M_g + e.2.1 * (M_Φ / e.2.1) +
          (p.δ / (p.μ + p.δ)) * e.2.2 * (M_Φ / e.2.2) +
          p.β * f (e.1, e.2.1) * K.h * (M_Φ / e.2.1) + 1
        have hC_lip : 0 < C_lip := by
          have h1 : 0 ≤ (p.δ / (p.μ + p.δ)) * e.2.2 * (M_Φ / e.2.2) :=
            mul_nonneg (mul_nonneg (div_nonneg p.relapse_nonneg h_ex.le) hr_e.le)
              (div_nonneg hM_Φ.le hr_e.le)
          have h2 : 0 ≤ p.β * f (e.1, e.2.1) * K.h * (M_Φ / e.2.1) :=
            mul_nonneg (mul_nonneg (mul_nonneg p.transmission_pos.le hf_e.le) K.horizon_pos.le)
              (div_nonneg hM_Φ.le hi_e.le)
          dsimp [C_lip]; linarith [mul_nonneg hi_e.le (div_nonneg hM_Φ.le hi_e.le)]
        obtain ⟨N, hN⟩ := hy_unif (ε / (2 * C_lip)) (div_pos hε (mul_pos two_pos hC_lip))
        refine ⟨N, fun n hn => ?_⟩
        let δ_n : ℝ := ε / (2 * C_lip)
        have hδ_n : 0 < δ_n := div_pos hε (mul_pos two_pos hC_lip)
        have h_ge_Kh : ∀ u ∈ Icc (-K.h) (2 * K.h + 1),
            K.h ≤ ↑(φ n) + 2 * K.h + u := fun u hu => by
          linarith [hu.1, K.horizon_pos, (Nat.cast_nonneg (φ n) : (0 : ℝ) ≤ ↑(φ n))]
        have h_gS_d : |(∫ z in e.1..(x (↑(φ n) + 2 * K.h + t)).1,
              (1 - f (e.1, e.2.1) / f (z, e.2.1))) -
            (∫ z in e.1..(y t).1, (1 - f (e.1, e.2.1) / f (z, e.2.1)))| ≤ M_g * δ_n := by
          let a := (y t).1
          let b := (x (↑(φ n) + 2 * K.h + t)).1
          have ha : s_min ≤ a := (hy_lb t ⟨by linarith [ht.1, K.horizon_pos], ht.2⟩).1
          have hb : s_min ≤ b := hs_lb _ (h_ge_Kh t ⟨by linarith [ht.1, K.horizon_pos], ht.2⟩)
          have h_ic_fun : ∀ {u v : ℝ}, min s_min e.1 ≤ u → min s_min e.1 ≤ v →
              IntervalIntegrable (fun z => 1 - f (e.1, e.2.1) / f (z, e.2.1)) volume u v := by
            intro u v hu hv
            have h_low : min s_min e.1 ≤ min u v := le_min hu hv
            have h_cont : ContinuousOn (fun z => 1 - f (e.1, e.2.1) / f (z, e.2.1)) (uIcc u v) := by
              refine continuousOn_const.sub (continuousOn_const.div ?_ fun z hz =>
                (f_pos_of_pos hf ((lt_min hs_min hs_e).trans_le (h_low.trans hz.1)) hi_e).ne')
              exact hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
                fun z hz => ⟨((lt_min hs_min hs_e).trans_le (h_low.trans hz.1)).le, hi_e.le⟩
            exact h_cont.intervalIntegrable
          have h_eq2 : (∫ z in e.1..b, (1 - f (e.1, e.2.1) / f (z, e.2.1))) -
              (∫ z in e.1..a, (1 - f (e.1, e.2.1) / f (z, e.2.1))) =
              ∫ z in a..b, (1 - f (e.1, e.2.1) / f (z, e.2.1)) :=
            intervalIntegral.integral_interval_sub_left
              (h_ic_fun (min_le_right _ _) ((min_le_left _ _).trans hb))
              (h_ic_fun (min_le_right _ _) ((min_le_left _ _).trans ha))
          rw [h_eq2]
          have h_le := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun z => 1 - f (e.1, e.2.1) / f (z, e.2.1)) (a := a) (b := b) (C := M_g)
            fun z hz => by
              have hz_min : s_min ≤ z := (le_min ha hb).trans (uIoc_subset_uIcc hz).1
              have hfz := f_pos_of_pos hf (hs_min.trans_le hz_min) hi_e
              have h_f_ge : f (s_min, e.2.1) ≤ f (z, e.2.1) :=
                (hf.susceptible e.2.1 hi_e).monotoneOn hs_min.le (hs_min.trans_le hz_min).le hz_min
              have h_div_le : f (e.1, e.2.1) / f (z, e.2.1) ≤ M_g :=
                (div_le_div_of_nonneg_left hf_e.le hf_min_s h_f_ge).trans (le_max_left _ _)
              rw [Real.norm_eq_abs, abs_le]
              exact ⟨by linarith, by
                linarith [div_pos hf_e hfz, le_max_right (f (e.1, e.2.1) / f (s_min, e.2.1)) 1]⟩
          rw [Real.norm_eq_abs] at h_le
          have h_dt := hN n hn t ⟨by linarith [ht.1, K.horizon_pos], ht.2⟩
          have h_ds : |b - a| < δ_n := by
            simpa [Prod.dist_eq, Real.dist_eq, a, b] using (max_lt_iff.mp h_dt).1
          exact h_le.trans (mul_le_mul_of_nonneg_left h_ds.le hM_g.le)
        have h_Phi_diff : ∀ w₁ w₂ : ℝ, m_ir ≤ w₁ → m_ir ≤ w₂ → |Φ w₁ - Φ w₂| ≤ M_Φ * |w₁ - w₂| := by
          intro w₁ w₂ hw1 hw2
          have hw1_pos : 0 < w₁ := hm_ir.trans_le hw1
          have hw2_pos : 0 < w₂ := hm_ir.trans_le hw2
          have h_log1 : Real.log w₁ - Real.log w₂ ≤ |w₁ - w₂| / m_ir := by
            rw [← Real.log_div hw1_pos.ne' hw2_pos.ne']
            have h1 := Real.log_le_sub_one_of_pos (div_pos hw1_pos hw2_pos)
            have h2 : w₁ / w₂ - 1 = (w₁ - w₂) / w₂ := by field_simp [hw2_pos.ne']
            have h3 : (w₁ - w₂) / w₂ ≤ |w₁ - w₂| / m_ir :=
              (div_le_div_of_nonneg_right (le_abs_self (w₁ - w₂)) hw2_pos.le).trans
                (div_le_div_of_nonneg_left (abs_nonneg _) hm_ir hw2)
            linarith
          have h_log2 : Real.log w₂ - Real.log w₁ ≤ |w₁ - w₂| / m_ir := by
            rw [← Real.log_div hw2_pos.ne' hw1_pos.ne']
            have h1 := Real.log_le_sub_one_of_pos (div_pos hw2_pos hw1_pos)
            have h2 : w₂ / w₁ - 1 = (w₂ - w₁) / w₁ := by field_simp [hw1_pos.ne']
            have h3 : (w₂ - w₁) / w₁ ≤ |w₁ - w₂| / m_ir := by
              rw [abs_sub_comm]
              exact (div_le_div_of_nonneg_right (le_abs_self _) hw1_pos.le).trans
                (div_le_div_of_nonneg_left (abs_nonneg _) hm_ir hw1)
            linarith
          have h_log_abs : |Real.log w₁ - Real.log w₂| ≤ |w₁ - w₂| / m_ir :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          dsimp [Φ]
          calc |(w₁ - 1 - Real.log w₁) - (w₂ - 1 - Real.log w₂)|
              = |(w₁ - w₂) - (Real.log w₁ - Real.log w₂)| := by ring_nf
            _ ≤ |w₁ - w₂| + |Real.log w₁ - Real.log w₂| := abs_sub _ _
            _ ≤ |w₁ - w₂| + |w₁ - w₂| / m_ir := by linarith
            _ = M_Φ * |w₁ - w₂| := by dsimp [M_Φ]; ring
        have h_dt := hN n hn t ⟨by linarith [ht.1, K.horizon_pos], ht.2⟩
        have h_di : |(x (↑(φ n) + 2 * K.h + t)).2.1 - (y t).2.1| < δ_n := by
          simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_dt).2).1
        have h_dr : |(x (↑(φ n) + 2 * K.h + t)).2.2 - (y t).2.2| < δ_n := by
          simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_dt).2).2
        have h_vi_d : |e.2.1 * Φ ((x (↑(φ n) + 2 * K.h + t)).2.1 / e.2.1) -
            e.2.1 * Φ ((y t).2.1 / e.2.1)| ≤ e.2.1 * (M_Φ / e.2.1) * δ_n := by
          rw [← mul_sub, abs_mul, abs_of_pos hi_e]
          have hw1 : m_ir ≤ (x (↑(φ n) + 2 * K.h + t)).2.1 / e.2.1 :=
            (min_le_left _ _).trans (div_le_div_of_nonneg_right
              (hi_lb _ (h_ge_Kh t ⟨by linarith [ht.1, K.horizon_pos], ht.2⟩)) hi_e.le)
          have hw2 : m_ir ≤ (y t).2.1 / e.2.1 :=
            (min_le_left _ _).trans (div_le_div_of_nonneg_right
              (hy_lb t ⟨by linarith [ht.1, K.horizon_pos], ht.2⟩).2.1 hi_e.le)
          have hP := h_Phi_diff _ _ hw1 hw2
          rw [show (x (↑(φ n) + 2 * K.h + t)).2.1 / e.2.1 - (y t).2.1 / e.2.1 =
            ((x (↑(φ n) + 2 * K.h + t)).2.1 - (y t).2.1) / e.2.1 by field_simp [hi_e.ne'],
            abs_div, abs_of_pos hi_e] at hP
          have hP' := hP.trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right h_di.le hi_e.le) hM_Φ.le)
          calc e.2.1 * |Φ ((x (↑(φ n) + 2 * K.h + t)).2.1 / e.2.1) - Φ ((y t).2.1 / e.2.1)|
              ≤ e.2.1 * (M_Φ * (δ_n / e.2.1)) := mul_le_mul_of_nonneg_left hP' hi_e.le
            _ = e.2.1 * (M_Φ / e.2.1) * δ_n := by ring
        have h_vr_d : |(p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x (↑(φ n) + 2 * K.h + t)).2.2 / e.2.2) -
            (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((y t).2.2 / e.2.2)| ≤
            (p.δ / (p.μ + p.δ)) * e.2.2 * (M_Φ / e.2.2) * δ_n := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg p.relapse_nonneg h_ex.le)
            hr_e.le)]
          have hw1 : m_ir ≤ (x (↑(φ n) + 2 * K.h + t)).2.2 / e.2.2 :=
            (min_le_right _ _).trans (div_le_div_of_nonneg_right
              (hr_lb _ (h_ge_Kh t ⟨by linarith [ht.1, K.horizon_pos], ht.2⟩)) hr_e.le)
          have hw2 : m_ir ≤ (y t).2.2 / e.2.2 :=
            (min_le_right _ _).trans (div_le_div_of_nonneg_right
              (hy_lb t ⟨by linarith [ht.1, K.horizon_pos], ht.2⟩).2.2 hr_e.le)
          have hP := h_Phi_diff _ _ hw1 hw2
          rw [show (x (↑(φ n) + 2 * K.h + t)).2.2 / e.2.2 - (y t).2.2 / e.2.2 =
            ((x (↑(φ n) + 2 * K.h + t)).2.2 - (y t).2.2) / e.2.2 by field_simp [hr_e.ne'],
            abs_div, abs_of_pos hr_e] at hP
          have hP' := hP.trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right h_dr.le hr_e.le) hM_Φ.le)
          calc (p.δ / (p.μ + p.δ)) * e.2.2 *
                |Φ ((x (↑(φ n) + 2 * K.h + t)).2.2 / e.2.2) - Φ ((y t).2.2 / e.2.2)|
              ≤ (p.δ / (p.μ + p.δ)) * e.2.2 * (M_Φ * (δ_n / e.2.2)) :=
                mul_le_mul_of_nonneg_left hP' (mul_nonneg (div_nonneg p.relapse_nonneg h_ex.le)
                  hr_e.le)
            _ = (p.δ / (p.μ + p.δ)) * e.2.2 * (M_Φ / e.2.2) * δ_n := by ring
        have h_vd_d : |(p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
              ∫ u in (t - τ)..t, Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1)) -
            (p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
              ∫ u in (t - τ)..t, Φ ((y u).2.1 / e.2.1))| ≤
            p.β * f (e.1, e.2.1) * K.h * (M_Φ / e.2.1) * δ_n := by
          have h_vd_eq : (p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
                ∫ u in (t - τ)..t, Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1)) -
              (p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
                ∫ u in (t - τ)..t, Φ ((y u).2.1 / e.2.1)) =
              (p.β * f (e.1, e.2.1)) * ((∫ τ in (0 : ℝ)..K.h, K.density τ *
                ∫ u in (t - τ)..t, Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1)) -
                (∫ τ in (0 : ℝ)..K.h, K.density τ *
                  ∫ u in (t - τ)..t, Φ ((y u).2.1 / e.2.1))) := by ring
          rw [h_vd_eq, abs_mul, abs_of_nonneg (mul_nonneg p.transmission_pos.le hf_e.le)]
          have hx_c : ContinuousOn (fun u => x (↑(φ n) + 2 * K.h + u)) (Icc (-K.h) (2 * K.h + 1)) :=
            hx.1.1.comp (continuousOn_const.add continuousOn_id)
              fun u hu => Set.mem_Ici.mpr (by linarith [hu.1, K.horizon_pos])
          have h_Φ_xn : ContinuousOn (fun u => Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1))
              (Icc (-K.h) (2 * K.h + 1)) :=
            Φ_continuousOn.comp (((continuous_fst.comp continuous_snd).continuousOn.comp hx_c
              (mapsTo_univ _ _)).div_const _) fun u hu =>
              div_pos (hi_min.trans_le (hi_lb _ (h_ge_Kh u hu))) hi_e
          have h_Φ_y : ContinuousOn (fun u => Φ ((y u).2.1 / e.2.1)) (Icc (-K.h) (2 * K.h + 1)) :=
            Φ_continuousOn.comp (((continuous_fst.comp continuous_snd).continuousOn.comp hy_cont
              (mapsTo_univ _ _)).div_const _) fun u hu =>
              div_pos (hi_min.trans_le (hy_lb u hu).2.1) hi_e
          have h_in_c : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc (-K.h) (2 * K.h + 1)) →
              ContinuousOn (fun τ => ∫ u in (t - τ)..t, g u) (Icc 0 K.h) :=
            fun g hg => continuousOn_delay_integral_at g (-K.h) (2 * K.h + 1) t K.h
              (by linarith [ht.1]) ht.2 K.horizon_pos.le hg
          have h_ic1 : IntervalIntegrable (fun τ => K.density τ *
              ∫ u in (t - τ)..t, Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1)) volume 0 K.h :=
            (K.continuousOn.mul (h_in_c _ h_Φ_xn)).intervalIntegrable_of_Icc
              (μ := volume) K.horizon_pos.le
          have h_ic2 : IntervalIntegrable (fun τ => K.density τ *
              ∫ u in (t - τ)..t, Φ ((y u).2.1 / e.2.1)) volume 0 K.h :=
            (K.continuousOn.mul (h_in_c _ h_Φ_y)).intervalIntegrable_of_Icc
              (μ := volume) K.horizon_pos.le
          rw [← intervalIntegral.integral_sub h_ic1 h_ic2]
          have h_nrm := intervalIntegral.norm_integral_le_integral_norm
            (μ := volume) (f := fun τ => (K.density τ * ∫ u in (t - τ)..t,
              Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1)) -
              (K.density τ * ∫ u in (t - τ)..t, Φ ((y u).2.1 / e.2.1))) K.horizon_pos.le
          rw [Real.norm_eq_abs] at h_nrm
          have h_c_sub : ContinuousOn (fun τ => (K.density τ * ∫ u in (t - τ)..t,
              Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1)) -
              (K.density τ * ∫ u in (t - τ)..t, Φ ((y u).2.1 / e.2.1))) (Icc 0 K.h) := by
            have h1 : ContinuousOn (fun τ => K.density τ * ∫ u in (t - τ)..t,
                Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1)) (Icc 0 K.h) :=
              K.continuousOn.mul (h_in_c _ h_Φ_xn)
            have h2 : ContinuousOn (fun τ => K.density τ * ∫ u in (t - τ)..t,
                Φ ((y u).2.1 / e.2.1)) (Icc 0 K.h) :=
              K.continuousOn.mul (h_in_c _ h_Φ_y)
            exact h1.sub h2
          have h_ic_diff : IntervalIntegrable (fun τ => ‖(K.density τ * ∫ u in (t - τ)..t,
              Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1)) -
              (K.density τ * ∫ u in (t - τ)..t, Φ ((y u).2.1 / e.2.1))‖) volume 0 K.h :=
            h_c_sub.norm.intervalIntegrable_of_Icc (μ := volume) K.horizon_pos.le
          have h_mono : ∫ τ in (0 : ℝ)..K.h, ‖(K.density τ * ∫ u in (t - τ)..t,
              Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1)) -
              (K.density τ * ∫ u in (t - τ)..t, Φ ((y u).2.1 / e.2.1))‖ ≤
              ∫ τ in (0 : ℝ)..K.h, K.density τ * (K.h * (M_Φ / e.2.1) * δ_n) := by
            refine intervalIntegral.integral_mono_on K.horizon_pos.le h_ic_diff
              ((K.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume)
                K.horizon_pos.le) fun τ hτ => ?_
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (K.nonneg τ hτ)]
            refine mul_le_mul_of_nonneg_left ?_ (K.nonneg τ hτ)
            have h_in_sub := intervalIntegral.integral_sub (a := t - τ) (b := t)
              ((h_Φ_xn.mono (Icc_subset_Icc (by linarith [ht.1, hτ.2])
                ht.2)).intervalIntegrable_of_Icc
                (μ := volume) (by linarith [hτ.1]))
              ((h_Φ_y.mono (Icc_subset_Icc (by linarith [ht.1, hτ.2])
                ht.2)).intervalIntegrable_of_Icc
                (μ := volume) (by linarith [hτ.1]))
            rw [← h_in_sub]
            have h_le_u := intervalIntegral.norm_integral_le_of_norm_le_const
              (f := fun u => Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1) - Φ ((y u).2.1 / e.2.1))
              (a := t - τ) (b := t) (C := (M_Φ / e.2.1) * δ_n) fun u hu => by
                rw [uIoc_of_le (by linarith [hτ.1])] at hu
                have hu_α : u ∈ Icc (-K.h) (2 * K.h + 1) :=
                  ⟨by linarith [ht.1, hu.1, hτ.2], by linarith [hu.2, ht.2]⟩
                have h_du := hN n hn u hu_α
                have h_di_u : |(x (↑(φ n) + 2 * K.h + u)).2.1 - (y u).2.1| < δ_n := by
                  simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp (max_lt_iff.mp h_du).2).1
                have hw1 : m_ir ≤ (x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1 :=
                  (min_le_left _ _).trans (div_le_div_of_nonneg_right
                    (hi_lb _ (h_ge_Kh u hu_α)) hi_e.le)
                have hw2 : m_ir ≤ (y u).2.1 / e.2.1 :=
                  (min_le_left _ _).trans (div_le_div_of_nonneg_right (hy_lb u hu_α).2.1 hi_e.le)
                have hP := h_Phi_diff _ _ hw1 hw2
                rw [show (x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1 - (y u).2.1 / e.2.1 =
                  ((x (↑(φ n) + 2 * K.h + u)).2.1 - (y u).2.1) / e.2.1 by field_simp [hi_e.ne'],
                  abs_div, abs_of_pos hi_e] at hP
                rw [Real.norm_eq_abs]
                calc |Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1) - Φ ((y u).2.1 / e.2.1)|
                    ≤ M_Φ * (δ_n / e.2.1) := hP.trans (mul_le_mul_of_nonneg_left
                        (div_le_div_of_nonneg_right h_di_u.le hi_e.le) hM_Φ.le)
                  _ = (M_Φ / e.2.1) * δ_n := by ring
            rw [Real.norm_eq_abs] at h_le_u
            calc |∫ u in (t - τ)..t, (Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1) -
                  Φ ((y u).2.1 / e.2.1))|
                ≤ (M_Φ / e.2.1) * δ_n * |t - (t - τ)| := h_le_u
              _ = (M_Φ / e.2.1) * δ_n * τ := by rw [sub_sub_cancel, abs_of_nonneg hτ.1]
              _ ≤ K.h * (M_Φ / e.2.1) * δ_n := by
                  nlinarith [hτ.2, mul_nonneg (div_nonneg hM_Φ.le hi_e.le) hδ_n.le]
          rw [intervalIntegral.integral_mul_const, K.normalized, one_mul] at h_mono
          calc p.β * f (e.1, e.2.1) * |∫ τ in (0 : ℝ)..K.h, (K.density τ * ∫ u in (t - τ)..t,
                Φ ((x (↑(φ n) + 2 * K.h + u)).2.1 / e.2.1)) -
                (K.density τ * ∫ u in (t - τ)..t, Φ ((y u).2.1 / e.2.1))|
              ≤ p.β * f (e.1, e.2.1) * (K.h * (M_Φ / e.2.1) * δ_n) :=
                mul_le_mul_of_nonneg_left (h_nrm.trans h_mono)
                  (mul_nonneg p.transmission_pos.le hf_e.le)
            _ = p.β * f (e.1, e.2.1) * K.h * (M_Φ / e.2.1) * δ_n := by ring
        rw [Real.dist_eq]
        dsimp [lyapEndemic]
        rw [gS_eq_integral f hf e hs_e hi_e (positive_invariant p K f hf x hx.1 hx.2.1 _
            (by linarith [h_ge_Kh t ⟨by linarith [ht.1, K.horizon_pos], ht.2⟩,
              K.horizon_pos])).1,
          gS_eq_integral f hf e hs_e hi_e
            (hy_pos t ⟨by linarith [ht.1, K.horizon_pos], ht.2⟩).1]
        have h_abs_4 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : ℝ,
            |(a1 + a2 + a3 + a4) - (b1 + b2 + b3 + b4)| ≤
              |a1 - b1| + |a2 - b2| + |a3 - b3| + |a4 - b4| := fun a1 a2 a3 a4 b1 b2 b3 b4 => by
          calc |(a1 + a2 + a3 + a4) - (b1 + b2 + b3 + b4)|
              = |((a1 - b1) + (a2 - b2)) + ((a3 - b3) + (a4 - b4))| := by ring_nf
            _ ≤ |(a1 - b1) + (a2 - b2)| + |(a3 - b3) + (a4 - b4)| := abs_add_le _ _
            _ ≤ |a1 - b1| + |a2 - b2| + (|a3 - b3| + |a4 - b4|) :=
                add_le_add (abs_add_le _ _) (abs_add_le _ _)
            _ = |a1 - b1| + |a2 - b2| + |a3 - b3| + |a4 - b4| := by ring
        have h_tot := (h_abs_4 _ _ _ _ _ _ _ _).trans (add_le_add (add_le_add (add_le_add
          h_gS_d h_vi_d) h_vr_d) h_vd_d)
        have h_sum_lt : C_lip * δ_n < ε := by
          have : C_lip * δ_n = ε / 2 := by dsimp [δ_n]; field_simp [hC_lip.ne']
          linarith
        have h_c_eq : C_lip * δ_n = M_g * δ_n + e.2.1 * (M_Φ / e.2.1) * δ_n +
            (p.δ / (p.μ + p.δ)) * e.2.2 * (M_Φ / e.2.2) * δ_n +
            p.β * f (e.1, e.2.1) * K.h * (M_Φ / e.2.1) * δ_n + δ_n := by
          dsimp [C_lip]; ring
        have h_lt_eps : M_g * δ_n + e.2.1 * (M_Φ / e.2.1) * δ_n +
            (p.δ / (p.μ + p.δ)) * e.2.2 * (M_Φ / e.2.2) * δ_n +
            p.β * f (e.1, e.2.1) * K.h * (M_Φ / e.2.1) * δ_n < ε := by
          linarith [h_sum_lt, h_c_eq, hδ_n]
        exact h_tot.trans_lt h_lt_eps
      simp_rw [h_eq_V] at h_lim1
      exact tendsto_nhds_unique h_lim2 h_lim1
    exact False.elim (h_ne0 (endemic_omega_limit_V_zero p K f hf e he V_inf
      y hy_cont hy_pos hy_deriv hy_V))
  -- Step 2: `V t → 0` implies `x t → e`
  have h_V_zero : Tendsto V atTop (𝓝 0) := by simpa [hV_inf_zero] using hV_lim
  have hs_lim : Tendsto (fun t => (x t).1) atTop (𝓝 e.1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ_S, hδ_S, hδ_S_spec⟩ := gS_coercive f hf e hs_e hi_e hε
    rw [Metric.tendsto_atTop] at h_V_zero
    obtain ⟨T, hT⟩ := h_V_zero δ_S hδ_S
    refine ⟨max T 0 + K.h, fun t ht => ?_⟩
    have ht_ge_Kh : K.h ≤ t := by linarith [le_max_right T 0]
    have ht_ge_T : T ≤ t - K.h := by linarith [le_max_left T 0]
    have h_Vt := hT (t - K.h) ht_ge_T
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (hV_nn (t - K.h) (by linarith [le_max_right T 0]))] at h_Vt
    have hpi := positive_invariant p K f hf x hx.1 hx.2.1 t (by linarith [K.horizon_pos])
    have h2_nn : 0 ≤ e.2.1 * Φ ((x t).2.1 / e.2.1) :=
      mul_nonneg hi_e.le (Φ_nonneg (div_pos hpi.2.1 hi_e))
    have h3_nn : 0 ≤ (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x t).2.2 / e.2.2) :=
      mul_nonneg (mul_nonneg (div_nonneg p.relapse_nonneg h_ex.le) hr_e.le)
        (Φ_nonneg (div_pos hpi.2.2.1 hr_e))
    have h4_nn : 0 ≤ p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
        ∫ u in (t - τ)..t, Φ ((x u).2.1 / e.2.1) := by
      refine mul_nonneg (mul_nonneg p.transmission_pos.le hf_e.le)
        (intervalIntegral.integral_nonneg K.horizon_pos.le fun τ hτ =>
          mul_nonneg (K.nonneg τ hτ) (intervalIntegral.integral_nonneg (by linarith [hτ.1])
            fun u hu => Φ_nonneg (div_pos (positive_invariant p K f hf x hx.1 hx.2.1 u
              (by linarith [ht_ge_Kh, hu.1, hτ.2])).2.1 hi_e)))
    have h_gS_lt : (∫ z in e.1..(x t).1, (1 - f (e.1, e.2.1) / f (z, e.2.1))) < δ_S := by
      dsimp [V, lyapEndemic] at h_Vt
      rw [show K.h + (t - K.h) = t by ring, gS_eq_integral f hf e hs_e hi_e hpi.1] at h_Vt
      linarith
    exact hδ_S_spec (x t).1 hpi.1 h_gS_lt
  have hi_lim : Tendsto (fun t => (x t).2.1) atTop (𝓝 e.2.1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ_Φ, hδ_Φ, hδ_Φ_spec⟩ := Phi_coercive (div_pos hε hi_e)
    rw [Metric.tendsto_atTop] at h_V_zero
    obtain ⟨T, hT⟩ := h_V_zero (e.2.1 * δ_Φ) (mul_pos hi_e hδ_Φ)
    refine ⟨max T 0 + K.h, fun t ht => ?_⟩
    have ht_ge_Kh : K.h ≤ t := by linarith [le_max_right T 0]
    have ht_ge_T : T ≤ t - K.h := by linarith [le_max_left T 0]
    have h_Vt := hT (t - K.h) ht_ge_T
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (hV_nn (t - K.h) (by linarith [le_max_right T 0]))] at h_Vt
    have hpi := positive_invariant p K f hf x hx.1 hx.2.1 t (by linarith [K.horizon_pos])
    have h_gS_nn : 0 ≤ ∫ z in e.1..(x t).1, (1 - f (e.1, e.2.1) / f (z, e.2.1)) :=
      gS_nonneg f hf e hs_e hi_e hpi.1
    have h3_nn : 0 ≤ (p.δ / (p.μ + p.δ)) * e.2.2 * Φ ((x t).2.2 / e.2.2) :=
      mul_nonneg (mul_nonneg (div_nonneg p.relapse_nonneg h_ex.le) hr_e.le)
        (Φ_nonneg (div_pos hpi.2.2.1 hr_e))
    have h4_nn : 0 ≤ p.β * f (e.1, e.2.1) * ∫ τ in (0 : ℝ)..K.h, K.density τ *
        ∫ u in (t - τ)..t, Φ ((x u).2.1 / e.2.1) := by
      refine mul_nonneg (mul_nonneg p.transmission_pos.le hf_e.le)
        (intervalIntegral.integral_nonneg K.horizon_pos.le fun τ hτ =>
          mul_nonneg (K.nonneg τ hτ) (intervalIntegral.integral_nonneg (by linarith [hτ.1])
            fun u hu => Φ_nonneg (div_pos (positive_invariant p K f hf x hx.1 hx.2.1 u
              (by linarith [ht_ge_Kh, hu.1, hτ.2])).2.1 hi_e)))
    have h_Φ_lt : Φ ((x t).2.1 / e.2.1) < δ_Φ := by
      have h_mul : e.2.1 * Φ ((x t).2.1 / e.2.1) < e.2.1 * δ_Φ := by
        dsimp [V, lyapEndemic] at h_Vt
        rw [show K.h + (t - K.h) = t by ring, gS_eq_integral f hf e hs_e hi_e hpi.1] at h_Vt
        linarith
      exact lt_of_mul_lt_mul_left h_mul hi_e.le
    have h_div := hδ_Φ_spec ((x t).2.1 / e.2.1) (div_pos hpi.2.1 hi_e) h_Φ_lt
    rw [show (x t).2.1 / e.2.1 - 1 = ((x t).2.1 - e.2.1) / e.2.1 by field_simp [hi_e.ne'],
      abs_div, abs_of_pos hi_e, div_lt_div_iff_of_pos_right hi_e] at h_div
    exact h_div
  have hr_lim : Tendsto (fun t => (x t).2.2) atTop (𝓝 e.2.2) :=
    endemic_hr_lim p K f e he x hx hi_lim
  exact hs_lim.prodMk_nhds (hi_lim.prodMk_nhds hr_lim)

end EndemicStability

/-- For any rates (`Rates`) and delay kernel (`Kernel`), let $f$ be an incidence function
(`IsIncidence`: the source's hypotheses (H1)–(H3), $C^1$ on the open quadrant and continuous on
the closed nonnegative quadrant). If the basic reproduction number $R_0$
(`reproductionNumber`) satisfies $R_0 > 1$, every equilibrium $e$ with all three compartments
strictly positive (`IsEndemic`) is globally asymptotically stable relative to the feasible
interior (`GloballyAsymptoticallyStable`). `existsUnique_endemic` states that there is exactly one
such equilibrium.

Source: Elazzouzi et al. (2019), §4.3, Theorem 4. -/
public theorem endemic_stable (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (hR : 1 < reproductionNumber p f) (e : State) (he : IsEndemic p f e) :
    GloballyAsymptoticallyStable p K f e :=
  (fun _ => ⟨endemic_lyapunov_stable p K f hf e he,
    fun x hx => endemic_attractive p K f hf e he x hx⟩) hR

end WantedExt.Biology.Epidemiology.SIRIDistributedDelayRelapseWanted
