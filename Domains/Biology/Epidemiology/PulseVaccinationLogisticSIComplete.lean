/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PulseVaccinationLogisticSI
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Global dynamics of the pulse-vaccinated SI model with logistic susceptibles

Proves all three theorems from `PulseVaccinationLogisticSIWanted` (Theorem A (3), (4), (5) of
Maurício de Carvalho and Rodrigues, arXiv:2312.02306v2 (2024)):

* `tendsto_diseaseFree_of_p₂_lt`: global convergence to `(𝒮, 0)` for `p₂(T) < p < p₁(T)`.
* `permanent_of_lt_p₂`: permanence with solution-independent bounds for `0 < p < p₂(T)`.
* `tendsto_endemic_of_p_eq_zero`: global convergence to `(S_c, (A - S_c) / β₀)` for `p = 0`.
-/

@[expose] public section

open Filter Topology Real Set MeasureTheory
open Domains.Biology.Epidemiology.PulseVaccinationLogisticSI
open MathlibExt.Biology.Dynamics.Logistic (logistic)

namespace WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted

/-! ### Basic properties of solutions, positivity, and logistic comparison -/

private lemma period_mem_Ico {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) :
    t ∈ Ico ((⌊t / T⌋₊ : ℝ) * T) (((⌊t / T⌋₊ : ℝ) + 1) * T) := by
  have h1 : (⌊t / T⌋₊ : ℝ) ≤ t / T := Nat.floor_le (div_nonneg ht hT.le)
  have h2 : t / T < (⌊t / T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
  exact ⟨(le_div_iff₀ hT).mp h1, (div_lt_iff₀ hT).mp h2⟩

private lemma hasDerivAt_exp_mul_sub (c a t : ℝ) :
    HasDerivAt (fun u => exp (c * (u - a))) (c * exp (c * (t - a))) t := by
  have h1 : HasDerivAt (fun u => c * (u - a)) c t := by
    have := ((hasDerivAt_id t).sub_const a).const_mul c
    simpa using this
  have h2 := h1.exp
  convert h2 using 1; ring

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun u => exp (c * u)) (c * exp (c * t)) t := by
  have h1 : HasDerivAt (fun u => c * u) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 := h1.exp
  convert h2 using 1; ring

private lemma integral_hasDerivAt_of_continuousOn {φ : ℝ → ℝ} {a b t : ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hab : a ≤ b) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun w => ∫ u in a..w, φ u) (φ t) t := by
  have hopen : ContinuousOn φ (Ioo a b) := hφ.mono Ioo_subset_Icc_self
  exact intervalIntegral.integral_hasDerivAt_right
    ((hφ.intervalIntegrable_of_Icc hab).mono_set (uIcc_subset_uIcc_left
      (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self ht)))
    (hopen.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hφ.continuousAt (Icc_mem_nhds ht.1 ht.2))

private lemma exists_S_ext {P : Params} {T p : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hT : 0 < T) (n : ℕ) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc ((n : ℝ) * T) ((n + 1) * T)) ∧
      (∀ t ∈ Ico ((n : ℝ) * T) ((n + 1) * T), f t = S t) ∧
      S ((n + 1) * T) = (1 - p) * f ((n + 1) * T) ∧
      (∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
        HasDerivAt f (f t * (P.A - f t) - P.β₀ * I t * f t) t) := by
  obtain ⟨L, hL, hSp⟩ := h.pulse_S n
  let a : ℝ := (n : ℝ) * T
  let b : ℝ := ((n : ℝ) + 1) * T
  have hab : a < b := by dsimp [a, b]; nlinarith
  let f : ℝ → ℝ := fun t => if t < b then S t else L
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases htb : t < b
    · by_cases hta : t = a
      · subst hta
        have heq : f =ᶠ[𝓝[Icc a b] a] S := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hab)] with u hu
          simp [f, Set.mem_Iio.mp hu]
        have hc : ContinuousWithinAt S (Icc a b) a :=
          (h.right_S n).mono Icc_subset_Ici_self
        have hfa : f a = S a := by simp [f, hab]
        rw [ContinuousWithinAt, hfa]
        exact hc.tendsto.congr' heq.symm
      · have ht_oo : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), htb⟩
        have heq : f =ᶠ[𝓝 t] S := by
          filter_upwards [Iio_mem_nhds htb] with u hu
          simp [f, Set.mem_Iio.mp hu]
        exact ((h.hasDerivAt_S n t ht_oo).continuousAt.congr heq.symm).continuousWithinAt
    · have hteq : t = b := le_antisymm ht.2 (le_of_not_gt htb)
      subst hteq
      rw [ContinuousWithinAt, show f b = L by simp [f]]
      have h1 : Tendsto f (𝓝[Iio b] b) (𝓝 L) := by
        refine hL.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hub : u < b := hu
        simp [f, hub]
      have h2 : Tendsto f (𝓝[Iic b] b) (𝓝 L) := by
        rw [← Set.Iio_union_right, nhdsWithin_union, tendsto_sup]
        refine ⟨h1, ?_⟩
        rw [nhdsWithin_singleton, tendsto_pure_left]
        intro s hs; simp [f, mem_of_mem_nhds hs]
      exact h2.mono_left (nhdsWithin_mono _ Icc_subset_Iic_self)
  · intro t ht; simp [f, b, ht.2]
  · change S b = (1 - p) * f b
    simp [f, hSp, b]
  · intro t ht
    have heq : f =ᶠ[𝓝 t] S := by
      filter_upwards [Iio_mem_nhds ht.2] with u hu
      simp [f, b, Set.mem_Iio.mp hu]
    have hft : f t = S t := by simp [f, b, ht.2]
    rw [hft]
    exact (h.hasDerivAt_S n t ht).congr_of_eventuallyEq heq

private lemma continuousOn_I_Icc {P : Params} {T p : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (n : ℕ) :
    ContinuousOn I (Icc ((n : ℝ) * T) ((n + 1) * T)) := by
  let a : ℝ := (n : ℝ) * T
  let b : ℝ := ((n : ℝ) + 1) * T
  intro t ht
  by_cases htb : t < b
  · by_cases hta : t = a
    · subst hta
      exact (h.right_I n).mono Icc_subset_Ici_self
    · exact (h.hasDerivAt_I n t
        ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), htb⟩).continuousAt.continuousWithinAt
  · have hteq : t = b := le_antisymm ht.2 (le_of_not_gt htb)
    subst hteq
    rw [ContinuousWithinAt]
    have h2 : Tendsto I (𝓝[Iic b] b) (𝓝 (I b)) := by
      rw [← Set.Iio_union_right, nhdsWithin_union, tendsto_sup]
      refine ⟨h.pulse_I n, ?_⟩
      rw [nhdsWithin_singleton, tendsto_pure_left]
      intro s hs; exact mem_of_mem_nhds hs
    exact h2.mono_left (nhdsWithin_mono _ Icc_subset_Iic_self)

private lemma continuousOn_I_Ici {P : Params} {T p : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hT : 0 < T) : ContinuousOn I (Ici 0) := by
  intro t ht
  have hmem := period_mem_Ico hT ht
  set n := ⌊t / T⌋₊
  by_cases h0 : t = (n : ℝ) * T
  · by_cases hn0 : n = 0
    · rw [h0, hn0, Nat.cast_zero, zero_mul]
      simpa using h.right_I 0
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have ht_k : t = ((k : ℝ) + 1) * T := by rw [h0, hk]; push_cast; ring
      have hleft : ContinuousWithinAt I (Iio t) t := by
        rw [ht_k, ContinuousWithinAt]
        exact h.pulse_I k
      have hright : ContinuousWithinAt I (Ioi t) t := by
        rw [h0, hk]; exact (h.right_I (k + 1)).mono Ioi_subset_Ici_self
      exact (continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩).continuousWithinAt
  · have ht_oo : t ∈ Ioo ((n : ℝ) * T) (((n : ℝ) + 1) * T) :=
      ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0), hmem.2⟩
    exact (h.hasDerivAt_I n t ht_oo).continuousAt.continuousWithinAt

private lemma S_pos_on_Ici {P : Params} {T p : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hβ : 0 ≤ P.β₀) (hT : 0 < T) (hp1 : p < 1)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hS0 : 0 < S 0) :
    ∀ t, 0 ≤ t → 0 < S t := by
  have hstep : ∀ n : ℕ, 0 < S (n * T) →
      (∀ t ∈ Ico ((n : ℝ) * T) ((n + 1) * T), 0 < S t) ∧ 0 < S ((n + 1) * T) := by
    intro n hn
    obtain ⟨f, hf_cont, hf_eq, hf_p, hf_deriv⟩ := exists_S_ext h hT n
    have hI_cont := continuousOn_I_Icc h n
    let a : ℝ := (n : ℝ) * T
    let b : ℝ := ((n : ℝ) + 1) * T
    have hab : a ≤ b := by dsimp [a, b]; nlinarith
    obtain ⟨MS, hMS⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    obtain ⟨MI, hMI⟩ := isCompact_Icc.exists_bound_of_continuousOn hI_cont
    let K : ℝ := |P.A| + MS + P.β₀ * MI + 1
    let g : ℝ → ℝ := fun t => f t * exp (K * t)
    have hg_cont : ContinuousOn g (Icc a b) :=
      hf_cont.mul (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hg_mono : MonotoneOn g (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hg_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact ((hf_deriv t ht).mul (hasDerivAt_exp_mul K t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt g (f t * exp (K * t) * (P.A - f t - P.β₀ * I t + K)) t := by
          have h1 := (hf_deriv t ht).mul (hasDerivAt_exp_mul K t)
          convert h1 using 1; ring
        rw [hd.deriv]
        have hf_nn : 0 ≤ f t := by
          rw [hf_eq t ⟨ht.1.le, ht.2⟩]
          exact hS t (le_trans (by dsimp [a]; positivity) ht.1.le)
        have hfb : f t ≤ MS := (le_abs_self _).trans (hMS t (Ioo_subset_Icc_self ht))
        have hIb : I t ≤ MI := (le_abs_self _).trans (hMI t (Ioo_subset_Icc_self ht))
        have hcoef : 0 ≤ P.A - f t - P.β₀ * I t + K := by
          have hA : -|P.A| ≤ P.A := neg_abs_le P.A
          have hβI : P.β₀ * I t ≤ P.β₀ * MI := mul_le_mul_of_nonneg_left hIb hβ
          dsimp [K]; linarith
        exact mul_nonneg (mul_nonneg hf_nn (exp_pos _).le) hcoef
    have hpos_f : ∀ t ∈ Icc a b, 0 < f t := by
      intro t ht
      have hge := hg_mono ⟨le_rfl, hab⟩ ht ht.1
      have hfa : f a = S a := hf_eq a ⟨le_rfl, by dsimp [a, b]; nlinarith⟩
      have hga : 0 < g a := mul_pos (hfa ▸ hn) (exp_pos _)
      exact pos_of_mul_pos_left (lt_of_lt_of_le hga hge) (exp_pos _).le
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [← hf_eq t ht]; exact hpos_f t (Ico_subset_Icc_self ht)
    · rw [hf_p]; exact mul_pos (sub_pos.mpr hp1) (hpos_f b ⟨hab, le_rfl⟩)
  have hgrid : ∀ n : ℕ, 0 < S (n * T) := by
    intro n
    induction n with
    | zero => simpa using hS0
    | succ k ih =>
      have := (hstep k ih).2
      push_cast; exact this
  intro t ht
  have hmem := period_mem_Ico hT ht
  exact (hstep ⌊t / T⌋₊ (hgrid ⌊t / T⌋₊)).1 t hmem

private lemma I_pos_on_Ici {P : Params} {T p : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hβ : 0 ≤ P.β₀) (hT : 0 < T)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hI0 : 0 < I 0) :
    ∀ t, 0 ≤ t → 0 < I t := by
  have hstep : ∀ n : ℕ, 0 < I (n * T) →
      ∀ t ∈ Icc ((n : ℝ) * T) ((n + 1) * T), 0 < I t := by
    intro n hn
    let a : ℝ := (n : ℝ) * T
    let b : ℝ := ((n : ℝ) + 1) * T
    let g : ℝ → ℝ := fun t => I t * exp ((P.σ + P.g) * t)
    have hg_cont : ContinuousOn g (Icc a b) :=
      (continuousOn_I_Icc h n).mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hg_mono : MonotoneOn g (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hg_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact ((h.hasDerivAt_I n t ht).mul
          (hasDerivAt_exp_mul (P.σ + P.g) t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt g (P.β₀ * I t * S t * exp ((P.σ + P.g) * t)) t := by
          have h1 := (h.hasDerivAt_I n t ht).mul (hasDerivAt_exp_mul (P.σ + P.g) t)
          convert h1 using 1; ring
        rw [hd.deriv]
        have ht0 : 0 ≤ t := le_trans (by dsimp [a]; positivity) ht.1.le
        exact mul_nonneg (mul_nonneg (mul_nonneg hβ (hI t ht0)) (hS t ht0)) (exp_pos _).le
    intro t ht
    have hge := hg_mono ⟨le_rfl, by dsimp [a, b]; nlinarith⟩ ht ht.1
    exact pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hn (exp_pos _)) hge) (exp_pos _).le
  have hgrid : ∀ n : ℕ, 0 < I (n * T) := by
    intro n
    induction n with
    | zero => simpa using hI0
    | succ k ih =>
      have := hstep k ih ((k + 1) * T) ⟨by nlinarith, le_rfl⟩
      push_cast; exact this
  intro t ht
  have hmem := period_mem_Ico hT ht
  exact hstep ⌊t / T⌋₊ (hgrid ⌊t / T⌋₊) t (Ico_subset_Icc_self hmem)

private lemma inv_logistic_eq {A x s : ℝ} (hA : 0 < A) (hx : 0 < x) (hs : 0 ≤ s) :
    (logistic A A x s)⁻¹ = 1 / A + exp (-(A * s)) * (x⁻¹ - 1 / A) := by
  have hden : 0 < A + x * (exp (A * s) - 1) := by
    have h1 : 1 ≤ exp (A * s) := one_le_exp (mul_nonneg hA.le hs)
    nlinarith
  rw [logistic, inv_div, exp_neg]
  field_simp [hA.ne', hx.ne', (exp_pos (A * s)).ne', hden.ne']
  ring

private lemma logistic_pos_of_pos {A x s : ℝ} (hA : 0 < A) (hx : 0 < x) (hs : 0 ≤ s) :
    0 < logistic A A x s := by
  have hden : 0 < A + x * (exp (A * s) - 1) := by
    have h1 : 1 ≤ exp (A * s) := one_le_exp (mul_nonneg hA.le hs)
    nlinarith
  rw [logistic]
  exact div_pos (mul_pos (mul_pos hA hx) (exp_pos _)) hden

private lemma logistic_mono_x {A x y s : ℝ} (hA : 0 < A) (hx : 0 < x) (hxy : x ≤ y) (hs : 0 ≤ s) :
    logistic A A x s ≤ logistic A A y s := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [← inv_le_inv₀ (logistic_pos_of_pos hA hy hs) (logistic_pos_of_pos hA hx hs),
    inv_logistic_eq hA hx hs, inv_logistic_eq hA hy hs]
  have hinv : y⁻¹ ≤ x⁻¹ := (inv_le_inv₀ hy hx).mpr hxy
  nlinarith [exp_pos (-(A * s))]

private lemma S_le_logistic_period {P : Params} {T p : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hA : 0 < P.A) (hβ : 0 ≤ P.β₀) (hT : 0 < T) (hp1 : p < 1)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0) (n : ℕ) :
    (∀ s ∈ Ico 0 T, S (n * T + s) ≤ logistic P.A P.A (S (n * T)) s) ∧
      S ((n + 1) * T) ≤ P.strobe T p (S (n * T)) := by
  have hSpos := S_pos_on_Ici h hβ hT hp1 hS hS0
  obtain ⟨f, hf_cont, hf_eq, hf_p, hf_deriv⟩ := exists_S_ext h hT n
  let a : ℝ := (n : ℝ) * T
  let b : ℝ := ((n : ℝ) + 1) * T
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hf_pos : ∀ t ∈ Icc a b, 0 < f t := by
    intro t ht
    by_cases htb : t < b
    · rw [hf_eq t ⟨ht.1, htb⟩]; exact hSpos t (le_trans (by dsimp [a]; positivity) ht.1)
    · have hteq : t = b := le_antisymm ht.2 (le_of_not_gt htb)
      subst hteq
      have hSb : 0 < S b := hSpos b (by dsimp [b]; positivity)
      rw [hf_p] at hSb
      exact pos_of_mul_pos_right hSb (sub_pos.mpr hp1).le
  let g : ℝ → ℝ := fun t => (f t)⁻¹ * exp (P.A * (t - a)) - exp (P.A * (t - a)) / P.A
  have hg_cont : ContinuousOn g (Icc a b) := by
    have h1 := hf_cont.inv₀ (fun t ht => (hf_pos t ht).ne')
    have h2 : ContinuousOn (fun t => exp (P.A * (t - a))) (Icc a b) :=
      (continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    exact (h1.mul h2).sub (h2.div_const P.A)
  have hg_mono : MonotoneOn g (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have he := hasDerivAt_exp_mul_sub P.A a t
      have hi := (hf_deriv t ht).inv (hf_pos t (Ioo_subset_Icc_self ht)).ne'
      exact ((hi.mul he).sub (he.div_const P.A)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hft := (hf_pos t (Ioo_subset_Icc_self ht)).ne'
      have he := hasDerivAt_exp_mul_sub P.A a t
      have hi := (hf_deriv t ht).inv hft
      have hd : HasDerivAt g (P.β₀ * I t / f t * exp (P.A * (t - a))) t := by
        have h1 := (hi.mul he).sub (he.div_const P.A)
        convert h1 using 1
        simp only [Pi.inv_apply]
        field_simp [hft, hA.ne']
        ring
      rw [hd.deriv]
      have ht0 : 0 ≤ t := le_trans (by dsimp [a]; positivity) ht.1.le
      exact mul_nonneg (div_nonneg (mul_nonneg hβ (hI t ht0))
        (hf_pos t (Ioo_subset_Icc_self ht)).le) (exp_pos _).le
  have hle_f : ∀ s ∈ Icc 0 T, f (a + s) ≤ logistic P.A P.A (S a) s := by
    intro s hs
    have hmem : a + s ∈ Icc a b := ⟨by linarith [hs.1], by dsimp [a, b]; linarith [hs.2]⟩
    have hge := hg_mono ⟨le_rfl, hab.le⟩ hmem (by linarith [hs.1])
    have hfa : f a = S a := hf_eq a ⟨le_rfl, hab⟩
    have hSa : 0 < S a := hfa ▸ hf_pos a ⟨le_rfl, hab.le⟩
    have hinv : (logistic P.A P.A (S a) s)⁻¹ ≤ (f (a + s))⁻¹ := by
      rw [inv_logistic_eq hA hSa hs.1]
      dsimp [g] at hge
      simp only [sub_self, mul_zero, exp_zero, mul_one, add_sub_cancel_left, hfa] at hge
      have h1 := mul_le_mul_of_nonneg_left hge (exp_pos (-(P.A * s))).le
      have h2 : exp (-(P.A * s)) * ((f (a + s))⁻¹ * exp (P.A * s) - exp (P.A * s) / P.A) =
          (f (a + s))⁻¹ - 1 / P.A := by
        rw [mul_sub, ← mul_assoc, mul_comm (exp (-(P.A * s))) (f (a + s))⁻¹, mul_assoc,
          ← exp_add, show -(P.A * s) + P.A * s = 0 by ring, exp_zero, mul_one, ← mul_div_assoc,
          ← exp_add, show -(P.A * s) + P.A * s = 0 by ring, exp_zero]
      linarith
    exact (inv_le_inv₀ (logistic_pos_of_pos hA hSa hs.1) (hf_pos (a + s) hmem)).mp hinv
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [← hf_eq (a + s) ⟨by linarith [hs.1], by dsimp [a, b]; linarith [hs.2]⟩]
    exact hle_f s (Ico_subset_Icc_self hs)
  · have hT_le := hle_f T ⟨hT.le, le_rfl⟩
    have hab' : a + T = b := by dsimp [a, b]; ring
    rw [hab'] at hT_le
    rw [hf_p]
    have hst : P.strobe T p (S a) = (1 - p) * logistic P.A P.A (S a) T := by
      rw [Params.strobe, logistic]; ring
    rw [hst]
    exact mul_le_mul_of_nonneg_left hT_le (sub_pos.mpr hp1).le

private lemma logistic_le_S_period {P : Params} {T p η : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hβ : 0 ≤ P.β₀) (hT : 0 < T) (hp1 : p < 1)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hS0 : 0 < S 0)
    (hA' : 0 < P.A - P.β₀ * η) (n : ℕ)
    (hIη : ∀ t ∈ Icc ((n : ℝ) * T) ((n + 1) * T), I t ≤ η) :
    let A' := P.A - P.β₀ * η
    let P' : Params := ⟨A', P.β₀, P.σ, P.g⟩
    (∀ s ∈ Ico 0 T, logistic A' A' (S (n * T)) s ≤ S (n * T + s)) ∧
      P'.strobe T p (S (n * T)) ≤ S ((n + 1) * T) := by
  intro A' P'
  have hSpos := S_pos_on_Ici h hβ hT hp1 hS hS0
  obtain ⟨f, hf_cont, hf_eq, hf_p, hf_deriv⟩ := exists_S_ext h hT n
  let a : ℝ := (n : ℝ) * T
  let b : ℝ := ((n : ℝ) + 1) * T
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hf_pos : ∀ t ∈ Icc a b, 0 < f t := by
    intro t ht
    by_cases htb : t < b
    · rw [hf_eq t ⟨ht.1, htb⟩]; exact hSpos t (le_trans (by dsimp [a]; positivity) ht.1)
    · have hteq : t = b := le_antisymm ht.2 (le_of_not_gt htb)
      subst hteq
      have hSb : 0 < S b := hSpos b (by dsimp [b]; positivity)
      rw [hf_p] at hSb
      exact pos_of_mul_pos_right hSb (sub_pos.mpr hp1).le
  let g : ℝ → ℝ := fun t => (f t)⁻¹ * exp (A' * (t - a)) - exp (A' * (t - a)) / A'
  have hg_cont : ContinuousOn g (Icc a b) := by
    have h1 := hf_cont.inv₀ (fun t ht => (hf_pos t ht).ne')
    have h2 : ContinuousOn (fun t => exp (A' * (t - a))) (Icc a b) :=
      (continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    exact (h1.mul h2).sub (h2.div_const A')
  have hg_anti : AntitoneOn g (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have he := hasDerivAt_exp_mul_sub A' a t
      have hi := (hf_deriv t ht).inv (hf_pos t (Ioo_subset_Icc_self ht)).ne'
      exact ((hi.mul he).sub (he.div_const A')).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hft := (hf_pos t (Ioo_subset_Icc_self ht)).ne'
      have he := hasDerivAt_exp_mul_sub A' a t
      have hi := (hf_deriv t ht).inv hft
      have hd : HasDerivAt g (P.β₀ * (I t - η) / f t * exp (A' * (t - a))) t := by
        have h1 := (hi.mul he).sub (he.div_const A')
        convert h1 using 1
        dsimp [A']
        field_simp [hft, hA'.ne']
        ring
      rw [hd.deriv]
      have hIt : I t - η ≤ 0 := sub_nonpos.mpr (hIη t (Ioo_subset_Icc_self ht))
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ hIt)
          (hf_pos t (Ioo_subset_Icc_self ht)).le) (exp_pos _).le
  have hge_f : ∀ s ∈ Icc 0 T, logistic A' A' (S a) s ≤ f (a + s) := by
    intro s hs
    have hmem : a + s ∈ Icc a b := ⟨by linarith [hs.1], by dsimp [a, b]; linarith [hs.2]⟩
    have hle := hg_anti ⟨le_rfl, hab.le⟩ hmem (by linarith [hs.1])
    have hfa : f a = S a := hf_eq a ⟨le_rfl, hab⟩
    have hSa : 0 < S a := hfa ▸ hf_pos a ⟨le_rfl, hab.le⟩
    have hinv : (f (a + s))⁻¹ ≤ (logistic A' A' (S a) s)⁻¹ := by
      rw [inv_logistic_eq hA' hSa hs.1]
      dsimp [g] at hle
      simp only [sub_self, mul_zero, exp_zero, mul_one, add_sub_cancel_left, hfa] at hle
      have h1 := mul_le_mul_of_nonneg_left hle (exp_pos (-(A' * s))).le
      have h2 : exp (-(A' * s)) * ((f (a + s))⁻¹ * exp (A' * s) - exp (A' * s) / A') =
          (f (a + s))⁻¹ - 1 / A' := by
        rw [mul_sub, ← mul_assoc, mul_comm (exp (-(A' * s))) (f (a + s))⁻¹, mul_assoc,
          ← exp_add, show -(A' * s) + A' * s = 0 by ring, exp_zero, mul_one, ← mul_div_assoc,
          ← exp_add, show -(A' * s) + A' * s = 0 by ring, exp_zero]
      linarith
    exact (inv_le_inv₀ (hf_pos (a + s) hmem) (logistic_pos_of_pos hA' hSa hs.1)).mp hinv
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [← hf_eq (a + s) ⟨by linarith [hs.1], by dsimp [a, b]; linarith [hs.2]⟩]
    exact hge_f s (Ico_subset_Icc_self hs)
  · have hT_ge := hge_f T ⟨hT.le, le_rfl⟩
    have hab' : a + T = b := by dsimp [a, b]; ring
    rw [hab'] at hT_ge
    rw [hf_p]
    have hst : P'.strobe T p (S a) = (1 - p) * logistic A' A' (S a) T := by
      rw [Params.strobe, logistic]; dsimp [P']; ring
    rw [hst]
    exact mul_le_mul_of_nonneg_left hT_ge (sub_pos.mpr hp1).le

/-! ### Exact affine dynamics of `1 / strobe` and uniform convergence to `diseaseFree` -/

private lemma strobe_pos {P : Params} {T p x : ℝ} (hA : 0 < P.A) (hT : 0 < T) (hp1 : p < 1)
    (hx : 0 < x) : 0 < P.strobe T p x := by
  have hE : 1 < exp (P.A * T) := by simpa using exp_lt_exp.mpr (mul_pos hA hT)
  have hden : 0 < x * (exp (P.A * T) - 1) + P.A := by nlinarith
  rw [Params.strobe]
  exact div_pos (mul_pos (mul_pos (mul_pos hA hx) (sub_pos.mpr hp1)) (exp_pos _)) hden

private lemma inv_strobe_sub {P : Params} {T p x : ℝ} (hA : 0 < P.A) (hT : 0 < T)
    (hp1 : p < P.p₁ T) (hx : 0 < x) :
    (P.strobe T p x)⁻¹ - (P.fixedPoint T p)⁻¹ =
      ((1 - p) * exp (P.A * T))⁻¹ * (x⁻¹ - (P.fixedPoint T p)⁻¹) := by
  have hp_lt1 : p < 1 := lt_trans hp1 P.p₁_lt_one
  have hxstar : 0 < P.fixedPoint T p := (P.fixedPoint_pos_iff hA hT).mpr hp1
  have hE : 1 < exp (P.A * T) := by simpa using exp_lt_exp.mpr (mul_pos hA hT)
  have hden : 0 < x * (exp (P.A * T) - 1) + P.A := by nlinarith
  have h1 : (P.strobe T p x)⁻¹ =
      ((1 - p) * exp (P.A * T))⁻¹ * x⁻¹ +
        (exp (P.A * T) - 1) / (P.A * (1 - p) * exp (P.A * T)) := by
    rw [Params.strobe, inv_div]
    field_simp [hA.ne', hx.ne', (sub_pos.mpr hp_lt1).ne', (exp_pos (P.A * T)).ne', hden.ne']
    ring
  have hfix : P.strobe T p (P.fixedPoint T p) = P.fixedPoint T p :=
    (P.strobe_eq_self_iff hA hT hxstar.le).mpr (Or.inr rfl)
  have h2 : (P.fixedPoint T p)⁻¹ =
      ((1 - p) * exp (P.A * T))⁻¹ * (P.fixedPoint T p)⁻¹ +
        (exp (P.A * T) - 1) / (P.A * (1 - p) * exp (P.A * T)) := by
    have hden' : 0 < P.fixedPoint T p * (exp (P.A * T) - 1) + P.A := by nlinarith
    conv_lhs => rw [← hfix]
    rw [Params.strobe, inv_div]
    field_simp [hA.ne', hxstar.ne', (sub_pos.mpr hp_lt1).ne', (exp_pos (P.A * T)).ne', hden'.ne']
    ring
  linarith

private lemma strobe_mono {P : Params} {T p x y : ℝ} (hA : 0 < P.A) (hT : 0 < T)
    (hp1 : p < 1) (hx : 0 < x) (hxy : x ≤ y) : P.strobe T p x ≤ P.strobe T p y := by
  have hst : ∀ z, P.strobe T p z = (1 - p) * logistic P.A P.A z T := fun z => by
    rw [Params.strobe, logistic]; ring
  rw [hst x, hst y]
  exact mul_le_mul_of_nonneg_left (logistic_mono_x hA hx hxy hT.le) (sub_pos.mpr hp1).le

private lemma strobe_iterate_pos {P : Params} {T p x : ℝ} (hA : 0 < P.A) (hT : 0 < T)
    (hp1 : p < 1) (hx : 0 < x) (k : ℕ) : 0 < (P.strobe T p)^[k] x := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact strobe_pos hA hT hp1 ih

private lemma inv_strobe_iterate_sub {P : Params} {T p x : ℝ} (hA : 0 < P.A) (hT : 0 < T)
    (hp1 : p < P.p₁ T) (hx : 0 < x) (k : ℕ) :
    ((P.strobe T p)^[k] x)⁻¹ - (P.fixedPoint T p)⁻¹ =
      (((1 - p) * exp (P.A * T))⁻¹) ^ k * (x⁻¹ - (P.fixedPoint T p)⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      inv_strobe_sub hA hT hp1 (strobe_iterate_pos hA hT (lt_trans hp1 P.p₁_lt_one) hx k),
      ih, pow_succ']
    ring

private lemma strobe_contraction_lt_one {P : Params} {T p : ℝ} (hp1 : p < P.p₁ T) :
    ((1 - p) * exp (P.A * T))⁻¹ < 1 := by
  have hmul : 1 < (1 - p) * exp (P.A * T) := by
    rw [Params.p₁, exp_neg] at hp1
    have hexp := exp_pos (P.A * T)
    have h1 : (exp (P.A * T))⁻¹ < 1 - p := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 hexp
    rwa [inv_mul_cancel₀ hexp.ne'] at h2
  exact inv_lt_one_of_one_lt₀ hmul

private lemma diseaseFree_bounds {P : Params} {T p : ℝ} (hA : 0 < P.A) (hT : 0 < T)
    (hp0 : 0 ≤ p) (hp1 : p < P.p₁ T) :
    ∀ t : ℝ, P.fixedPoint T p ≤ P.diseaseFree T p t ∧ P.diseaseFree T p t ≤ P.A := by
  have hxstar : 0 < P.fixedPoint T p := (P.fixedPoint_pos_iff hA hT).mpr hp1
  have hE : 1 < exp (P.A * T) := by simpa using exp_lt_exp.mpr (mul_pos hA hT)
  have hnum : 0 < exp (P.A * T) * (1 - p) - 1 := by
    rw [P.fixedPoint_eq hA hT] at hxstar
    exact (mul_pos_iff_of_pos_left hA).mp ((div_pos_iff_of_pos_right (sub_pos.mpr hE)).mp hxstar)
  intro t
  have hfl : 0 ≤ t - ⌊t / T⌋ * T ∧ t - ⌊t / T⌋ * T < T := by
    have h1 : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le (t / T)
    have h2 : t / T < (⌊t / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    exact ⟨by nlinarith [(le_div_iff₀ hT).mp h1], by nlinarith [(div_lt_iff₀ hT).mp h2]⟩
  have hexp_le : exp (P.A * (T - (t - ⌊t / T⌋ * T))) ≤ exp (P.A * T) :=
    exp_le_exp.mpr (by nlinarith [hfl.1])
  have hden_pos : 0 < exp (P.A * T) * (1 - p) - 1 + p * exp (P.A * (T - (t - ⌊t / T⌋ * T))) := by
    nlinarith [exp_pos (P.A * (T - (t - ⌊t / T⌋ * T)))]
  constructor
  · rw [P.fixedPoint_eq hA hT, Params.diseaseFree]
    have hden_le : exp (P.A * T) * (1 - p) - 1 + p * exp (P.A * (T - (t - ⌊t / T⌋ * T))) ≤
        exp (P.A * T) - 1 := by
      have : p * exp (P.A * (T - (t - ⌊t / T⌋ * T))) ≤ p * exp (P.A * T) :=
        mul_le_mul_of_nonneg_left hexp_le hp0
      linarith
    exact div_le_div_of_nonneg_left (mul_pos hA hnum).le hden_pos hden_le
  · rw [Params.diseaseFree, div_le_iff₀ hden_pos]
    have h0 : 0 ≤ P.A * (p * exp (P.A * (T - (t - ⌊t / T⌋ * T)))) :=
      mul_nonneg hA.le (mul_nonneg hp0 (exp_pos _).le)
    linarith

private lemma eventually_S_le_diseaseFree_add {P : Params} {T p : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hA : 0 < P.A) (hβ : 0 ≤ P.β₀) (hT : 0 < T)
    (hp0 : 0 ≤ p) (hp1 : p < P.p₁ T) (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hS0 : 0 < S 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, S t ≤ P.diseaseFree T p t + ε := by
  have hp_lt1 : p < 1 := lt_trans hp1 P.p₁_lt_one
  have hxstar : 0 < P.fixedPoint T p := (P.fixedPoint_pos_iff hA hT).mpr hp1
  have hSpos := S_pos_on_Ici h hβ hT hp_lt1 hS hS0
  have hiter : ∀ n : ℕ, S (n * T) ≤ (P.strobe T p)^[n] (S 0) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 := (S_le_logistic_period h hA hβ hT hp_lt1 hS hI hS0 k).2
      have h2 := strobe_mono hA hT hp_lt1 (hSpos (k * T) (by positivity)) ih
      push_cast; exact le_trans h1 h2
  let q : ℝ := ((1 - p) * exp (P.A * T))⁻¹
  have hq0 : 0 < q := inv_pos.mpr (mul_pos (sub_pos.mpr hp_lt1) (exp_pos _))
  have hq1 : q < 1 := strobe_contraction_lt_one hp1
  have hlim : Tendsto (fun n : ℕ => q ^ n * |(S 0)⁻¹ - (P.fixedPoint T p)⁻¹|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const
      |(S 0)⁻¹ - (P.fixedPoint T p)⁻¹|
  let δ : ℝ := min (1 / (2 * P.A)) (ε / (2 * P.A ^ 2))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  filter_upwards [eventually_ge_atTop ((N : ℝ) * T)] with t ht
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hmem := period_mem_Ico hT ht0
  set n := ⌊t / T⌋₊
  have hNn : N ≤ n := by
    have : (N : ℝ) * T < ((n : ℝ) + 1) * T := lt_of_le_of_lt ht hmem.2
    have : (N : ℝ) < (n : ℝ) + 1 := lt_of_mul_lt_mul_right this hT.le
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  let s : ℝ := t - (n : ℝ) * T
  have hs : s ∈ Ico 0 T := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have ht_eq : (n : ℝ) * T + s = t := by dsimp [s]; ring
  have hSn_le := hiter n
  have hxn_pos := strobe_iterate_pos hA hT hp_lt1 hS0 n
  have hS_le_log : S t ≤ logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s := by
    rw [← ht_eq]
    exact le_trans ((S_le_logistic_period h hA hβ hT hp_lt1 hS hI hS0 n).1 s hs)
      (logistic_mono_x hA (hSpos (n * T) (by positivity)) hSn_le hs.1)
  have hdf_eq : P.diseaseFree T p t = logistic P.A P.A (P.fixedPoint T p) s := by
    rw [← ht_eq]
    exact P.diseaseFree_eq_logistic hA hT hp0 hp_lt1 n hs
  have hdf_le_A : P.diseaseFree T p t ≤ P.A := (diseaseFree_bounds hA hT hp0 hp1 t).2
  have hdf_pos : 0 < P.diseaseFree T p t :=
    lt_of_lt_of_le hxstar (diseaseFree_bounds hA hT hp0 hp1 t).1
  have hinv_diff :
      |(logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s)⁻¹ - (P.diseaseFree T p t)⁻¹| < δ := by
    rw [hdf_eq, inv_logistic_eq hA hxn_pos hs.1, inv_logistic_eq hA hxstar hs.1]
    have hsub : (1 / P.A + exp (-(P.A * s)) * (((P.strobe T p)^[n] (S 0))⁻¹ - 1 / P.A)) -
        (1 / P.A + exp (-(P.A * s)) * ((P.fixedPoint T p)⁻¹ - 1 / P.A)) =
        exp (-(P.A * s)) * (q ^ n * ((S 0)⁻¹ - (P.fixedPoint T p)⁻¹)) := by
      rw [← inv_strobe_iterate_sub hA hT hp1 hS0 n]; ring
    rw [hsub, abs_mul, abs_of_pos (exp_pos _), abs_mul, abs_of_pos (pow_pos hq0 n)]
    have hexp_le : exp (-(P.A * s)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hs.1])
    calc exp (-(P.A * s)) * (q ^ n * |(S 0)⁻¹ - (P.fixedPoint T p)⁻¹|)
        ≤ 1 * (q ^ n * |(S 0)⁻¹ - (P.fixedPoint T p)⁻¹|) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ < δ := by simpa using hN n hNn
  have hlog_pos := logistic_pos_of_pos hA hxn_pos hs.1
  have hlog_le_2A : logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s ≤ 2 * P.A := by
    have h1 : (P.diseaseFree T p t)⁻¹ - δ ≤ (logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s)⁻¹ := by
      linarith [(abs_lt.mp hinv_diff).1]
    have h2 : 1 / (2 * P.A) ≤ (P.diseaseFree T p t)⁻¹ - δ := by
      have hA_inv : 1 / P.A ≤ (P.diseaseFree T p t)⁻¹ := by
        rw [one_div]; exact (inv_le_inv₀ hA hdf_pos).mpr hdf_le_A
      have hδ1 : δ ≤ 1 / (2 * P.A) := min_le_left _ _
      have : 1 / P.A - 1 / (2 * P.A) = 1 / (2 * P.A) := by field_simp [hA.ne']; ring
      linarith
    have h3 : (2 * P.A)⁻¹ ≤ (logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s)⁻¹ := by
      rw [← one_div]; linarith
    exact (inv_le_inv₀ (by positivity) hlog_pos).mp h3
  have hdiff_le : logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s - P.diseaseFree T p t ≤ ε := by
    have h1 : logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s - P.diseaseFree T p t =
        logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s * P.diseaseFree T p t *
          ((P.diseaseFree T p t)⁻¹ - (logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s)⁻¹) := by
      field_simp [hlog_pos.ne', hdf_pos.ne']
    rw [h1]
    have h2 : (P.diseaseFree T p t)⁻¹ - (logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s)⁻¹ ≤ δ := by
      linarith [(abs_lt.mp hinv_diff).1]
    have h3 : logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s * P.diseaseFree T p t ≤
        2 * P.A ^ 2 := by nlinarith
    have h4 : δ ≤ ε / (2 * P.A ^ 2) := min_le_right _ _
    have h5 : (2 * P.A ^ 2) * δ ≤ ε := by
      have := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 * P.A ^ 2 by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    by_cases hsign : 0 ≤ (P.diseaseFree T p t)⁻¹ - (logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s)⁻¹
    · calc logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s * P.diseaseFree T p t *
            ((P.diseaseFree T p t)⁻¹ - (logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s)⁻¹)
          ≤ (2 * P.A ^ 2) * δ := mul_le_mul h3 h2 hsign (by positivity)
        _ ≤ ε := h5
    · push Not at hsign
      have hneg : logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s * P.diseaseFree T p t *
          ((P.diseaseFree T p t)⁻¹ - (logistic P.A P.A ((P.strobe T p)^[n] (S 0)) s)⁻¹) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos hlog_pos hdf_pos).le hsign.le
      linarith
  linarith

private lemma S_ge_strobe_iterate_of_I_le {P : Params} {T p η c₀ : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hβ : 0 ≤ P.β₀) (hT : 0 < T) (hp1 : p < 1)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hS0 : 0 < S 0)
    (hA' : 0 < P.A - P.β₀ * η) (hc₀ : 0 < c₀) (n₀ k : ℕ)
    (hSn₀ : c₀ ≤ S (n₀ * T))
    (hIη : ∀ t ∈ Icc ((n₀ : ℝ) * T) (((n₀ : ℝ) + k) * T), I t ≤ η) :
    let P' : Params := ⟨P.A - P.β₀ * η, P.β₀, P.σ, P.g⟩
    ∀ m ≤ k, (P'.strobe T p)^[m] c₀ ≤ S (((n₀ + m : ℕ) : ℝ) * T) := by
  intro P' m
  induction m with
  | zero => intro _; simpa using hSn₀
  | succ m ih =>
    intro hm
    have h1 := ih (Nat.le_of_succ_le hm)
    have hIstep : ∀ t ∈ Icc (((n₀ + m : ℕ) : ℝ) * T) (((n₀ + m : ℕ) + 1) * T), I t ≤ η := by
      intro t ht
      apply hIη t
      refine ⟨le_trans (by push_cast; nlinarith) ht.1, le_trans ht.2 ?_⟩
      have hmk : ((m : ℝ) + 1) ≤ k := by exact_mod_cast hm
      push_cast; nlinarith
    have hstep := (logistic_le_S_period h hβ hT hp1 hS hS0 hA' (n₀ + m) hIstep).2
    have hmono := strobe_mono (P := P') hA' hT hp1
      (strobe_iterate_pos (P := P') hA' hT hp1 hc₀ m) h1
    rw [Function.iterate_succ_apply']
    have heq : (((n₀ + (m + 1) : ℕ) : ℝ) * T) = (((n₀ + m : ℕ) : ℝ) + 1) * T := by
      push_cast; ring
    rw [heq]
    exact le_trans hmono hstep

private lemma I_period_le_of_S_le {P : Params} {T p : ℝ} {S I U : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hβ : 0 ≤ P.β₀) (hT : 0 < T)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (n : ℕ)
    (hU_cont : ContinuousOn U (Icc ((n : ℝ) * T) ((n + 1) * T)))
    (hSU : ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T), S t ≤ U t) :
    I ((n + 1) * T) ≤
      I (n * T) * exp (∫ t in ((n : ℝ) * T)..((n + 1) * T), (P.β₀ * U t - (P.σ + P.g))) := by
  let a : ℝ := (n : ℝ) * T
  let b : ℝ := ((n : ℝ) + 1) * T
  have hab : a ≤ b := by dsimp [a, b]; nlinarith
  let φ : ℝ → ℝ := fun t => P.β₀ * U t - (P.σ + P.g)
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    (continuousOn_const.mul hU_cont).sub continuousOn_const
  let F : ℝ → ℝ := fun t => ∫ u in a..t, φ u
  have hF_cont : ContinuousOn F (Icc a b) := by
    have hint : IntegrableOn φ (uIcc a b) volume := by
      rw [uIcc_of_le hab]; exact hφ_cont.integrableOn_Icc
    have := intervalIntegral.continuousOn_primitive_interval hint
    rwa [uIcc_of_le hab] at this
  let g : ℝ → ℝ := fun t => I t * exp (-F t)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (continuousOn_I_Icc h n).mul (continuous_exp.comp_continuousOn hF_cont.neg)
  have hg_anti : AntitoneOn g (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have hFd := integral_hasDerivAt_of_continuousOn hφ_cont hab ht
      exact ((h.hasDerivAt_I n t ht).mul hFd.neg.exp).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hFd := integral_hasDerivAt_of_continuousOn hφ_cont hab ht
      have hd : HasDerivAt g (P.β₀ * (S t - U t) * I t * exp (-F t)) t := by
        have h1 := (h.hasDerivAt_I n t ht).mul hFd.neg.exp
        convert h1 using 1; dsimp [φ]; ring
      rw [hd.deriv]
      have ht0 : 0 ≤ t := le_trans (by dsimp [a]; positivity) ht.1.le
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.mpr (hSU t ht))) (hI t ht0))
        (exp_pos _).le
  have hle := hg_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [g, F] at hle
  simp only [intervalIntegral.integral_same, neg_zero, exp_zero, mul_one] at hle
  have h1 := mul_le_mul_of_nonneg_right hle (exp_pos (∫ u in a..b, φ u)).le
  rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h1

private lemma I_period_ge_of_S_ge {P : Params} {T p : ℝ} {S I L : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hβ : 0 ≤ P.β₀) (hT : 0 < T)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (n : ℕ)
    (hL_cont : ContinuousOn L (Icc ((n : ℝ) * T) ((n + 1) * T)))
    (hLS : ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T), L t ≤ S t) :
    I (n * T) * exp (∫ t in ((n : ℝ) * T)..((n + 1) * T), (P.β₀ * L t - (P.σ + P.g))) ≤
      I ((n + 1) * T) := by
  let a : ℝ := (n : ℝ) * T
  let b : ℝ := ((n : ℝ) + 1) * T
  have hab : a ≤ b := by dsimp [a, b]; nlinarith
  let φ : ℝ → ℝ := fun t => P.β₀ * L t - (P.σ + P.g)
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    (continuousOn_const.mul hL_cont).sub continuousOn_const
  let F : ℝ → ℝ := fun t => ∫ u in a..t, φ u
  have hF_cont : ContinuousOn F (Icc a b) := by
    have hint : IntegrableOn φ (uIcc a b) volume := by
      rw [uIcc_of_le hab]; exact hφ_cont.integrableOn_Icc
    have := intervalIntegral.continuousOn_primitive_interval hint
    rwa [uIcc_of_le hab] at this
  let g : ℝ → ℝ := fun t => I t * exp (-F t)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (continuousOn_I_Icc h n).mul (continuous_exp.comp_continuousOn hF_cont.neg)
  have hg_mono : MonotoneOn g (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have hFd := integral_hasDerivAt_of_continuousOn hφ_cont hab ht
      exact ((h.hasDerivAt_I n t ht).mul hFd.neg.exp).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hFd := integral_hasDerivAt_of_continuousOn hφ_cont hab ht
      have hd : HasDerivAt g (P.β₀ * (S t - L t) * I t * exp (-F t)) t := by
        have h1 := (h.hasDerivAt_I n t ht).mul hFd.neg.exp
        convert h1 using 1; dsimp [φ]; ring
      rw [hd.deriv]
      have ht0 : 0 ≤ t := le_trans (by dsimp [a]; positivity) ht.1.le
      exact mul_nonneg (mul_nonneg (mul_nonneg hβ (sub_nonneg.mpr (hLS t ht))) (hI t ht0))
        (exp_pos _).le
  have hge := hg_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [g, F] at hge
  simp only [intervalIntegral.integral_same, neg_zero, exp_zero, mul_one] at hge
  have h1 := mul_le_mul_of_nonneg_right hge (exp_pos (∫ u in a..b, φ u)).le
  rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h1

private lemma logistic_intervalIntegral_eq_diseaseFree {P : Params} {T p : ℝ}
    (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) (n : ℕ) :
    ∫ t in ((n : ℝ) * T)..((n + 1) * T), logistic P.A P.A (P.fixedPoint T p) (t - n * T) =
      P.A * T + log (1 - p) := by
  rw [← P.intervalIntegral_diseaseFree hA hT hp0 hp1]
  have h1 : ∫ t in ((n : ℝ) * T)..((n + 1) * T),
      logistic P.A P.A (P.fixedPoint T p) (t - n * T) =
      ∫ s in (0 : ℝ)..T, logistic P.A P.A (P.fixedPoint T p) s := by
    simp [add_mul, intervalIntegral.integral_comp_sub_right]
  rw [h1]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s ∂volume, s ≠ T := by rw [ae_iff]; simp
  filter_upwards [hne] with s hs hmem
  rw [uIoc_of_le hT.le] at hmem
  have hs_ico : s ∈ Ico 0 T := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hs⟩
  have h2 := P.diseaseFree_eq_logistic hA hT hp0 hp1 0 hs_ico
  simp only [Nat.cast_zero, zero_mul, zero_add] at h2
  exact h2.symm

private lemma continuousOn_logistic_piece {P : Params} {T p : ℝ}
    (hA : 0 < P.A) (hT : 0 < T) (hp1 : p < P.p₁ T) (n : ℕ) :
    ContinuousOn (fun t => logistic P.A P.A (P.fixedPoint T p) (t - n * T))
      (Icc ((n : ℝ) * T) ((n + 1) * T)) := by
  have hxstar : 0 < P.fixedPoint T p := (P.fixedPoint_pos_iff hA hT).mpr hp1
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (continuous_const.mul (continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
  · exact (continuous_const.add (continuous_const.mul
      ((continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).sub
        continuous_const))).continuousOn
  · intro t ht
    have h1 : 1 ≤ exp (P.A * (t - (n : ℝ) * T)) :=
      one_le_exp (mul_nonneg hA.le (sub_nonneg.mpr ht.1))
    linarith [mul_nonneg hxstar.le (sub_nonneg.mpr h1)]

/-! ### Theorem A (3): global convergence to the disease-free periodic solution -/

private lemma tendsto_I_zero_of_p₂_lt (P : Params) {T p : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) (hc : P.criticalLevel < P.A) (hT : 0 < T)
    (hp₂ : P.p₂ T < p) (hp₁ : p < P.p₁ T) {S I : ℝ → ℝ} (h : P.IsSolution T p S I)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0) :
    Tendsto I atTop (𝓝 0) := by
  have hp0 : 0 < p := lt_trans (P.p₂_pos hT hc) hp₂
  have hp_lt1 : p < 1 := lt_trans hp₁ P.p₁_lt_one
  have hRp_lt : P.pulseReproductionNumber T p < 1 :=
    (P.pulseReproductionNumber_lt_one_iff hA hβ hσg hT hp0.le hp_lt1).mpr hp₂
  have hint_neg : P.β₀ * (P.A * T + log (1 - p)) - (P.σ + P.g) * T < 0 := by
    rw [Params.pulseReproductionNumber, P.intervalIntegral_diseaseFree hA hT hp0.le hp_lt1,
      Params.criticalLevel] at hRp_lt
    have hpos : 0 < (P.σ + P.g) / P.β₀ * T := mul_pos (div_pos hσg hβ) hT
    rw [one_div_mul_eq_div, div_lt_one hpos] at hRp_lt
    have hmul := mul_lt_mul_of_pos_left hRp_lt hβ
    have : P.β₀ * ((P.σ + P.g) / P.β₀ * T) = (P.σ + P.g) * T := by field_simp [hβ.ne']
    linarith
  let δ : ℝ := -(P.β₀ * (P.A * T + log (1 - p)) - (P.σ + P.g) * T) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let ε₀ : ℝ := δ / (P.β₀ * T)
  have hε₀ : 0 < ε₀ := div_pos hδ (mul_pos hβ hT)
  have hS_upper := eventually_S_le_diseaseFree_add h hA hβ.le hT hp0.le hp₁ hS hI hS0 hε₀
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hS_upper
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max T₀ 0 / T)
  have hN₀T : max T₀ 0 < (N₀ : ℝ) * T := (div_lt_iff₀ hT).mp hN₀
  have hI_step : ∀ n ≥ N₀, I ((n + 1) * T) ≤ I (n * T) * exp (-δ) := by
    intro n hn
    let U : ℝ → ℝ := fun t => logistic P.A P.A (P.fixedPoint T p) (t - n * T) + ε₀
    have hU_cont : ContinuousOn U (Icc ((n : ℝ) * T) ((n + 1) * T)) :=
      (continuousOn_logistic_piece hA hT hp₁ n).add continuousOn_const
    have hSU : ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T), S t ≤ U t := by
      intro t ht
      have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) (le_trans hN₀T.le (le_trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hT.le) ht.1.le))
      have h1 := hT₀ t htT₀
      have hdf : P.diseaseFree T p t = logistic P.A P.A (P.fixedPoint T p) (t - n * T) := by
        have := P.diseaseFree_eq_logistic hA hT hp0.le hp_lt1 n
          (s := t - n * T) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simpa [add_sub_cancel] using this
      rwa [hdf] at h1
    have hper := I_period_le_of_S_le h hβ.le hT hI n hU_cont hSU
    have hint_eq : ∫ t in ((n : ℝ) * T)..((n + 1) * T), (P.β₀ * U t - (P.σ + P.g)) = -δ := by
      have hsub : ∀ t, P.β₀ * U t - (P.σ + P.g) =
          P.β₀ * logistic P.A P.A (P.fixedPoint T p) (t - n * T) +
            (P.β₀ * ε₀ - (P.σ + P.g)) := fun t => by dsimp [U]; ring
      simp_rw [hsub]
      have hint1 : IntervalIntegrable (fun t => P.β₀ *
          logistic P.A P.A (P.fixedPoint T p) (t - n * T)) volume ((n : ℝ) * T) ((n + 1) * T) :=
        ((continuousOn_logistic_piece hA hT hp₁ n).const_mul P.β₀).intervalIntegrable_of_Icc
          (by nlinarith)
      rw [intervalIntegral.integral_add hint1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul,
        logistic_intervalIntegral_eq_diseaseFree hA hT hp0.le hp_lt1 n,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      have hlen : ((n : ℝ) + 1) * T - (n : ℝ) * T = T := by ring
      rw [hlen]
      dsimp [ε₀, δ]
      field_simp [hβ.ne', hT.ne']
      ring
    rwa [hint_eq] at hper
  have hI_pow : ∀ k : ℕ, I (((N₀ + k : ℕ) : ℝ) * T) ≤ I (N₀ * T) * exp (-δ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hI_step (N₀ + k) (Nat.le_add_right N₀ k)
      have heq : (((N₀ + (k + 1) : ℕ) : ℝ) * T) = (((N₀ + k : ℕ) : ℝ) + 1) * T := by
        push_cast; ring
      rw [heq, pow_succ]
      exact le_trans h1 (by nlinarith [exp_pos (-δ)])
  have hI_within : ∀ n ≥ N₀, ∀ t ∈ Ico ((n : ℝ) * T) ((n + 1) * T),
      I t ≤ I (n * T) * exp (P.β₀ * (P.A + ε₀) * T) := by
    intro n hn t ht
    let a : ℝ := (n : ℝ) * T
    let b : ℝ := ((n : ℝ) + 1) * T
    let M : ℝ := P.β₀ * (P.A + ε₀)
    let g : ℝ → ℝ := fun u => I u * exp (-M * (u - a))
    have hg_cont : ContinuousOn g (Icc a b) :=
      (continuousOn_I_Icc h n).mul
        (continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hg_anti : AntitoneOn g (Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hg_cont ?_ ?_
      · intro u hu
        rw [interior_Icc] at hu
        exact ((h.hasDerivAt_I n u hu).mul
          (hasDerivAt_exp_mul_sub (-M) a u)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hd : HasDerivAt g ((P.β₀ * S u - (P.σ + P.g) - M) * I u * exp (-M * (u - a))) u := by
          have h1 := (h.hasDerivAt_I n u hu).mul (hasDerivAt_exp_mul_sub (-M) a u)
          convert h1 using 1; ring
        rw [hd.deriv]
        have huT₀ : T₀ ≤ u := le_trans (le_max_left _ _) (le_trans hN₀T.le (le_trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hT.le) hu.1.le))
        have hSu : S u ≤ P.A + ε₀ := by
          linarith [hT₀ u huT₀, (diseaseFree_bounds hA hT hp0.le hp₁ u).2]
        have hu0 : 0 ≤ u := le_trans (by dsimp [a]; positivity) hu.1.le
        have hneg : P.β₀ * S u - (P.σ + P.g) - M ≤ 0 := by dsimp [M]; nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg (hI u hu0))
          (exp_pos _).le
    have hle := hg_anti ⟨le_rfl, by dsimp [a, b]; nlinarith⟩ (Ico_subset_Icc_self ht) ht.1
    dsimp [g] at hle
    simp only [sub_self, mul_zero, exp_zero, mul_one] at hle
    have h1 := mul_le_mul_of_nonneg_right hle (exp_pos (M * (t - a))).le
    rw [mul_assoc, ← exp_add, show -M * (t - a) + M * (t - a) = 0 by ring, exp_zero, mul_one] at h1
    have hexp_le : exp (M * (t - a)) ≤ exp (M * T) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp [a, b] at ht ⊢; linarith [ht.2])
        (by dsimp [M]; positivity))
    exact le_trans h1 (mul_le_mul_of_nonneg_left hexp_le (hI (n * T) (by positivity)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hexp_lt1 : exp (-δ) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
  have hlim_pow : Tendsto (fun k : ℕ =>
      (I (N₀ * T) * exp (P.β₀ * (P.A + ε₀) * T)) * exp (-δ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-δ)).le hexp_lt1).const_mul
      (I (N₀ * T) * exp (P.β₀ * (P.A + ε₀) * T))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim_pow.eventually (gt_mem_nhds hε))
  refine ⟨((N₀ + K : ℕ) : ℝ) * T, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hmem := period_mem_Ico hT ht0
  set n := ⌊t / T⌋₊
  have hge : N₀ + K ≤ n := by
    have : ((N₀ + K : ℕ) : ℝ) * T < ((n : ℝ) + 1) * T := lt_of_le_of_lt ht hmem.2
    have : ((N₀ + K : ℕ) : ℝ) < (n : ℝ) + 1 := lt_of_mul_lt_mul_right this hT.le
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N₀ K) hge)
  have hKk : K ≤ k := by omega
  change t ∈ Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T) at hmem
  rw [hk] at hmem
  have h1 := hI_within (N₀ + k) (Nat.le_add_right N₀ k) t hmem
  have h2 := hI_pow k
  have h3 : I t ≤ (I (N₀ * T) * exp (P.β₀ * (P.A + ε₀) * T)) * exp (-δ) ^ k := by
    calc I t ≤ I (((N₀ + k : ℕ) : ℝ) * T) * exp (P.β₀ * (P.A + ε₀) * T) := h1
      _ ≤ (I (N₀ * T) * exp (-δ) ^ k) * exp (P.β₀ * (P.A + ε₀) * T) :=
          mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ = (I (N₀ * T) * exp (P.β₀ * (P.A + ε₀) * T)) * exp (-δ) ^ k := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hI t ht0)]
  exact lt_of_le_of_lt h3 (hK k hKk)

private lemma logistic_inv_sub_lt {A A' x fpA fpA' T s δ' : ℝ}
    (hA : 0 < A) (hA' : 0 < A') (hA'_le : A' ≤ A) (hx : 0 < x) (hfpA : 0 < fpA)
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hδ' : 0 < δ')
    (hx_close : x⁻¹ - fpA'⁻¹ < δ')
    (herr : |A'⁻¹ - A⁻¹| + |fpA'⁻¹ - fpA⁻¹| + |A' - A| * T * fpA⁻¹ < δ') :
    (logistic A' A' x s)⁻¹ - (logistic A A fpA s)⁻¹ < 2 * δ' := by
  rw [inv_logistic_eq hA' hx hs0, inv_logistic_eq hA hfpA hs0]
  have hexp_le1 : exp (-(A' * s)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hsplit : (1 / A' + exp (-(A' * s)) * (x⁻¹ - 1 / A')) -
      (1 / A + exp (-(A * s)) * (fpA⁻¹ - 1 / A)) =
      (1 - exp (-(A' * s))) * (A'⁻¹ - A⁻¹) +
        exp (-(A' * s)) * (x⁻¹ - fpA'⁻¹) +
        exp (-(A' * s)) * (fpA'⁻¹ - fpA⁻¹) +
        (exp (-(A' * s)) - exp (-(A * s))) * (fpA⁻¹ - A⁻¹) := by
    simp only [one_div]; ring
  rw [hsplit]
  have hterm1 : (1 - exp (-(A' * s))) * (A'⁻¹ - A⁻¹) ≤ |A'⁻¹ - A⁻¹| :=
    le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hexp_le1))
      (by nlinarith [exp_pos (-(A' * s)), abs_nonneg (A'⁻¹ - A⁻¹)])
  have hterm2 : exp (-(A' * s)) * (x⁻¹ - fpA'⁻¹) < δ' :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hx_close (exp_pos _)) (by nlinarith [hexp_le1])
  have hterm3 : exp (-(A' * s)) * (fpA'⁻¹ - fpA⁻¹) ≤ |fpA'⁻¹ - fpA⁻¹| :=
    le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le)
      (by nlinarith [hexp_le1, abs_nonneg (fpA'⁻¹ - fpA⁻¹)])
  have hdiff_exp : exp (-(A' * s)) - exp (-(A * s)) ≤ |A' - A| * T := by
    have hmul : exp (-(A' * s)) - exp (-(A * s)) =
        exp (-(A' * s)) * (1 - exp (-((A - A') * s))) := by
      rw [mul_sub, mul_one, ← exp_add]; congr 2; ring
    rw [hmul]
    have hle_lin : 1 - exp (-((A - A') * s)) ≤ (A - A') * s := by
      linarith [add_one_le_exp (-((A - A') * s))]
    have h1' : exp (-(A' * s)) * (1 - exp (-((A - A') * s))) ≤ (A - A') * s :=
      le_trans (mul_le_mul_of_nonneg_left hle_lin (exp_pos _).le)
        (by nlinarith [hexp_le1, mul_nonneg (sub_nonneg.mpr hA'_le) hs0])
    have h2' : A - A' = |A' - A| := by rw [abs_of_nonpos (by linarith : A' - A ≤ 0)]; ring
    calc exp (-(A' * s)) * (1 - exp (-((A - A') * s)))
        ≤ (A - A') * s := h1'
      _ = |A' - A| * s := by rw [h2']
      _ ≤ |A' - A| * T := mul_le_mul_of_nonneg_left hsT (abs_nonneg _)
  have hterm4 : (exp (-(A' * s)) - exp (-(A * s))) * (fpA⁻¹ - A⁻¹) ≤ |A' - A| * T * fpA⁻¹ := by
    have h1' : fpA⁻¹ - A⁻¹ ≤ fpA⁻¹ := by linarith [inv_pos.mpr hA]
    have h2' : 0 ≤ exp (-(A' * s)) - exp (-(A * s)) :=
      sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
    exact le_trans (mul_le_mul_of_nonneg_left h1' h2')
      (mul_le_mul_of_nonneg_right hdiff_exp (inv_pos.mpr hfpA).le)
  linarith

/-- **Theorem A (3): global convergence to the disease-free periodic solution.** For
`A, β₀, σ + g, T > 0`, `S_c < A` and `p₂(T) < p < p₁(T)`, every solution `(S, I)` that is
nonnegative on `[0, ∞)` and has `S(0) > 0` satisfies `S(t) - 𝒮(t) → 0` and `I(t) → 0` as `t → ∞`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Theorem A (3), and
Section 9. -/
theorem tendsto_diseaseFree_of_p₂_lt (P : Params) {T p : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) (hc : P.criticalLevel < P.A) (hT : 0 < T)
    (hp₂ : P.p₂ T < p) (hp₁ : p < P.p₁ T) {S I : ℝ → ℝ} (h : P.IsSolution T p S I)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0) :
    Tendsto (fun t => S t - P.diseaseFree T p t) atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) := by
  have hp0 : 0 < p := lt_trans (P.p₂_pos hT hc) hp₂
  have hp_lt1 : p < 1 := lt_trans hp₁ P.p₁_lt_one
  have hI_tendsto := tendsto_I_zero_of_p₂_lt P hA hβ hσg hc hT hp₂ hp₁ h hS hI hS0
  refine ⟨?_, hI_tendsto⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hSpos := S_pos_on_Ici h hβ.le hT hp_lt1 hS hS0
  let fp : ℝ → ℝ := fun a => a * (exp (a * T) * (1 - p) - 1) / (exp (a * T) - 1)
  have hfp_cont : ContinuousAt fp P.A := by
    have hE : 1 < exp (P.A * T) := by simpa using exp_lt_exp.mpr (mul_pos hA hT)
    have hne : exp (P.A * T) - 1 ≠ 0 := (sub_pos.mpr hE).ne'
    fun_prop (disch := assumption)
  have hfp_eq : fp P.A = P.fixedPoint T p := (P.fixedPoint_eq hA hT).symm
  have hfp_pos : 0 < fp P.A := hfp_eq ▸ (P.fixedPoint_pos_iff hA hT).mpr hp₁
  have hp1_cont : ContinuousAt (fun a : ℝ => 1 - exp (-(a * T))) P.A := by fun_prop
  let δ' : ℝ := ε / (4 * P.A ^ 2)
  have hδ' : 0 < δ' := by positivity
  let err : ℝ → ℝ := fun a =>
    |a⁻¹ - P.A⁻¹| + |(fp a)⁻¹ - (fp P.A)⁻¹| + |a - P.A| * T * (fp P.A)⁻¹
  have herr_cont : ContinuousAt err P.A := by
    have ha : ContinuousAt (fun a : ℝ => a⁻¹) P.A := continuousAt_inv₀ hA.ne'
    have hb : ContinuousAt (fun a : ℝ => (fp a)⁻¹) P.A := hfp_cont.inv₀ hfp_pos.ne'
    exact (((ha.sub continuousAt_const).abs).add ((hb.sub continuousAt_const).abs)).add
      ((((continuousAt_id.sub continuousAt_const).abs).mul continuousAt_const).mul
        continuousAt_const)
  have herr0 : err P.A = 0 := by simp [err]
  have hA_nhds : ∀ᶠ a in 𝓝 P.A, 0 < a ∧ p < 1 - exp (-(a * T)) ∧ 0 < fp a ∧ err a < δ' := by
    filter_upwards [lt_mem_nhds hA, hp1_cont.eventually (lt_mem_nhds hp₁),
      hfp_cont.eventually (lt_mem_nhds hfp_pos),
      herr_cont.eventually (gt_mem_nhds (by rw [herr0]; exact hδ'))] with a h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hA_nhds
  let η : ℝ := r / (2 * P.β₀)
  have hη : 0 < η := div_pos hr (by positivity)
  let A' : ℝ := P.A - P.β₀ * η
  have hdistA' : dist A' P.A < r := by
    rw [Real.dist_eq, show A' - P.A = -(P.β₀ * η) by dsimp [A']; ring, abs_neg,
      abs_of_pos (mul_pos hβ hη)]
    dsimp [η]; field_simp [hβ.ne']; linarith
  obtain ⟨hA', hp1', _, herrA'⟩ := hball hdistA'
  let P' : Params := ⟨A', P.β₀, P.σ, P.g⟩
  have hfp_P' : P'.fixedPoint T p = fp A' := P'.fixedPoint_eq hA' hT
  have hA'_le : A' ≤ P.A := by dsimp [A']; nlinarith
  have hI_ev : ∀ᶠ t in atTop, I t ≤ η := by
    filter_upwards [hI_tendsto.eventually (Metric.ball_mem_nhds 0 hη),
      eventually_ge_atTop (0 : ℝ)] with t ht ht0
    have h1 : dist (I t) 0 < η := Metric.mem_ball.mp ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hI t ht0)] at h1
    exact h1.le
  have hS_up_ev := eventually_S_le_diseaseFree_add h hA hβ.le hT hp0.le hp₁ hS hI hS0
    (half_pos hε)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hI_ev.and hS_up_ev)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max T₁ 0 / T)
  have hN₁T : max T₁ 0 < (N₁ : ℝ) * T := (div_lt_iff₀ hT).mp hN₁
  let c₀ : ℝ := S (N₁ * T)
  have hc₀ : 0 < c₀ := hSpos (N₁ * T) (by positivity)
  let q' : ℝ := ((1 - p) * exp (A' * T))⁻¹
  have hq'0 : 0 < q' := inv_pos.mpr (mul_pos (sub_pos.mpr hp_lt1) (exp_pos _))
  have hq'1 : q' < 1 := strobe_contraction_lt_one (P := P') hp1'
  have hlim' : Tendsto (fun k : ℕ => q' ^ k * |c₀⁻¹ - (P'.fixedPoint T p)⁻¹|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq'0.le hq'1).mul_const
      |c₀⁻¹ - (P'.fixedPoint T p)⁻¹|
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim'.eventually (gt_mem_nhds hδ'))
  refine ⟨((N₁ + K : ℕ) : ℝ) * T, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hmem := period_mem_Ico hT ht0
  set n := ⌊t / T⌋₊
  have hge : N₁ + K ≤ n := by
    have : ((N₁ + K : ℕ) : ℝ) * T < ((n : ℝ) + 1) * T := lt_of_le_of_lt ht hmem.2
    have : ((N₁ + K : ℕ) : ℝ) < (n : ℝ) + 1 := lt_of_mul_lt_mul_right this hT.le
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N₁ K) hge)
  have hKk : K ≤ k := by omega
  change t ∈ Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T) at hmem
  rw [hk] at hmem
  have htT₁ : T₁ ≤ t := le_trans (le_max_left _ _) (le_trans hN₁T.le (le_trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right N₁ K) hT.le) ht))
  have hS_up : S t - P.diseaseFree T p t < ε := by linarith [(hT₁ t htT₁).2]
  have hI_on : ∀ u ∈ Icc ((N₁ : ℝ) * T) (((N₁ : ℝ) + ((k + 1 : ℕ) : ℝ)) * T), I u ≤ η := fun u hu =>
    (hT₁ u (le_trans (le_max_left _ _) (le_trans hN₁T.le hu.1))).1
  have hiter_ge := S_ge_strobe_iterate_of_I_le h hβ.le hT hp_lt1 hS hS0 hA' hc₀ N₁ (k + 1)
    le_rfl hI_on k (Nat.le_succ k)
  let s : ℝ := t - ((N₁ + k : ℕ) : ℝ) * T
  have hs : s ∈ Ico 0 T := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have ht_eq : ((N₁ + k : ℕ) : ℝ) * T + s = t := by dsimp [s]; ring
  have hI_step : ∀ u ∈ Icc (((N₁ + k : ℕ) : ℝ) * T) (((N₁ + k : ℕ) + 1) * T), I u ≤ η := by
    intro u hu
    apply hI_on u
    refine ⟨le_trans (by push_cast; nlinarith) hu.1, le_trans hu.2 (by push_cast; nlinarith)⟩
  have hxk_pos := strobe_iterate_pos (P := P') hA' hT hp_lt1 hc₀ k
  have hS_ge_log : logistic A' A' ((P'.strobe T p)^[k] c₀) s ≤ S t := by
    rw [← ht_eq]
    exact le_trans (logistic_mono_x hA' hxk_pos hiter_ge hs.1)
      ((logistic_le_S_period h hβ.le hT hp_lt1 hS hS0 hA' (N₁ + k) hI_step).1 s hs)
  have hdf_eq : P.diseaseFree T p t = logistic P.A P.A (P.fixedPoint T p) s := by
    rw [← ht_eq]
    exact P.diseaseFree_eq_logistic hA hT hp0.le hp_lt1 (N₁ + k) hs
  have hdf_le_A : P.diseaseFree T p t ≤ P.A := (diseaseFree_bounds hA hT hp0.le hp₁ t).2
  have hdf_pos : 0 < P.diseaseFree T p t :=
    lt_of_lt_of_le ((P.fixedPoint_pos_iff hA hT).mpr hp₁) (diseaseFree_bounds hA hT hp0.le hp₁ t).1
  have hlog_pos := logistic_pos_of_pos hA' hxk_pos hs.1
  have hx_close : ((P'.strobe T p)^[k] c₀)⁻¹ - (P'.fixedPoint T p)⁻¹ < δ' := by
    rw [inv_strobe_iterate_sub (P := P') hA' hT hp1' hc₀ k]
    calc q' ^ k * (c₀⁻¹ - (P'.fixedPoint T p)⁻¹)
        ≤ |q' ^ k * (c₀⁻¹ - (P'.fixedPoint T p)⁻¹)| := le_abs_self _
      _ = q' ^ k * |c₀⁻¹ - (P'.fixedPoint T p)⁻¹| := by
          rw [abs_mul, abs_of_pos (pow_pos hq'0 k)]
      _ < δ' := hK k hKk
  have hinv_le : (logistic A' A' ((P'.strobe T p)^[k] c₀) s)⁻¹ - (P.diseaseFree T p t)⁻¹ <
      2 * δ' := by
    rw [hdf_eq]
    refine logistic_inv_sub_lt hA hA' hA'_le hxk_pos ((P.fixedPoint_pos_iff hA hT).mpr hp₁)
      hs.1 hs.2.le hδ' hx_close ?_
    simpa [err, hfp_P', hfp_eq] using herrA'
  have hS_low : P.diseaseFree T p t - S t < ε := by
    rcases le_or_gt (logistic A' A' ((P'.strobe T p)^[k] c₀) s) (P.diseaseFree T p t) with
      hle_df | hgt_df
    · have hdiff : P.diseaseFree T p t - logistic A' A' ((P'.strobe T p)^[k] c₀) s =
          P.diseaseFree T p t * logistic A' A' ((P'.strobe T p)^[k] c₀) s *
            ((logistic A' A' ((P'.strobe T p)^[k] c₀) s)⁻¹ - (P.diseaseFree T p t)⁻¹) := by
        field_simp [hlog_pos.ne', hdf_pos.ne']
      have hprod : P.diseaseFree T p t * logistic A' A' ((P'.strobe T p)^[k] c₀) s ≤ P.A ^ 2 := by
        rw [sq]
        exact mul_le_mul hdf_le_A (le_trans hle_df hdf_le_A) hlog_pos.le hA.le
      have hnn : 0 ≤ (logistic A' A' ((P'.strobe T p)^[k] c₀) s)⁻¹ - (P.diseaseFree T p t)⁻¹ :=
        sub_nonneg.mpr ((inv_le_inv₀ hdf_pos hlog_pos).mpr hle_df)
      have hlt : P.diseaseFree T p t - logistic A' A' ((P'.strobe T p)^[k] c₀) s < ε := by
        rw [hdiff]
        calc P.diseaseFree T p t * logistic A' A' ((P'.strobe T p)^[k] c₀) s *
              ((logistic A' A' ((P'.strobe T p)^[k] c₀) s)⁻¹ - (P.diseaseFree T p t)⁻¹)
            ≤ P.A ^ 2 * ((logistic A' A' ((P'.strobe T p)^[k] c₀) s)⁻¹ - (P.diseaseFree T p t)⁻¹) :=
              mul_le_mul_of_nonneg_right hprod hnn
          _ < P.A ^ 2 * (2 * δ') := mul_lt_mul_of_pos_left hinv_le (by positivity)
          _ = ε / 2 := by dsimp [δ']; field_simp [hA.ne']; ring
          _ < ε := half_lt_self hε
      linarith only [hS_ge_log, hlt]
    · linarith only [hS_ge_log, hgt_df, hε]
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith only [hS_low], hS_up⟩

/-! ### Theorem A (4): permanence below the transcritical curve -/

private lemma eventually_S_add_I_le {P : Params} {T p : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hσg : 0 < P.σ + P.g) (hT : 0 < T) (hp0 : 0 ≤ p)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) :
    ∀ᶠ t in atTop, S t + I t ≤ (P.A + P.σ + P.g) ^ 2 / (4 * (P.σ + P.g)) + 1 := by
  let μ : ℝ := P.σ + P.g
  let K : ℝ := (P.A + μ) ^ 2 / 4
  let M : ℝ := K / μ
  have hanti : ∀ n : ℕ, ∀ f : ℝ → ℝ,
      ContinuousOn f (Icc ((n : ℝ) * T) ((n + 1) * T)) →
      (∀ t ∈ Ico ((n : ℝ) * T) ((n + 1) * T), f t = S t) →
      (∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
        HasDerivAt f (f t * (P.A - f t) - P.β₀ * I t * f t) t) →
      AntitoneOn (fun u => (f u + I u - M) * exp (μ * u)) (Icc ((n : ℝ) * T) ((n + 1) * T)) := by
    intro n f hf_cont hf_eq hf_deriv
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (((hf_cont.add (continuousOn_I_Icc h n)).sub continuousOn_const).mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact ((((hf_deriv u hu).add (h.hasDerivAt_I n u hu)).sub_const M).mul
        (hasDerivAt_exp_mul μ u)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hd : HasDerivAt (fun w => (f w + I w - M) * exp (μ * w))
          ((f u * (P.A + μ - f u) - K) * exp (μ * u)) u := by
        have h1 := (((hf_deriv u hu).add (h.hasDerivAt_I n u hu)).sub_const M).mul
          (hasDerivAt_exp_mul μ u)
        convert h1 using 1
        simp only [Pi.add_apply]
        rw [hf_eq u ⟨hu.1.le, hu.2⟩]
        dsimp [M, μ]; field_simp [hσg.ne']; ring
      rw [hd.deriv]
      have hquad : f u * (P.A + μ - f u) - K ≤ 0 := by
        dsimp [K]; nlinarith [sq_nonneg (f u - (P.A + μ) / 2)]
      exact mul_nonpos_of_nonpos_of_nonneg hquad (exp_pos _).le
  have hstep : ∀ n : ℕ, ∀ t ∈ Ico ((n : ℝ) * T) ((n + 1) * T),
      (S t + I t - M) * exp (μ * t) ≤ (S (n * T) + I (n * T) - M) * exp (μ * (n * T)) := by
    intro n t ht
    obtain ⟨f, hf_cont, hf_eq, _, hf_deriv⟩ := exists_S_ext h hT n
    have hle := hanti n f hf_cont hf_eq hf_deriv
      ⟨le_rfl, by nlinarith⟩ (Ico_subset_Icc_self ht) ht.1
    dsimp only at hle
    rwa [hf_eq t ht, hf_eq ((n : ℝ) * T) ⟨le_rfl, by nlinarith⟩] at hle
  have hjump : ∀ n : ℕ,
      (S ((n + 1) * T) + I ((n + 1) * T) - M) * exp (μ * ((n + 1) * T)) ≤
        (S (n * T) + I (n * T) - M) * exp (μ * (n * T)) := by
    intro n
    obtain ⟨f, hf_cont, hf_eq, hf_p, hf_deriv⟩ := exists_S_ext h hT n
    let a : ℝ := (n : ℝ) * T
    let b : ℝ := ((n : ℝ) + 1) * T
    have hle := hanti n f hf_cont hf_eq hf_deriv ⟨le_rfl, by nlinarith⟩ ⟨by nlinarith, le_rfl⟩
      (by nlinarith)
    dsimp only at hle
    have hfb_nn : 0 ≤ f b := by
      have h1 := hf_cont.continuousWithinAt
        (show b ∈ Icc a b from ⟨by dsimp [a, b]; nlinarith, le_rfl⟩)
      have hlim : Tendsto f (𝓝[Ioo a b] b) (𝓝 (f b)) :=
        h1.tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
      have hne : NeBot (𝓝[Ioo a b] b) := mem_closure_iff_nhdsWithin_neBot.mp
        (closure_Ioo (by dsimp [a, b]; nlinarith : a ≠ b) ▸
          right_mem_Icc.mpr (by dsimp [a, b]; nlinarith))
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [hf_eq u ⟨hu.1.le, hu.2⟩]
      exact hS u (le_trans (by dsimp [a]; positivity) hu.1.le)
    have hSb_le : S b ≤ f b := by rw [hf_p]; nlinarith
    have hfa : f a = S a := hf_eq a ⟨le_rfl, by dsimp [a, b]; nlinarith⟩
    change (S b + I b - M) * exp (μ * b) ≤ (S a + I a - M) * exp (μ * a)
    change (f b + I b - M) * exp (μ * b) ≤ (f a + I a - M) * exp (μ * a) at hle
    rw [hfa] at hle
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le) hle
  have hgrid : ∀ n : ℕ, (S (n * T) + I (n * T) - M) * exp (μ * (n * T)) ≤ S 0 + I 0 - M := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have := hjump k
      push_cast; exact le_trans this ih
  have hall : ∀ t ≥ 0, S t + I t ≤ M + max (S 0 + I 0 - M) 0 * exp (-(μ * t)) := by
    intro t ht
    have hmem := period_mem_Ico hT ht
    set n := ⌊t / T⌋₊
    have h1 := le_trans (hstep n t hmem) (hgrid n)
    have h2 : (S t + I t - M) * exp (μ * t) ≤ max (S 0 + I 0 - M) 0 :=
      le_trans h1 (le_max_left _ _)
    have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (-(μ * t))).le
    rw [mul_assoc, ← exp_add, show μ * t + -(μ * t) = 0 by ring, exp_zero, mul_one] at h3
    linarith
  have hlim : Tendsto (fun t : ℝ => max (S 0 + I 0 - M) 0 * exp (-(μ * t))) atTop (𝓝 0) := by
    have h1 := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hσg)
    simpa using h1.const_mul (max (S 0 + I 0 - M) 0)
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hlim.eventually (gt_mem_nhds zero_lt_one)] with t ht hlt
  have hM : M = (P.A + P.σ + P.g) ^ 2 / (4 * (P.σ + P.g)) := by
    dsimp [M, K, μ]; field_simp [hσg.ne']; ring
  linarith [hall t ht]

private lemma S_ge_decay {P : Params} {T p C₁ C₂ : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hβ : 0 ≤ P.β₀) (hT : 0 < T) (hp1 : p < 1)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    (hSC₁ : ∀ u ∈ Icc t₀ t, S u ≤ C₁) (hIC₂ : ∀ u ∈ Icc t₀ t, I u ≤ C₂) :
    let M : ℝ := |P.A| + C₁ + P.β₀ * C₂
    (1 - p) ^ (⌊t / T⌋₊ - ⌊t₀ / T⌋₊) * exp (-M * (t - t₀)) * S t₀ ≤ S t := by
  intro M
  have hwithin : ∀ n : ℕ, ∀ u v : ℝ,
      u ∈ Ico ((n : ℝ) * T) ((n + 1) * T) → v ∈ Ico ((n : ℝ) * T) ((n + 1) * T) →
      t₀ ≤ u → u ≤ v → v ≤ t → exp (-M * (v - u)) * S u ≤ S v := by
    intro n u v hu hv htu huv hvt
    obtain ⟨f, hf_cont, hf_eq, _, hf_deriv⟩ := exists_S_ext h hT n
    let g : ℝ → ℝ := fun w => f w * exp (M * w)
    have hsub : Icc u v ⊆ Icc ((n : ℝ) * T) ((n + 1) * T) :=
      Icc_subset_Icc hu.1 hv.2.le
    have hg_cont : ContinuousOn g (Icc u v) :=
      (hf_cont.mono hsub).mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hg_mono : MonotoneOn g (Icc u v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc u v) hg_cont ?_ ?_
      · intro w hw
        rw [interior_Icc] at hw
        have hw_oo : w ∈ Ioo ((n : ℝ) * T) ((n + 1) * T) :=
          ⟨lt_of_le_of_lt hu.1 hw.1, lt_trans hw.2 hv.2⟩
        exact ((hf_deriv w hw_oo).mul
          (hasDerivAt_exp_mul M w)).differentiableAt.differentiableWithinAt
      · intro w hw
        rw [interior_Icc] at hw
        have hw_oo : w ∈ Ioo ((n : ℝ) * T) ((n + 1) * T) :=
          ⟨lt_of_le_of_lt hu.1 hw.1, lt_trans hw.2 hv.2⟩
        have hd : HasDerivAt g (f w * exp (M * w) * (P.A - f w - P.β₀ * I w + M)) w := by
          have h1 := (hf_deriv w hw_oo).mul (hasDerivAt_exp_mul M w)
          convert h1 using 1; ring
        rw [hd.deriv]
        have hfw : f w = S w := hf_eq w ⟨hw_oo.1.le, hw_oo.2⟩
        have hw_mem : w ∈ Icc t₀ t := ⟨le_trans htu hw.1.le, le_trans hw.2.le hvt⟩
        have hw0 : 0 ≤ w := le_trans ht₀ hw_mem.1
        have hcoef : 0 ≤ P.A - f w - P.β₀ * I w + M := by
          rw [hfw]
          have hA : -|P.A| ≤ P.A := neg_abs_le P.A
          have hSw := hSC₁ w hw_mem
          have hIw : P.β₀ * I w ≤ P.β₀ * C₂ := mul_le_mul_of_nonneg_left (hIC₂ w hw_mem) hβ
          dsimp [M]; linarith
        exact mul_nonneg (mul_nonneg (hfw ▸ hS w hw0) (exp_pos _).le) hcoef
    have hge := hg_mono ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    dsimp [g] at hge
    rw [hf_eq u hu, hf_eq v hv] at hge
    have h1 := mul_le_mul_of_nonneg_right hge (exp_pos (-M * v)).le
    rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add,
      show M * u + -M * v = -M * (v - u) by ring,
      show M * v + -M * v = 0 by ring, exp_zero, mul_one, mul_comm (S u)] at h1
    exact h1
  have hjump_step : ∀ n : ℕ, ∀ u : ℝ,
      u ∈ Ico ((n : ℝ) * T) ((n + 1) * T) → t₀ ≤ u → ((n : ℝ) + 1) * T ≤ t →
      (1 - p) * exp (-M * (((n : ℝ) + 1) * T - u)) * S u ≤ S (((n : ℝ) + 1) * T) := by
    intro n u hu htu hbt
    obtain ⟨f, hf_cont, hf_eq, hf_p, hf_deriv⟩ := exists_S_ext h hT n
    let b : ℝ := ((n : ℝ) + 1) * T
    let g : ℝ → ℝ := fun w => f w * exp (M * w)
    have hsub : Icc u b ⊆ Icc ((n : ℝ) * T) b := Icc_subset_Icc hu.1 le_rfl
    have hg_cont : ContinuousOn g (Icc u b) :=
      (hf_cont.mono hsub).mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hg_mono : MonotoneOn g (Icc u b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc u b) hg_cont ?_ ?_
      · intro w hw
        rw [interior_Icc] at hw
        have hw_oo : w ∈ Ioo ((n : ℝ) * T) b := ⟨lt_of_le_of_lt hu.1 hw.1, hw.2⟩
        exact ((hf_deriv w hw_oo).mul
          (hasDerivAt_exp_mul M w)).differentiableAt.differentiableWithinAt
      · intro w hw
        rw [interior_Icc] at hw
        have hw_oo : w ∈ Ioo ((n : ℝ) * T) b := ⟨lt_of_le_of_lt hu.1 hw.1, hw.2⟩
        have hd : HasDerivAt g (f w * exp (M * w) * (P.A - f w - P.β₀ * I w + M)) w := by
          have h1 := (hf_deriv w hw_oo).mul (hasDerivAt_exp_mul M w)
          convert h1 using 1; ring
        rw [hd.deriv]
        have hfw : f w = S w := hf_eq w ⟨hw_oo.1.le, hw_oo.2⟩
        have hw_mem : w ∈ Icc t₀ t := ⟨le_trans htu hw.1.le, le_trans hw.2.le hbt⟩
        have hw0 : 0 ≤ w := le_trans ht₀ hw_mem.1
        have hcoef : 0 ≤ P.A - f w - P.β₀ * I w + M := by
          rw [hfw]
          have hA : -|P.A| ≤ P.A := neg_abs_le P.A
          have hSw := hSC₁ w hw_mem
          have hIw : P.β₀ * I w ≤ P.β₀ * C₂ := mul_le_mul_of_nonneg_left (hIC₂ w hw_mem) hβ
          dsimp [M]; linarith
        exact mul_nonneg (mul_nonneg (hfw ▸ hS w hw0) (exp_pos _).le) hcoef
    have hge := hg_mono ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2.le
    dsimp [g] at hge
    rw [hf_eq u hu] at hge
    have h1 := mul_le_mul_of_nonneg_right hge (exp_pos (-M * b)).le
    rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add,
      show M * u + -M * b = -M * (b - u) by ring,
      show M * b + -M * b = 0 by ring, exp_zero, mul_one, mul_comm (S u)] at h1
    rw [hf_p, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hp1).le
  set n₀ := ⌊t₀ / T⌋₊
  set n := ⌊t / T⌋₊
  have hn₀n : n₀ ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right ht hT.le)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn₀n
  have hsub_eq : n - n₀ = d := by omega
  rw [hsub_eq]
  have hmem₀ := period_mem_Ico hT ht₀
  have hmem := period_mem_Ico hT (le_trans ht₀ ht)
  change t₀ ∈ Ico ((n₀ : ℝ) * T) (((n₀ : ℝ) + 1) * T) at hmem₀
  change t ∈ Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T) at hmem
  cases d with
  | zero =>
    have hn_eq : n = n₀ := by omega
    rw [hn_eq] at hmem
    simpa using hwithin n₀ t₀ t hmem₀ hmem le_rfl ht le_rfl
  | succ d =>
    have hchain : ∀ k ≤ d,
        (1 - p) ^ (k + 1) * exp (-M * (((n₀ + k + 1 : ℕ) : ℝ) * T - t₀)) * S t₀ ≤
          S (((n₀ + k + 1 : ℕ) : ℝ) * T) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hbt : ((n₀ : ℝ) + 1) * T ≤ t := by
          have : (n₀ + 1 : ℕ) ≤ n := by omega
          exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast this) hT.le) hmem.1
        have h1 := hjump_step n₀ t₀ hmem₀ le_rfl hbt
        simpa [pow_one, Nat.cast_add, Nat.cast_one] using h1
      | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have hbt : (((n₀ + k + 1 : ℕ) : ℝ) + 1) * T ≤ t := by
          have : (n₀ + k + 2 : ℕ) ≤ n := by omega
          have hle : ((n₀ + k + 2 : ℕ) : ℝ) * T ≤ (n : ℝ) * T :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast this) hT.le
          have heq : (((n₀ + k + 1 : ℕ) : ℝ) + 1) * T = ((n₀ + k + 2 : ℕ) : ℝ) * T := by
            push_cast; ring
          exact le_trans (heq ▸ hle) hmem.1
        have htu : t₀ ≤ ((n₀ + k + 1 : ℕ) : ℝ) * T := by
          have : (n₀ + 1 : ℕ) ≤ n₀ + k + 1 := by omega
          have hle : ((n₀ : ℝ) + 1) * T ≤ ((n₀ + k + 1 : ℕ) : ℝ) * T := by
            simpa [Nat.cast_add, Nat.cast_one] using mul_le_mul_of_nonneg_right
              (by exact_mod_cast this : ((n₀ + 1 : ℕ) : ℝ) ≤ (n₀ + k + 1 : ℕ)) hT.le
          exact le_trans hmem₀.2.le hle
        have h2 := hjump_step (n₀ + k + 1) (((n₀ + k + 1 : ℕ) : ℝ) * T)
          ⟨le_rfl, by nlinarith⟩ htu hbt
        have hmul := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (sub_pos.mpr hp1).le
            (exp_pos (-M * ((((n₀ + k + 1 : ℕ) : ℝ) + 1) * T -
              ((n₀ + k + 1 : ℕ) : ℝ) * T))).le)
        have h3 := le_trans hmul h2
        have hpow : (1 - p) * exp (-M * ((((n₀ + k + 1 : ℕ) : ℝ) + 1) * T -
            ((n₀ + k + 1 : ℕ) : ℝ) * T)) *
            ((1 - p) ^ (k + 1) * exp (-M * (((n₀ + k + 1 : ℕ) : ℝ) * T - t₀)) * S t₀) =
            (1 - p) ^ (k + 1 + 1) * exp (-M * (((n₀ + (k + 1) + 1 : ℕ) : ℝ) * T - t₀)) * S t₀ := by
          have hexp : exp (-M * ((((n₀ + k + 1 : ℕ) : ℝ) + 1) * T -
              ((n₀ + k + 1 : ℕ) : ℝ) * T)) *
              exp (-M * (((n₀ + k + 1 : ℕ) : ℝ) * T - t₀)) =
              exp (-M * (((n₀ + (k + 1) + 1 : ℕ) : ℝ) * T - t₀)) := by
            rw [← exp_add]; congr 1; push_cast; ring
          calc (1 - p) * exp (-M * ((((n₀ + k + 1 : ℕ) : ℝ) + 1) * T -
                ((n₀ + k + 1 : ℕ) : ℝ) * T)) *
                ((1 - p) ^ (k + 1) * exp (-M * (((n₀ + k + 1 : ℕ) : ℝ) * T - t₀)) * S t₀)
              = (1 - p) * (1 - p) ^ (k + 1) *
                  (exp (-M * ((((n₀ + k + 1 : ℕ) : ℝ) + 1) * T - ((n₀ + k + 1 : ℕ) : ℝ) * T)) *
                    exp (-M * (((n₀ + k + 1 : ℕ) : ℝ) * T - t₀))) * S t₀ := by ring
            _ = (1 - p) * (1 - p) ^ (k + 1) *
                  exp (-M * (((n₀ + (k + 1) + 1 : ℕ) : ℝ) * T - t₀)) * S t₀ := by rw [hexp]
            _ = (1 - p) ^ (k + 1 + 1) *
                  exp (-M * (((n₀ + (k + 1) + 1 : ℕ) : ℝ) * T - t₀)) * S t₀ := by ring
        have harg : (((n₀ + k + 1 : ℕ) : ℝ) + 1) * T = ((n₀ + (k + 1) + 1 : ℕ) : ℝ) * T := by
          push_cast; ring
        rw [hpow, harg] at h3
        exact h3
    have hc := hchain d le_rfl
    have hn_eq : n₀ + d + 1 = n := by omega
    rw [hn_eq] at hc
    have htu : t₀ ≤ (n : ℝ) * T := by
      have : (n₀ + 1 : ℕ) ≤ n := by omega
      have hle : ((n₀ : ℝ) + 1) * T ≤ (n : ℝ) * T := by
        simpa [Nat.cast_add, Nat.cast_one] using
          mul_le_mul_of_nonneg_right (by exact_mod_cast this : ((n₀ + 1 : ℕ) : ℝ) ≤ n) hT.le
      exact le_trans hmem₀.2.le hle
    have hlast := hwithin n ((n : ℝ) * T) t ⟨le_rfl, by nlinarith⟩ hmem htu hmem.1 le_rfl
    have hmul := mul_le_mul_of_nonneg_left hc (exp_pos (-M * (t - (n : ℝ) * T))).le
    have hfinal := le_trans hmul hlast
    have hcomb : exp (-M * (t - (n : ℝ) * T)) *
        ((1 - p) ^ (d + 1) * exp (-M * ((n : ℝ) * T - t₀)) * S t₀) =
        (1 - p) ^ (d + 1) * exp (-M * (t - t₀)) * S t₀ := by
      have hexp : exp (-M * (t - (n : ℝ) * T)) * exp (-M * ((n : ℝ) * T - t₀)) =
          exp (-M * (t - t₀)) := by rw [← exp_add]; congr 1; ring
      calc exp (-M * (t - (n : ℝ) * T)) *
            ((1 - p) ^ (d + 1) * exp (-M * ((n : ℝ) * T - t₀)) * S t₀)
          = (1 - p) ^ (d + 1) *
              (exp (-M * (t - (n : ℝ) * T)) * exp (-M * ((n : ℝ) * T - t₀))) * S t₀ := by ring
        _ = (1 - p) ^ (d + 1) * exp (-M * (t - t₀)) * S t₀ := by rw [hexp]
    rwa [hcomb] at hfinal

private lemma I_ge_exp_decay {P : Params} {T p : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hβ : 0 ≤ P.β₀) (hT : 0 < T)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    exp (-((P.σ + P.g) * (t - t₀))) * I t₀ ≤ I t := by
  let μ : ℝ := P.σ + P.g
  let g : ℝ → ℝ := fun u => I u * exp (μ * u)
  have hg_mono_period : ∀ n : ℕ, MonotoneOn g (Icc ((n : ℝ) * T) ((n + 1) * T)) := by
    intro n
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((continuousOn_I_Icc h n).mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact ((h.hasDerivAt_I n u hu).mul
        (hasDerivAt_exp_mul μ u)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hd : HasDerivAt g (P.β₀ * I u * S u * exp (μ * u)) u := by
        have h1 := (h.hasDerivAt_I n u hu).mul (hasDerivAt_exp_mul μ u)
        convert h1 using 1; ring
      rw [hd.deriv]
      have hu0 : 0 ≤ u := le_trans (by positivity) hu.1.le
      exact mul_nonneg (mul_nonneg (mul_nonneg hβ (hI u hu0)) (hS u hu0)) (exp_pos _).le
  have hg_mono : MonotoneOn g (Ici 0) := by
    intro u hu v hv huv
    set n₀ := ⌊u / T⌋₊
    set n := ⌊v / T⌋₊
    have hn₀n : n₀ ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right huv hT.le)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn₀n
    have hu_mem := period_mem_Ico hT hu
    have hv_mem := period_mem_Ico hT hv
    change u ∈ Ico ((n₀ : ℝ) * T) (((n₀ : ℝ) + 1) * T) at hu_mem
    change v ∈ Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T) at hv_mem
    cases d with
    | zero =>
      have hn_eq : n = n₀ := by omega
      rw [hn_eq] at hv_mem
      exact hg_mono_period n₀ (Ico_subset_Icc_self hu_mem) (Ico_subset_Icc_self hv_mem) huv
    | succ d =>
      have hchain : ∀ k : ℕ, g ((n₀ : ℝ) * T + T) ≤ g (((n₀ + k + 1 : ℕ) : ℝ) * T) := by
        intro k
        induction k with
        | zero => simp [add_mul]
        | succ k ih =>
          have hstep := hg_mono_period (n₀ + k + 1) ⟨le_rfl, by nlinarith⟩ ⟨by nlinarith, le_rfl⟩
            (by nlinarith)
          have harg : (((n₀ + k + 1 : ℕ) : ℝ) + 1) * T = ((n₀ + (k + 1) + 1 : ℕ) : ℝ) * T := by
            push_cast; ring
          exact le_trans ih (harg ▸ hstep)
      have h1 := hg_mono_period n₀ (Ico_subset_Icc_self hu_mem) ⟨by nlinarith, le_rfl⟩ hu_mem.2.le
      have h2 := hchain d
      have hn_eq : n₀ + d + 1 = n := by omega
      rw [hn_eq] at h2
      have h3 := hg_mono_period n ⟨le_rfl, by nlinarith⟩ (Ico_subset_Icc_self hv_mem) hv_mem.1
      have harg0 : ((n₀ : ℝ) + 1) * T = (n₀ : ℝ) * T + T := by ring
      exact le_trans (harg0 ▸ h1) (le_trans h2 h3)
  have hge := hg_mono ht₀ (le_trans ht₀ ht) ht
  dsimp [g] at hge
  have h1 := mul_le_mul_of_nonneg_right hge (exp_pos (-(μ * t))).le
  rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add,
    show μ * t₀ + -(μ * t) = -(μ * (t - t₀)) by ring,
    show μ * t + -(μ * t) = 0 by ring, exp_zero, mul_one, mul_comm (I t₀)] at h1
  exact h1

private lemma I_le_exp_decay_of_S_le_half {P : Params} {T p : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hβ : 0 < P.β₀) (hT : 0 < T)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    (hS_half : ∀ u ∈ Ioo t₀ t, S u ≤ P.criticalLevel / 2) :
    I t ≤ exp (-((P.σ + P.g) / 2 * (t - t₀))) * I t₀ := by
  let μ : ℝ := (P.σ + P.g) / 2
  let g : ℝ → ℝ := fun u => I u * exp (μ * u)
  have hg_anti_period : ∀ n : ℕ,
      AntitoneOn g (Icc (max t₀ ((n : ℝ) * T)) (min t (((n : ℝ) + 1) * T))) := by
    intro n
    let a := max t₀ ((n : ℝ) * T)
    let b := min t (((n : ℝ) + 1) * T)
    have hsub : Icc a b ⊆ Icc ((n : ℝ) * T) (((n : ℝ) + 1) * T) :=
      Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (((continuousOn_I_Icc h n).mono hsub).mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      have hu_oo : u ∈ Ioo ((n : ℝ) * T) (((n : ℝ) + 1) * T) :=
        ⟨lt_of_le_of_lt (le_max_right _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
      exact ((h.hasDerivAt_I n u hu_oo).mul
        (hasDerivAt_exp_mul μ u)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu_oo : u ∈ Ioo ((n : ℝ) * T) (((n : ℝ) + 1) * T) :=
        ⟨lt_of_le_of_lt (le_max_right _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
      have hd : HasDerivAt g ((P.β₀ * S u - (P.σ + P.g) + μ) * I u * exp (μ * u)) u := by
        have h1 := (h.hasDerivAt_I n u hu_oo).mul (hasDerivAt_exp_mul μ u)
        convert h1 using 1; ring
      rw [hd.deriv]
      have hu_tt : u ∈ Ioo t₀ t :=
        ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩
      have hSu := hS_half u hu_tt
      have hcoef : P.β₀ * S u - (P.σ + P.g) + μ ≤ 0 := by
        have h1 : P.β₀ * S u ≤ P.β₀ * (P.criticalLevel / 2) :=
          mul_le_mul_of_nonneg_left hSu hβ.le
        have h2 : P.β₀ * (P.criticalLevel / 2) = (P.σ + P.g) / 2 := by
          rw [Params.criticalLevel]; field_simp [hβ.ne']
        dsimp [μ]; linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hcoef (hI u (le_trans ht₀ hu_tt.1.le))) (exp_pos _).le
  set n₀ := ⌊t₀ / T⌋₊
  set n := ⌊t / T⌋₊
  have hn₀n : n₀ ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right ht hT.le)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn₀n
  have ht₀_mem := period_mem_Ico hT ht₀
  have ht_mem := period_mem_Ico hT (le_trans ht₀ ht)
  change t₀ ∈ Ico ((n₀ : ℝ) * T) (((n₀ : ℝ) + 1) * T) at ht₀_mem
  change t ∈ Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T) at ht_mem
  have hle_g : g t ≤ g t₀ := by
    cases d with
    | zero =>
      have hn_eq : n = n₀ := by omega
      rw [hn_eq] at ht_mem
      exact hg_anti_period n₀
        ⟨max_le le_rfl ht₀_mem.1, le_min ht ht₀_mem.2.le⟩
        ⟨max_le ht ht_mem.1, le_min le_rfl ht_mem.2.le⟩ ht
    | succ d =>
      have h1 : g (((n₀ : ℝ) + 1) * T) ≤ g t₀ := by
        have hbt : ((n₀ : ℝ) + 1) * T ≤ t := by
          have : (n₀ + 1 : ℕ) ≤ n := by omega
          have hle : ((n₀ + 1 : ℕ) : ℝ) * T ≤ (n : ℝ) * T :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast this) hT.le
          simpa [Nat.cast_add, Nat.cast_one] using le_trans hle ht_mem.1
        exact hg_anti_period n₀
          ⟨max_le le_rfl ht₀_mem.1, le_min ht ht₀_mem.2.le⟩
          ⟨max_le ht₀_mem.2.le (by nlinarith), le_min hbt le_rfl⟩ ht₀_mem.2.le
      have hchain : ∀ k ≤ d, g (((n₀ + k + 1 : ℕ) : ℝ) * T) ≤ g (((n₀ : ℝ) + 1) * T) := by
        intro k
        induction k with
        | zero => intro _; simp [Nat.cast_add, Nat.cast_one]
        | succ k ih =>
          intro hk
          have hbt : (((n₀ + k + 1 : ℕ) : ℝ) + 1) * T ≤ t := by
            have : (n₀ + k + 2 : ℕ) ≤ n := by omega
            have hle : ((n₀ + k + 2 : ℕ) : ℝ) * T ≤ (n : ℝ) * T :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast this) hT.le
            have heq : (((n₀ + k + 1 : ℕ) : ℝ) + 1) * T = ((n₀ + k + 2 : ℕ) : ℝ) * T := by
              push_cast; ring
            exact le_trans (heq ▸ hle) ht_mem.1
          have htu : t₀ ≤ ((n₀ + k + 1 : ℕ) : ℝ) * T := by
            have : (n₀ + 1 : ℕ) ≤ n₀ + k + 1 := by omega
            have hle : ((n₀ : ℝ) + 1) * T ≤ ((n₀ + k + 1 : ℕ) : ℝ) * T := by
              simpa [Nat.cast_add, Nat.cast_one] using mul_le_mul_of_nonneg_right
                (by exact_mod_cast this : ((n₀ + 1 : ℕ) : ℝ) ≤ (n₀ + k + 1 : ℕ)) hT.le
            exact le_trans ht₀_mem.2.le hle
          have hstep := hg_anti_period (n₀ + k + 1)
            ⟨max_le htu le_rfl, le_min (le_trans (by nlinarith) hbt) (by nlinarith)⟩
            ⟨max_le (le_trans htu (by nlinarith)) (by nlinarith), le_min hbt le_rfl⟩ (by nlinarith)
          have harg : (((n₀ + k + 1 : ℕ) : ℝ) + 1) * T = ((n₀ + (k + 1) + 1 : ℕ) : ℝ) * T := by
            push_cast; ring
          exact le_trans (harg ▸ hstep) (ih (Nat.le_of_succ_le hk))
      have h2 := hchain d le_rfl
      have hn_eq : n₀ + d + 1 = n := by omega
      rw [hn_eq] at h2
      have htu : t₀ ≤ (n : ℝ) * T := by
        have : (n₀ + 1 : ℕ) ≤ n := by omega
        have hle : ((n₀ : ℝ) + 1) * T ≤ (n : ℝ) * T := by
          simpa [Nat.cast_add, Nat.cast_one] using
            mul_le_mul_of_nonneg_right (by exact_mod_cast this : ((n₀ + 1 : ℕ) : ℝ) ≤ n) hT.le
        exact le_trans ht₀_mem.2.le hle
      have h3 := hg_anti_period n
        ⟨max_le htu le_rfl, le_min ht_mem.1 (by nlinarith)⟩
        ⟨max_le ht ht_mem.1, le_min le_rfl ht_mem.2.le⟩ ht_mem.1
      exact le_trans h3 (le_trans h2 h1)
  dsimp [g] at hle_g
  have h1 := mul_le_mul_of_nonneg_right hle_g (exp_pos (-(μ * t))).le
  rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add,
    show μ * t₀ + -(μ * t) = -(μ * (t - t₀)) by ring,
    show μ * t + -(μ * t) = 0 by ring, exp_zero, mul_one, mul_comm (I t₀)] at h1
  exact h1

/-- Uniform eventual lower bound `c₁ ≤ S(t)` for Theorem A (4). -/
private lemma eventually_S_ge_c₁ {P : Params} {T p η C₁ C₂ : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hA : 0 < P.A) (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g)
    (hT : 0 < T) (hp0 : 0 < p) (hp_lt1 : p < 1) (hη : 0 < η) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hA' : 0 < P.A - P.β₀ * η) (hp1' : p < 1 - exp (-((P.A - P.β₀ * η) * T)))
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0)
    {T_b : ℝ} (hT_b0 : 0 ≤ T_b) (hSC₁_on : ∀ t ≥ T_b, S t ≤ C₁) (hIC₂_on : ∀ t ≥ T_b, I t ≤ C₂) :
    let P' : Params := ⟨P.A - P.β₀ * η, P.β₀, P.σ, P.g⟩
    let δ_S : ℝ := min (P.criticalLevel / 2) (P'.fixedPoint T p / 2)
    let T_dec : ℝ := (2 / (P.σ + P.g)) * max 0 (log (C₂ / η)) + 1
    let K_dec : ℕ := ⌈T_dec / T⌉₊ + 2
    let M_S : ℝ := |P.A| + C₁ + P.β₀ * C₂
    ∃ t₁ ≥ T_b, ∀ t ≥ t₁,
      (1 - p) ^ (K_dec + 2) * exp (-M_S * ((K_dec + 2 : ℝ) * T)) * δ_S ≤ S t := by
  intro P' δ_S T_dec K_dec M_S
  have hSc_pos : 0 < P.criticalLevel := div_pos hσg hβ
  have hfp' : 0 < P'.fixedPoint T p := (P'.fixedPoint_pos_iff hA' hT).mpr hp1'
  have hδ_S : 0 < δ_S := lt_min (half_pos hSc_pos) (half_pos hfp')
  have hT_dec : 0 < T_dec := by dsimp [T_dec]; positivity
  have hM_S : 0 ≤ M_S := by dsimp [M_S]; positivity
  have hSpos := S_pos_on_Ici h hβ.le hT hp_lt1 hS hS0
  let q' : ℝ := ((1 - p) * exp ((P.A - P.β₀ * η) * T))⁻¹
  have hq'0 : 0 < q' := inv_pos.mpr (mul_pos (sub_pos.mpr hp_lt1) (exp_pos _))
  have hq'1 : q' < 1 := strobe_contraction_lt_one (P := P') hp1'
  let c₁ : ℝ := (1 - p) ^ (K_dec + 2) * exp (-M_S * ((K_dec + 2 : ℝ) * T)) * δ_S
  have hI_decay_le : ∀ {a u : ℝ}, 0 ≤ a → a + T_dec ≤ u → I a ≤ C₂ →
      (∀ w ∈ Ioo a u, S w ≤ P.criticalLevel / 2) → I u ≤ η := by
    intro a u ha0 hau hIa hSw
    have hdec := I_le_exp_decay_of_S_le_half h hβ hT hI ha0 (by linarith) hSw
    have hexp_le : exp (-((P.σ + P.g) / 2 * (u - a))) ≤ η / C₂ := by
      have h1 : log (C₂ / η) ≤ (P.σ + P.g) / 2 * (u - a) := by
        have h3 : max 0 (log (C₂ / η)) ≤ (P.σ + P.g) / 2 * T_dec := by
          dsimp [T_dec]
          have : (P.σ + P.g) / 2 * ((2 / (P.σ + P.g)) * max 0 (log (C₂ / η)) + 1) =
              max 0 (log (C₂ / η)) + (P.σ + P.g) / 2 := by field_simp [hσg.ne']
          linarith
        exact le_trans (le_max_right _ _) (le_trans h3 (by nlinarith))
      have h2 : -((P.σ + P.g) / 2 * (u - a)) ≤ log (η / C₂) := by
        rw [log_div hη.ne' hC₂.ne']; rw [log_div hC₂.ne' hη.ne'] at h1; linarith
      calc exp (-((P.σ + P.g) / 2 * (u - a))) ≤ exp (log (η / C₂)) := exp_le_exp.mpr h2
        _ = η / C₂ := exp_log (div_pos hη hC₂)
    calc I u ≤ exp (-((P.σ + P.g) / 2 * (u - a))) * I a := hdec
      _ ≤ (η / C₂) * C₂ := mul_le_mul hexp_le hIa (hI a ha0) (div_pos hη hC₂).le
      _ = η := div_mul_cancel₀ η hC₂.ne'
  have hS_visits : ∃ t₁ ≥ T_b, δ_S ≤ S t₁ := by
    by_contra hnot
    push Not at hnot
    have hI_small : ∀ t ≥ T_b + T_dec, I t ≤ η := fun t ht =>
      hI_decay_le hT_b0 ht (hIC₂_on T_b le_rfl)
        (fun w hw => le_trans (hnot w hw.1.le).le (min_le_left _ _))
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((T_b + T_dec) / T)
    have hn₁T : T_b + T_dec < (n₁ : ℝ) * T := (div_lt_iff₀ hT).mp hn₁
    have hc0 : 0 < S (n₁ * T) := hSpos (n₁ * T) (by positivity)
    have hlim' : Tendsto (fun k : ℕ =>
        q' ^ k * |(S (n₁ * T))⁻¹ - (P'.fixedPoint T p)⁻¹|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq'0.le hq'1).mul_const
        |(S (n₁ * T))⁻¹ - (P'.fixedPoint T p)⁻¹|
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hlim'.eventually (gt_mem_nhds (inv_pos.mpr hfp')))
    have hI_on : ∀ u ∈ Icc ((n₁ : ℝ) * T) (((n₁ : ℝ) + k) * T), I u ≤ η := fun u hu =>
      hI_small u (le_trans hn₁T.le hu.1)
    have hge := S_ge_strobe_iterate_of_I_le h hβ.le hT hp_lt1 hS hS0 hA' hc0 n₁ k
      le_rfl hI_on k le_rfl
    have hinv_lt : ((P'.strobe T p)^[k] (S (n₁ * T)))⁻¹ < 2 * (P'.fixedPoint T p)⁻¹ := by
      have h1 := inv_strobe_iterate_sub (P := P') hA' hT hp1' hc0 k
      have h2 := hk k le_rfl
      have h3 : q' ^ k * ((S (n₁ * T))⁻¹ - (P'.fixedPoint T p)⁻¹) < (P'.fixedPoint T p)⁻¹ := by
        calc q' ^ k * ((S (n₁ * T))⁻¹ - (P'.fixedPoint T p)⁻¹)
            ≤ |q' ^ k * ((S (n₁ * T))⁻¹ - (P'.fixedPoint T p)⁻¹)| := le_abs_self _
          _ = q' ^ k * |(S (n₁ * T))⁻¹ - (P'.fixedPoint T p)⁻¹| := by
              rw [abs_mul, abs_of_pos (pow_pos hq'0 k)]
          _ < (P'.fixedPoint T p)⁻¹ := h2
      dsimp [q'] at h3
      linarith
    have hval_gt : P'.fixedPoint T p / 2 < (P'.strobe T p)^[k] (S (n₁ * T)) := by
      have hpos := strobe_iterate_pos (P := P') hA' hT hp_lt1 hc0 k
      rw [← inv_lt_inv₀ hpos (half_pos hfp')]
      have : (P'.fixedPoint T p / 2)⁻¹ = 2 * (P'.fixedPoint T p)⁻¹ := by field_simp [hfp'.ne']
      rwa [this]
    have hlt_δ : S (((n₁ + k : ℕ) : ℝ) * T) < δ_S :=
      hnot _ (le_trans (by linarith) (le_trans hn₁T.le (by push_cast; nlinarith)))
    have hδ_le : δ_S ≤ P'.fixedPoint T p / 2 := min_le_right _ _
    linarith
  obtain ⟨t₁, ht₁_ge, hSt₁⟩ := hS_visits
  have ht₁0 : 0 ≤ t₁ := le_trans hT_b0 ht₁_ge
  refine ⟨t₁, ht₁_ge, fun t ht => ?_⟩
  by_cases hge_δ : δ_S ≤ S t
  · have hc₁_le : c₁ ≤ δ_S := by
      have h1 : (1 - p) ^ (K_dec + 2) ≤ 1 :=
        pow_le_one₀ (sub_pos.mpr hp_lt1).le (by linarith)
      have h2 : exp (-M_S * ((K_dec + 2 : ℝ) * T)) ≤ 1 :=
        exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ (K_dec + 2 : ℝ) * T by positivity])
      have h3 : (1 - p) ^ (K_dec + 2) * exp (-M_S * ((K_dec + 2 : ℝ) * T)) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_pos.mpr hp_lt1).le _)) (by linarith)
      dsimp [c₁]; nlinarith
    exact le_trans hc₁_le hge_δ
  · push Not at hge_δ
    let E : Set ℝ := {u ∈ Icc t₁ t | δ_S ≤ S u}
    have hE_ne : E.Nonempty := ⟨t₁, ⟨le_rfl, ht⟩, hSt₁⟩
    have hE_bdd : BddAbove E := ⟨t, fun _ hu => hu.1.2⟩
    let t₀ : ℝ := sSup E
    have ht₁t₀ : t₁ ≤ t₀ := le_csSup hE_bdd ⟨⟨le_rfl, ht⟩, hSt₁⟩
    have ht₀t : t₀ ≤ t := csSup_le hE_ne fun _ hu => hu.1.2
    have ht₀0 : 0 ≤ t₀ := le_trans ht₁0 ht₁t₀
    have hS_below : ∀ u ∈ Ioo t₀ t, S u < δ_S := by
      intro u hu
      by_contra hge; push Not at hge
      have : u ≤ t₀ := le_csSup hE_bdd ⟨⟨le_trans ht₁t₀ hu.1.le, hu.2.le⟩, hge⟩
      linarith [hu.1]
    have hSt₀ : (1 - p) * δ_S ≤ S t₀ := by
      by_cases hmem_t₀ : δ_S ≤ S t₀
      · nlinarith
      · push Not at hmem_t₀
        have hleft_seq : ∀ ε > 0, ∃ u ∈ Ioo (t₀ - ε) t₀, δ_S ≤ S u := by
          intro ε hε
          obtain ⟨u, huE, hu_gt⟩ := exists_lt_of_lt_csSup hE_ne (show t₀ - ε < t₀ by linarith)
          have hu_le : u ≤ t₀ := le_csSup hE_bdd huE
          have hu_ne : u ≠ t₀ := fun h => by rw [h] at huE; linarith [huE.2]
          exact ⟨u, ⟨hu_gt, lt_of_le_of_ne hu_le hu_ne⟩, huE.2⟩
        have hmem₀ := period_mem_Ico hT ht₀0
        set n₀ := ⌊t₀ / T⌋₊
        by_cases hgrid : t₀ = (n₀ : ℝ) * T
        · have hn₀_pos : n₀ ≠ 0 := by
            intro h0
            have ht₀_eq : t₀ = 0 := by rw [hgrid, h0, Nat.cast_zero, zero_mul]
            have ht₁_eq : t₁ = 0 := le_antisymm (ht₀_eq ▸ ht₁t₀) ht₁0
            rw [ht₀_eq, ← ht₁_eq] at hmem_t₀; linarith
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_pos
          obtain ⟨L, hL, hSp⟩ := h.pulse_S k
          have ht₀_k : t₀ = ((k : ℝ) + 1) * T := by rw [hgrid, hk]; push_cast; ring
          have hL_ge : δ_S ≤ L := by
            by_contra hL_lt; push Not at hL_lt
            have hnhds := hL.eventually (gt_mem_nhds hL_lt)
            rw [eventually_nhdsWithin_iff] at hnhds
            obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp hnhds
            obtain ⟨u, hu, hSu⟩ := hleft_seq ε hε
            have h1 : dist u (((k : ℝ) + 1) * T) < ε := by
              rw [← ht₀_k, Real.dist_eq, abs_of_neg (by linarith [hu.2])]; linarith [hu.1]
            have h2 : u < ((k : ℝ) + 1) * T := ht₀_k ▸ hu.2
            linarith [hε' h1 h2]
          rw [ht₀_k, hSp]
          exact mul_le_mul_of_nonneg_left hL_ge (sub_pos.mpr hp_lt1).le
        · have ht₀_oo : t₀ ∈ Ioo ((n₀ : ℝ) * T) (((n₀ : ℝ) + 1) * T) :=
            ⟨lt_of_le_of_ne hmem₀.1 (Ne.symm hgrid), hmem₀.2⟩
          have hc_t₀ := (h.hasDerivAt_S n₀ t₀ ht₀_oo).continuousAt
          have hnhds := hc_t₀.tendsto.eventually (gt_mem_nhds hmem_t₀)
          obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp hnhds
          obtain ⟨u, hu, hSu⟩ := hleft_seq ε hε
          have h1 : dist u t₀ < ε := by
            rw [Real.dist_eq, abs_of_neg (by linarith [hu.2])]; linarith [hu.1]
          linarith [hε' h1]
    by_cases hshort : t - t₀ ≤ (K_dec : ℝ) * T
    · have hdec := S_ge_decay h hβ.le hT hp_lt1 hS ht₀0 ht₀t
        (fun u hu => hSC₁_on u (le_trans ht₁_ge (le_trans ht₁t₀ hu.1)))
        (fun u hu => hIC₂_on u (le_trans ht₁_ge (le_trans ht₁t₀ hu.1)))
      have hfl_diff : ⌊t / T⌋₊ - ⌊t₀ / T⌋₊ ≤ K_dec + 1 := by
        have h1 : (⌊t / T⌋₊ : ℝ) ≤ t / T := Nat.floor_le (div_nonneg (le_trans ht₀0 ht₀t) hT.le)
        have h2 : t₀ / T < (⌊t₀ / T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t₀ / T)
        have h3 : t / T - t₀ / T ≤ K_dec := by rw [← sub_div]; exact (div_le_iff₀ hT).mpr hshort
        have h4 : (⌊t / T⌋₊ : ℝ) < (⌊t₀ / T⌋₊ : ℝ) + (K_dec : ℝ) + 1 := by linarith
        have h5 : ⌊t / T⌋₊ < ⌊t₀ / T⌋₊ + K_dec + 1 := by exact_mod_cast h4
        omega
      have hpow_ge : (1 - p) ^ (K_dec + 1) ≤ (1 - p) ^ (⌊t / T⌋₊ - ⌊t₀ / T⌋₊) :=
        pow_le_pow_of_le_one (sub_pos.mpr hp_lt1).le (by linarith) hfl_diff
      have hexp_ge : exp (-M_S * ((K_dec + 2 : ℝ) * T)) ≤ exp (-M_S * (t - t₀)) :=
        exp_le_exp.mpr (by nlinarith)
      calc c₁ = (1 - p) ^ (K_dec + 1) * exp (-M_S * ((K_dec + 2 : ℝ) * T)) * ((1 - p) * δ_S) := by
            dsimp [c₁]; rw [pow_succ]; ring
        _ ≤ (1 - p) ^ (⌊t / T⌋₊ - ⌊t₀ / T⌋₊) * exp (-M_S * (t - t₀)) * S t₀ := by
            have h1 := mul_le_mul hpow_ge hexp_ge (exp_pos _).le
              (pow_nonneg (sub_pos.mpr hp_lt1).le _)
            exact mul_le_mul h1 hSt₀ (mul_pos (sub_pos.mpr hp_lt1) hδ_S).le
              (mul_nonneg (pow_nonneg (sub_pos.mpr hp_lt1).le _) (exp_pos _).le)
        _ ≤ S t := hdec
    · push Not at hshort
      let t_dec : ℝ := t₀ + T_dec
      have hT_dec_le : T_dec ≤ ((K_dec : ℝ) - 1) * T := by
        have h2 : T_dec ≤ (⌈T_dec / T⌉₊ : ℝ) * T := (div_le_iff₀ hT).mp (Nat.le_ceil _)
        have h3 : (⌈T_dec / T⌉₊ : ℝ) ≤ (K_dec : ℝ) - 1 := by dsimp [K_dec]; push_cast; linarith
        nlinarith
      let n₁ : ℕ := ⌈t_dec / T⌉₊
      have ht_dec_le_n₁ : t_dec ≤ (n₁ : ℝ) * T := (div_le_iff₀ hT).mp (Nat.le_ceil _)
      have hn₁_lt : (n₁ : ℝ) * T < t_dec + T := by
        have h1 : (n₁ : ℝ) < t_dec / T + 1 := Nat.ceil_lt_add_one (by dsimp [t_dec]; positivity)
        have h2 := mul_lt_mul_of_pos_right h1 hT
        rwa [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at h2
      have hn₁_le_t : (n₁ : ℝ) * T ≤ t := by linarith
      have hn₁_sub : (n₁ : ℝ) * T - t₀ ≤ (K_dec : ℝ) * T := by dsimp [t_dec] at *; linarith
      have hI_le_η : ∀ u ∈ Icc ((n₁ : ℝ) * T) t, I u ≤ η := fun u hu =>
        hI_decay_le ht₀0 (le_trans ht_dec_le_n₁ hu.1) (hIC₂_on t₀ (le_trans ht₁_ge ht₁t₀))
          (fun w hw => le_trans (hS_below w ⟨hw.1, lt_of_lt_of_le hw.2 hu.2⟩).le (min_le_left _ _))
      have hSn₁ : (1 - p) ^ (K_dec + 2) * exp (-M_S * ((K_dec : ℝ) * T)) * δ_S ≤ S (n₁ * T) := by
        have hdec := S_ge_decay h hβ.le hT hp_lt1 hS ht₀0
          (show t₀ ≤ (n₁ : ℝ) * T by dsimp [t_dec] at ht_dec_le_n₁; linarith)
          (fun u hu => hSC₁_on u (le_trans ht₁_ge (le_trans ht₁t₀ hu.1)))
          (fun u hu => hIC₂_on u (le_trans ht₁_ge (le_trans ht₁t₀ hu.1)))
        have hfl_diff : ⌊(n₁ : ℝ) * T / T⌋₊ - ⌊t₀ / T⌋₊ ≤ K_dec + 1 := by
          have h1 : (⌊(n₁ : ℝ) * T / T⌋₊ : ℝ) ≤ (n₁ : ℝ) * T / T :=
            Nat.floor_le (div_nonneg (by positivity) hT.le)
          have h2 : t₀ / T < (⌊t₀ / T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t₀ / T)
          have h3 : (n₁ : ℝ) * T / T - t₀ / T ≤ K_dec := by
            rw [← sub_div]; exact (div_le_iff₀ hT).mpr hn₁_sub
          have h4 : (⌊(n₁ : ℝ) * T / T⌋₊ : ℝ) < (⌊t₀ / T⌋₊ : ℝ) + (K_dec : ℝ) + 1 := by linarith
          have h5 : ⌊(n₁ : ℝ) * T / T⌋₊ < ⌊t₀ / T⌋₊ + K_dec + 1 := by exact_mod_cast h4
          omega
        have hpow_ge : (1 - p) ^ (K_dec + 1) ≤ (1 - p) ^ (⌊(n₁ : ℝ) * T / T⌋₊ - ⌊t₀ / T⌋₊) :=
          pow_le_pow_of_le_one (sub_pos.mpr hp_lt1).le (by linarith) hfl_diff
        have hexp_ge : exp (-M_S * ((K_dec : ℝ) * T)) ≤ exp (-M_S * ((n₁ : ℝ) * T - t₀)) :=
          exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn₁_sub (neg_nonpos.mpr hM_S))
        calc (1 - p) ^ (K_dec + 2) * exp (-M_S * ((K_dec : ℝ) * T)) * δ_S
            = (1 - p) ^ (K_dec + 1) * exp (-M_S * ((K_dec : ℝ) * T)) * ((1 - p) * δ_S) := by
              rw [pow_succ]; ring
          _ ≤ (1 - p) ^ (⌊(n₁ : ℝ) * T / T⌋₊ - ⌊t₀ / T⌋₊) *
                exp (-M_S * ((n₁ : ℝ) * T - t₀)) * S t₀ := by
              have h1 := mul_le_mul hpow_ge hexp_ge (exp_pos _).le
                (pow_nonneg (sub_pos.mpr hp_lt1).le _)
              exact mul_le_mul h1 hSt₀ (mul_pos (sub_pos.mpr hp_lt1) hδ_S).le
                (mul_nonneg (pow_nonneg (sub_pos.mpr hp_lt1).le _) (exp_pos _).le)
          _ ≤ S (n₁ * T) := hdec
      set n := ⌊t / T⌋₊
      have hmem_t := period_mem_Ico hT (le_trans ht₀0 ht₀t)
      change t ∈ Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T) at hmem_t
      have hn₁n : n₁ ≤ n := Nat.le_floor ((le_div_iff₀ hT).mpr hn₁_le_t)
      have hgrid_inc : ∀ m, n₁ + m ≤ n → S (n₁ * T) ≤ S (((n₁ + m : ℕ) : ℝ) * T) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have hprev := ih (Nat.le_of_succ_le hm)
          have hm_le_t : (((n₁ + m : ℕ) : ℝ) + 1) * T ≤ t := by
            have : ((n₁ + m + 1 : ℕ) : ℝ) * T ≤ (n : ℝ) * T :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hT.le
            have heq : (((n₁ + m : ℕ) : ℝ) + 1) * T = ((n₁ + m + 1 : ℕ) : ℝ) * T := by
              push_cast; ring
            exact le_trans (heq ▸ this) hmem_t.1
          have hI_step : ∀ u ∈ Icc (((n₁ + m : ℕ) : ℝ) * T) (((n₁ + m : ℕ) + 1) * T), I u ≤ η :=
            fun u hu => hI_le_η u ⟨le_trans (mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.le_add_right n₁ m) hT.le) hu.1, le_trans hu.2 hm_le_t⟩
          have hstep := (logistic_le_S_period h hβ.le hT hp_lt1 hS hS0 hA' (n₁ + m) hI_step).2
          have hSm_lt : S (((n₁ + m : ℕ) : ℝ) * T) < P'.fixedPoint T p := by
            have hlt_t : ((n₁ + m : ℕ) : ℝ) * T < t := by linarith only [hm_le_t, hT]
            have hgt_t₀ : t₀ < ((n₁ + m : ℕ) : ℝ) * T := by
              have h1 : (n₁ : ℝ) * T ≤ ((n₁ + m : ℕ) : ℝ) * T :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right n₁ m) hT.le
              linarith only [ht_dec_le_n₁, hT_dec, h1]
            exact lt_trans (hS_below _ ⟨hgt_t₀, hlt_t⟩)
              (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hfp'))
          have hSm_pos := hSpos (((n₁ + m : ℕ) : ℝ) * T) (by positivity)
          have hstrobe_ge : S (((n₁ + m : ℕ) : ℝ) * T) ≤
              P'.strobe T p (S (((n₁ + m : ℕ) : ℝ) * T)) := by
            rw [← inv_le_inv₀ (strobe_pos (P := P') hA' hT hp_lt1 hSm_pos) hSm_pos]
            have hsub := inv_strobe_sub (P := P') hA' hT hp1' hSm_pos
            have hpos_diff : 0 < (S (((n₁ + m : ℕ) : ℝ) * T))⁻¹ - (P'.fixedPoint T p)⁻¹ :=
              sub_pos.mpr ((inv_lt_inv₀ hfp' hSm_pos).mpr hSm_lt)
            dsimp [q'] at hq'1
            have hmul := mul_lt_mul_of_pos_right hq'1 hpos_diff
            linarith only [hsub, hmul]
          have heq : (((n₁ + (m + 1) : ℕ) : ℝ) * T) = (((n₁ + m : ℕ) : ℝ) + 1) * T := by
            push_cast; ring
          rw [heq]
          exact le_trans hprev (le_trans hstrobe_ge hstep)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn₁n
      have hSn_ge : S (n₁ * T) ≤ S (n * T) := by rw [hd]; exact hgrid_inc d hd.symm.le
      have hn₁_le_n_real : (n₁ : ℝ) * T ≤ (n : ℝ) * T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn₁n) hT.le
      have ht₀_le_nT : t₀ ≤ (n : ℝ) * T := by dsimp [t_dec] at ht_dec_le_n₁; linarith
      have hdec_last := S_ge_decay h hβ.le hT hp_lt1 hS (by positivity) hmem_t.1
        (fun u hu => hSC₁_on u (le_trans ht₁_ge (le_trans ht₁t₀ (le_trans ht₀_le_nT hu.1))))
        (fun u hu => hIC₂_on u (le_trans ht₁_ge (le_trans ht₁t₀ (le_trans ht₀_le_nT hu.1))))
      have hfl_eq : ⌊t / T⌋₊ - ⌊(n : ℝ) * T / T⌋₊ = 0 := by
        rw [mul_div_cancel_right₀ _ hT.ne', Nat.floor_natCast]; omega
      dsimp only at hdec_last
      rw [hfl_eq, pow_zero, one_mul] at hdec_last
      have hexp_ge : exp (-M_S * (2 * T)) ≤ exp (-M_S * (t - (n : ℝ) * T)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (by linarith only [hmem_t.2, hT]) (neg_nonpos.mpr hM_S))
      have hexp_comb : exp (-M_S * (2 * T)) * exp (-M_S * ((K_dec : ℝ) * T)) =
          exp (-M_S * ((K_dec + 2 : ℝ) * T)) := by rw [← exp_add]; congr 1; ring
      have hc₁_eq : c₁ = exp (-M_S * (2 * T)) *
          ((1 - p) ^ (K_dec + 2) * exp (-M_S * ((K_dec : ℝ) * T)) * δ_S) := by
        dsimp [c₁]
        rw [← hexp_comb]; ring
      change c₁ ≤ S t
      rw [hc₁_eq]
      exact le_trans (mul_le_mul hexp_ge (le_trans hSn₁ hSn_ge) (by positivity) (exp_pos _).le)
        hdec_last

private lemma I_grow_step_of_I_le {P : Params} {T p η γ c₁ : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hβ : 0 < P.β₀) (hT : 0 < T) (hp0 : 0 < p) (hp_lt1 : p < 1)
    (hγ : 0 < γ) (hc₁ : 0 < c₁) (hA' : 0 < P.A - P.β₀ * η)
    (hp1' : p < 1 - exp (-((P.A - P.β₀ * η) * T)))
    (hγ' : γ < P.β₀ * ((P.A - P.β₀ * η) * T + log (1 - p)) - (P.σ + P.g) * T)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0)
    (N_rec : ℕ)
    (hN_rec : ∀ m ≥ N_rec,
      (((1 - p) * exp ((P.A - P.β₀ * η) * T))⁻¹) ^ m *
        (c₁⁻¹ + ((Params.mk (P.A - P.β₀ * η) P.β₀ P.σ P.g).fixedPoint T p)⁻¹) <
        (γ / (2 * P.β₀ * T)) / ((P.A - P.β₀ * η) ^ 2))
    {n₀ m : ℕ} (hm : N_rec ≤ m) (hSn₀ : c₁ ≤ S (n₀ * T))
    (hI_on : ∀ u ∈ Icc ((n₀ : ℝ) * T) (((n₀ : ℝ) + ((m + 1 : ℕ) : ℝ)) * T), I u ≤ η) :
    I (((n₀ + m : ℕ) : ℝ) * T) * exp (γ / 2) ≤ I ((((n₀ + m : ℕ) : ℝ) + 1) * T) := by
  let A' : ℝ := P.A - P.β₀ * η
  let P' : Params := ⟨A', P.β₀, P.σ, P.g⟩
  have hfp' : 0 < P'.fixedPoint T p := (P'.fixedPoint_pos_iff hA' hT).mpr hp1'
  let ε₂ : ℝ := γ / (2 * P.β₀ * T)
  let δ₂ : ℝ := ε₂ / (A' ^ 2)
  let q' : ℝ := ((1 - p) * exp (A' * T))⁻¹
  have hq'0 : 0 < q' := inv_pos.mpr (mul_pos (sub_pos.mpr hp_lt1) (exp_pos _))
  have hiter := S_ge_strobe_iterate_of_I_le h hβ.le hT hp_lt1 hS hS0 hA' hc₁ n₀ (m + 1)
    hSn₀ hI_on m (Nat.le_succ m)
  have hI_step : ∀ u ∈ Icc (((n₀ + m : ℕ) : ℝ) * T) (((n₀ + m : ℕ) + 1) * T), I u ≤ η := by
    intro u hu
    apply hI_on u
    refine ⟨le_trans (by push_cast; nlinarith) hu.1, le_trans hu.2 (by push_cast; nlinarith)⟩
  let L : ℝ → ℝ := fun u => logistic A' A' (P'.fixedPoint T p) (u - ((n₀ + m : ℕ) : ℝ) * T) - ε₂
  have hL_cont : ContinuousOn L (Icc (((n₀ + m : ℕ) : ℝ) * T) (((n₀ + m : ℕ) + 1) * T)) :=
    (continuousOn_logistic_piece (P := P') hA' hT hp1' (n₀ + m)).sub continuousOn_const
  have hLS : ∀ u ∈ Ioo (((n₀ + m : ℕ) : ℝ) * T) (((n₀ + m : ℕ) + 1) * T), L u ≤ S u := by
    intro u hu
    let s := u - ((n₀ + m : ℕ) : ℝ) * T
    have hs : s ∈ Ico 0 T := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu_eq : ((n₀ + m : ℕ) : ℝ) * T + s = u := by dsimp [s]; ring
    have hxm_pos := strobe_iterate_pos (P := P') hA' hT hp_lt1 hc₁ m
    have hS_ge : logistic A' A' ((P'.strobe T p)^[m] c₁) s ≤ S u := by
      rw [← hu_eq]
      exact le_trans (logistic_mono_x hA' hxm_pos hiter hs.1)
        ((logistic_le_S_period h hβ.le hT hp_lt1 hS hS0 hA' (n₀ + m) hI_step).1 s hs)
    have hlog_pos := logistic_pos_of_pos hA' hxm_pos hs.1
    have hlogstar_pos := logistic_pos_of_pos hA' hfp' hs.1
    have hlogstar_le : logistic A' A' (P'.fixedPoint T p) s ≤ A' := by
      have := (diseaseFree_bounds (P := P') hA' hT hp0.le hp1' (((n₀ + m : ℕ) : ℝ) * T + s)).2
      rwa [P'.diseaseFree_eq_logistic hA' hT hp0.le hp_lt1 (n₀ + m) hs] at this
    have hinv_diff : (logistic A' A' ((P'.strobe T p)^[m] c₁) s)⁻¹ -
        (logistic A' A' (P'.fixedPoint T p) s)⁻¹ < δ₂ := by
      rw [inv_logistic_eq hA' hxm_pos hs.1, inv_logistic_eq hA' hfp' hs.1]
      have h1 : (1 / A' + exp (-(A' * s)) * (((P'.strobe T p)^[m] c₁)⁻¹ - 1 / A')) -
          (1 / A' + exp (-(A' * s)) * ((P'.fixedPoint T p)⁻¹ - 1 / A')) =
          exp (-(A' * s)) * (q' ^ m * (c₁⁻¹ - (P'.fixedPoint T p)⁻¹)) := by
        rw [← inv_strobe_iterate_sub (P := P') hA' hT hp1' hc₁ m]; ring
      rw [h1]
      have hexp_le1 : exp (-(A' * s)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hs.1])
      have h2 : c₁⁻¹ - (P'.fixedPoint T p)⁻¹ ≤ c₁⁻¹ + (P'.fixedPoint T p)⁻¹ := by
        linarith [inv_pos.mpr hfp']
      have h3 : q' ^ m * (c₁⁻¹ - (P'.fixedPoint T p)⁻¹) < δ₂ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (pow_pos hq'0 m).le) (hN_rec m hm)
      have hε₂_pos : 0 < ε₂ := by dsimp [ε₂]; positivity
      have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h3 (exp_pos _))
        (by nlinarith [hexp_le1, hδ₂_pos])
    have hL_le : logistic A' A' (P'.fixedPoint T p) s - ε₂ ≤
        logistic A' A' ((P'.strobe T p)^[m] c₁) s := by
      have hε₂_pos : 0 < ε₂ := by dsimp [ε₂]; positivity
      by_cases hle : logistic A' A' ((P'.strobe T p)^[m] c₁) s ≤
          logistic A' A' (P'.fixedPoint T p) s
      · have hdiff : logistic A' A' (P'.fixedPoint T p) s -
            logistic A' A' ((P'.strobe T p)^[m] c₁) s =
            logistic A' A' (P'.fixedPoint T p) s * logistic A' A' ((P'.strobe T p)^[m] c₁) s *
              ((logistic A' A' ((P'.strobe T p)^[m] c₁) s)⁻¹ -
                (logistic A' A' (P'.fixedPoint T p) s)⁻¹) := by
          dsimp only [A']; field_simp [hlog_pos.ne', hlogstar_pos.ne']
        have hnn : 0 ≤ (logistic A' A' ((P'.strobe T p)^[m] c₁) s)⁻¹ -
            (logistic A' A' (P'.fixedPoint T p) s)⁻¹ :=
          sub_nonneg.mpr ((inv_le_inv₀ hlogstar_pos hlog_pos).mpr hle)
        have hprod : logistic A' A' (P'.fixedPoint T p) s *
            logistic A' A' ((P'.strobe T p)^[m] c₁) s ≤ A' ^ 2 := by nlinarith
        have hlt : logistic A' A' (P'.fixedPoint T p) s -
            logistic A' A' ((P'.strobe T p)^[m] c₁) s < ε₂ := by
          rw [hdiff]
          calc logistic A' A' (P'.fixedPoint T p) s * logistic A' A' ((P'.strobe T p)^[m] c₁) s *
                ((logistic A' A' ((P'.strobe T p)^[m] c₁) s)⁻¹ -
                  (logistic A' A' (P'.fixedPoint T p) s)⁻¹)
              ≤ A' ^ 2 * ((logistic A' A' ((P'.strobe T p)^[m] c₁) s)⁻¹ -
                  (logistic A' A' (P'.fixedPoint T p) s)⁻¹) :=
                mul_le_mul_of_nonneg_right hprod hnn
            _ < A' ^ 2 * δ₂ := mul_lt_mul_of_pos_left hinv_diff (by positivity)
            _ = ε₂ := by dsimp [δ₂, A']; field_simp [hA'.ne']
        linarith
      · push Not at hle; linarith [hε₂_pos]
    exact le_trans hL_le hS_ge
  have hper := I_period_ge_of_S_ge h hβ.le hT hI (n₀ + m) hL_cont hLS
  have hint_ge : γ / 2 ≤ ∫ u in (((n₀ + m : ℕ) : ℝ) * T)..(((n₀ + m : ℕ) + 1) * T),
      (P.β₀ * L u - (P.σ + P.g)) := by
    have hsub : ∀ u, P.β₀ * L u - (P.σ + P.g) =
        P.β₀ * logistic A' A' (P'.fixedPoint T p) (u - ((n₀ + m : ℕ) : ℝ) * T) +
          (-(P.β₀ * ε₂) - (P.σ + P.g)) := fun u => by dsimp [L]; ring
    simp_rw [hsub]
    have hint1 : IntervalIntegrable (fun u => P.β₀ *
        logistic A' A' (P'.fixedPoint T p) (u - ((n₀ + m : ℕ) : ℝ) * T)) volume
        (((n₀ + m : ℕ) : ℝ) * T) (((n₀ + m : ℕ) + 1) * T) :=
      ((continuousOn_logistic_piece (P := P') hA' hT hp1' (n₀ + m)).const_mul
        P.β₀).intervalIntegrable_of_Icc (by nlinarith)
    rw [intervalIntegral.integral_add hint1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      logistic_intervalIntegral_eq_diseaseFree (P := P') hA' hT hp0.le hp_lt1 (n₀ + m),
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    have hlen : (((n₀ + m : ℕ) : ℝ) + 1) * T - ((n₀ + m : ℕ) : ℝ) * T = T := by ring
    rw [hlen]
    have hε₂_eq : P.β₀ * ε₂ * T = γ / 2 := by dsimp [ε₂]; field_simp [hβ.ne', hT.ne']
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hint_ge) (hI _ (by positivity))) hper

/-- Uniform eventual lower bound `c₂ ≤ I(t)` for Theorem A (4). -/
private lemma eventually_I_ge_c₂ {P : Params} {T p η γ c₁ : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g)
    (hT : 0 < T) (hp0 : 0 < p) (hp_lt1 : p < 1) (hη : 0 < η) (hγ : 0 < γ) (hc₁ : 0 < c₁)
    (hA' : 0 < P.A - P.β₀ * η) (hp1' : p < 1 - exp (-((P.A - P.β₀ * η) * T)))
    (hγ' : γ < P.β₀ * ((P.A - P.β₀ * η) * T + log (1 - p)) - (P.σ + P.g) * T)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0) (hI0 : 0 < I 0)
    (N_rec : ℕ)
    (hN_rec : ∀ m ≥ N_rec,
      (((1 - p) * exp ((P.A - P.β₀ * η) * T))⁻¹) ^ m *
        (c₁⁻¹ + ((Params.mk (P.A - P.β₀ * η) P.β₀ P.σ P.g).fixedPoint T p)⁻¹) <
        (γ / (2 * P.β₀ * T)) / ((P.A - P.β₀ * η) ^ 2))
    {t₁ : ℝ} (ht₁0 : 0 ≤ t₁) (hS_ge_c₁ : ∀ t ≥ t₁, c₁ ≤ S t) :
    ∃ t₂ ≥ t₁, ∀ t ≥ t₂, η * exp (-((P.σ + P.g) * ((N_rec + 3 : ℝ) * T))) ≤ I t := by
  let c₂ : ℝ := η * exp (-((P.σ + P.g) * ((N_rec + 3 : ℝ) * T)))
  have hIpos := I_pos_on_Ici h hβ.le hT hS hI hI0
  have hI_grow_step : ∀ n₀ m : ℕ, N_rec ≤ m → c₁ ≤ S (n₀ * T) →
      (∀ u ∈ Icc ((n₀ : ℝ) * T) (((n₀ : ℝ) + ((m + 1 : ℕ) : ℝ)) * T), I u ≤ η) →
      I (((n₀ + m : ℕ) : ℝ) * T) * exp (γ / 2) ≤ I ((((n₀ + m : ℕ) : ℝ) + 1) * T) :=
    fun _ _ hm hSn₀ hI_on => I_grow_step_of_I_le h hβ hT hp0 hp_lt1 hγ hc₁ hA' hp1' hγ'
      hS hI hS0 N_rec hN_rec hm hSn₀ hI_on
  have hI_visits : ∃ t₂ ≥ t₁, η ≤ I t₂ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (t₁ / T)
    have hn₀T : t₁ < (n₀ : ℝ) * T := (div_lt_iff₀ hT).mp hn₀
    have hgrow : ∀ k : ℕ,
        I (((n₀ + N_rec : ℕ) : ℝ) * T) * exp (γ / 2) ^ k ≤
          I (((n₀ + N_rec + k : ℕ) : ℝ) * T) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hI_grow_step n₀ (N_rec + k) (Nat.le_add_right N_rec k)
          (hS_ge_c₁ _ hn₀T.le) (fun u hu => (hnot u (le_trans hn₀T.le hu.1)).le)
        have harg : (((n₀ + (N_rec + k) : ℕ) : ℝ) + 1) * T =
            ((n₀ + N_rec + (k + 1) : ℕ) : ℝ) * T := by push_cast; ring
        have harg2 : ((n₀ + (N_rec + k) : ℕ) : ℝ) * T = ((n₀ + N_rec + k : ℕ) : ℝ) * T := by
          push_cast; ring
        rw [harg, harg2] at hstep
        rw [pow_succ]
        exact le_trans (by nlinarith [exp_pos (γ / 2)]) hstep
    have hI0_pos := hIpos (((n₀ + N_rec : ℕ) : ℝ) * T) (by positivity)
    have hgt1 : 1 < exp (γ / 2) := one_lt_exp_iff.mpr (half_pos hγ)
    have htop := (tendsto_pow_atTop_atTop_of_one_lt hgt1).const_mul_atTop hI0_pos
    obtain ⟨k, hk⟩ := eventually_atTop.mp (htop.eventually_gt_atTop η)
    have h1 := hgrow k
    have h2 := hnot (((n₀ + N_rec + k : ℕ) : ℝ) * T) (le_trans hn₀T.le (by push_cast; nlinarith))
    linarith [hk k le_rfl]
  obtain ⟨t₂, ht₂_ge, hIt₂⟩ := hI_visits
  have ht₂0 : 0 ≤ t₂ := le_trans ht₁0 ht₂_ge
  refine ⟨t₂, ht₂_ge, fun t ht => ?_⟩
  by_cases hge_η : η ≤ I t
  · have hc₂_le : c₂ ≤ η := by
      dsimp [c₂]
      have hexp : exp (-((P.σ + P.g) * ((N_rec + 3 : ℝ) * T))) ≤ 1 :=
        exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ (N_rec + 3 : ℝ) * T by positivity])
      nlinarith
    exact le_trans hc₂_le hge_η
  · push Not at hge_η
    let E : Set ℝ := {u ∈ Icc t₂ t | η ≤ I u}
    have hE_ne : E.Nonempty := ⟨t₂, ⟨le_rfl, ht⟩, hIt₂⟩
    have hE_bdd : BddAbove E := ⟨t, fun _ hu => hu.1.2⟩
    let t₀ : ℝ := sSup E
    have ht₂t₀ : t₂ ≤ t₀ := le_csSup hE_bdd ⟨⟨le_rfl, ht⟩, hIt₂⟩
    have ht₀t : t₀ ≤ t := csSup_le hE_ne fun _ hu => hu.1.2
    have ht₀0 : 0 ≤ t₀ := le_trans ht₂0 ht₂t₀
    have hI_below : ∀ u ∈ Ioo t₀ t, I u < η := by
      intro u hu
      by_contra hge; push Not at hge
      have : u ≤ t₀ := le_csSup hE_bdd ⟨⟨le_trans ht₂t₀ hu.1.le, hu.2.le⟩, hge⟩
      linarith [hu.1]
    have hIt₀ : η ≤ I t₀ := by
      by_contra hlt; push Not at hlt
      have hc_t₀ := (continuousOn_I_Ici h hT t₀ ht₀0).tendsto
      have hnhds := hc_t₀.eventually (gt_mem_nhds hlt)
      rw [eventually_nhdsWithin_iff] at hnhds
      obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp hnhds
      obtain ⟨u, huE, hu_gt⟩ := exists_lt_of_lt_csSup hE_ne (show t₀ - ε < t₀ by linarith)
      have hu_le : u ≤ t₀ := le_csSup hE_bdd huE
      have hdist : dist u t₀ < ε := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
      have hu0 : 0 ≤ u := le_trans ht₂0 huE.1.1
      linarith [hε' hdist hu0, huE.2]
    by_cases hshort : t - t₀ ≤ ((N_rec : ℝ) + 2) * T
    · have hdec := I_ge_exp_decay h hβ.le hT hS hI ht₀0 ht₀t
      have hexp_ge : exp (-((P.σ + P.g) * ((N_rec + 3 : ℝ) * T))) ≤
          exp (-((P.σ + P.g) * (t - t₀))) :=
        exp_le_exp.mpr (by nlinarith)
      calc c₂ = exp (-((P.σ + P.g) * ((N_rec + 3 : ℝ) * T))) * η := by dsimp [c₂]; ring
        _ ≤ exp (-((P.σ + P.g) * (t - t₀))) * I t₀ :=
            mul_le_mul hexp_ge hIt₀ hη.le (exp_pos _).le
        _ ≤ I t := hdec
    · push Not at hshort
      let n₀ : ℕ := ⌊t₀ / T⌋₊ + 1
      have ht₀_lt_n₀ : t₀ < (n₀ : ℝ) * T := by
        have h1 : t₀ / T < (⌊t₀ / T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t₀ / T)
        simpa [n₀, Nat.cast_add, Nat.cast_one] using (div_lt_iff₀ hT).mp h1
      have hn₀_le : (n₀ : ℝ) * T ≤ t₀ + T := by
        have h2 := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht₀0 hT.le))
        dsimp only [n₀]
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith only [h2]
      set n := ⌊t / T⌋₊
      have hmem_t := period_mem_Ico hT (le_trans ht₀0 ht₀t)
      change t ∈ Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T) at hmem_t
      have hn₁_le_n : n₀ + N_rec ≤ n := by
        have h1 : ((n₀ + N_rec : ℕ) : ℝ) * T ≤ t := by
          rw [Nat.cast_add, add_mul]
          have hshort' : (N_rec : ℝ) * T + 2 * T < t - t₀ := by
            have := hshort
            rw [add_mul] at this
            exact this
          linarith only [hn₀_le, hshort', hT]
        exact Nat.le_floor ((le_div_iff₀ hT).mpr h1)
      have hI_on : ∀ u ∈ Icc ((n₀ : ℝ) * T) ((n : ℝ) * T), I u ≤ η := by
        intro u hu
        rcases eq_or_lt_of_le (le_trans hu.2 hmem_t.1) with rfl | hlt
        · exact hge_η.le
        · exact (hI_below u ⟨lt_of_lt_of_le ht₀_lt_n₀ hu.1, hlt⟩).le
      have hgrid_inc : ∀ m, n₀ + N_rec + m ≤ n →
          I (((n₀ + N_rec : ℕ) : ℝ) * T) ≤ I (((n₀ + N_rec + m : ℕ) : ℝ) * T) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have hprev := ih (Nat.le_of_succ_le hm)
          have hI_sub : ∀ u ∈ Icc ((n₀ : ℝ) * T) (((n₀ : ℝ) + ((N_rec + m + 1 : ℕ) : ℝ)) * T),
              I u ≤ η := by
            intro u hu
            apply hI_on u
            refine ⟨hu.1, le_trans hu.2 ?_⟩
            have hle : ((n₀ + N_rec + m + 1 : ℕ) : ℝ) * T ≤ (n : ℝ) * T :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hT.le
            have heq : ((n₀ : ℝ) + ((N_rec + m + 1 : ℕ) : ℝ)) * T =
                ((n₀ + N_rec + m + 1 : ℕ) : ℝ) * T := by push_cast; ring
            exact heq ▸ hle
          have hstep := hI_grow_step n₀ (N_rec + m) (Nat.le_add_right N_rec m)
            (hS_ge_c₁ _ (le_trans ht₂_ge (le_trans ht₂t₀ ht₀_lt_n₀.le))) hI_sub
          have hexp_ge1 : 1 ≤ exp (γ / 2) := one_le_exp (half_pos hγ).le
          have hge1 : I (((n₀ + (N_rec + m) : ℕ) : ℝ) * T) ≤
              I ((((n₀ + (N_rec + m) : ℕ) : ℝ) + 1) * T) :=
            le_trans (by nlinarith [hI (((n₀ + (N_rec + m) : ℕ) : ℝ) * T) (by positivity)]) hstep
          have harg1 : ((n₀ + (N_rec + m) : ℕ) : ℝ) * T = ((n₀ + N_rec + m : ℕ) : ℝ) * T := by
            push_cast; ring
          have harg2 : (((n₀ + (N_rec + m) : ℕ) : ℝ) + 1) * T =
              ((n₀ + N_rec + (m + 1) : ℕ) : ℝ) * T := by push_cast; ring
          rw [harg1, harg2] at hge1
          exact le_trans hprev hge1
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn₁_le_n
      have hIn_ge : I (((n₀ + N_rec : ℕ) : ℝ) * T) ≤ I (n * T) := by
        rw [hd]; exact hgrid_inc d hd.symm.le
      have hdec1 := I_ge_exp_decay h hβ.le hT hS hI ht₀0
        (show t₀ ≤ ((n₀ + N_rec : ℕ) : ℝ) * T from
          le_trans ht₀_lt_n₀.le (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.le_add_right n₀ N_rec) hT.le))
      have hdec2 := I_ge_exp_decay h hβ.le hT hS hI (by positivity) hmem_t.1
      have hdt1 : ((n₀ + N_rec : ℕ) : ℝ) * T - t₀ ≤ ((N_rec : ℝ) + 1) * T := by
        push_cast; linarith
      have hdt2 : t - (n : ℝ) * T ≤ T := by linarith [hmem_t.2]
      have hexp_ge : exp (-((P.σ + P.g) * ((N_rec + 3 : ℝ) * T))) ≤
          exp (-((P.σ + P.g) * (t - (n : ℝ) * T))) *
            exp (-((P.σ + P.g) * (((n₀ + N_rec : ℕ) : ℝ) * T - t₀))) := by
        rw [← exp_add]; apply exp_le_exp.mpr; nlinarith
      calc c₂ = exp (-((P.σ + P.g) * ((N_rec + 3 : ℝ) * T))) * η := by dsimp [c₂]; ring
        _ ≤ (exp (-((P.σ + P.g) * (t - (n : ℝ) * T))) *
              exp (-((P.σ + P.g) * (((n₀ + N_rec : ℕ) : ℝ) * T - t₀)))) * I t₀ :=
            mul_le_mul hexp_ge hIt₀ hη.le (by positivity)
        _ = exp (-((P.σ + P.g) * (t - (n : ℝ) * T))) *
              (exp (-((P.σ + P.g) * (((n₀ + N_rec : ℕ) : ℝ) * T - t₀))) * I t₀) := by ring
        _ ≤ exp (-((P.σ + P.g) * (t - (n : ℝ) * T))) * I (n * T) :=
            mul_le_mul_of_nonneg_left (le_trans hdec1 hIn_ge) (exp_pos _).le
        _ ≤ I t := hdec2

/-- **Theorem A (4): permanence below the transcritical curve.** For `A, β₀, σ + g, T > 0`,
`S_c < A` and `0 < p < p₂(T)`, there are constants `c₁ > 0`, `c₂ > 0`, `C₁` and `C₂` such that every
solution `(S, I)` that is nonnegative on `[0, ∞)` and has `S(0) > 0` and `I(0) > 0` eventually
satisfies `c₁ ≤ S(t) ≤ C₁` and `c₂ ≤ I(t) ≤ C₂`; the time from which these bounds hold may depend on
the solution.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Definition 3 (2)
and Theorem A (4), and Section 10. -/
theorem permanent_of_lt_p₂ (P : Params) {T p : ℝ} (hA : 0 < P.A) (hβ : 0 < P.β₀)
    (hσg : 0 < P.σ + P.g) (hc : P.criticalLevel < P.A) (hT : 0 < T) (hp0 : 0 < p)
    (hp₂ : p < P.p₂ T) :
    ∃ c₁ c₂ C₁ C₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ S I : ℝ → ℝ, P.IsSolution T p S I →
      (∀ t, 0 ≤ t → 0 ≤ S t) → (∀ t, 0 ≤ t → 0 ≤ I t) → 0 < S 0 → 0 < I 0 →
        ∀ᶠ t in atTop, c₁ ≤ S t ∧ S t ≤ C₁ ∧ c₂ ≤ I t ∧ I t ≤ C₂ := by
  have _ := P.p₂_pos hT hc
  have hSc_pos : 0 < P.criticalLevel := div_pos hσg hβ
  have hp₁ : p < P.p₁ T := lt_trans hp₂ (P.p₂_lt_p₁ hT hSc_pos)
  have hp_lt1 : p < 1 := lt_trans hp₁ P.p₁_lt_one
  let C₁ : ℝ := P.A + 1
  let C₂ : ℝ := (P.A + P.σ + P.g) ^ 2 / (4 * (P.σ + P.g)) + 1
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  have hRp_gt : 1 < P.pulseReproductionNumber T p :=
    (P.one_lt_pulseReproductionNumber_iff hA hβ hσg hT hp0.le hp_lt1).mpr hp₂
  have hint_pos : 0 < P.β₀ * (P.A * T + log (1 - p)) - (P.σ + P.g) * T := by
    rw [Params.pulseReproductionNumber, P.intervalIntegral_diseaseFree hA hT hp0.le hp_lt1,
      Params.criticalLevel] at hRp_gt
    have hpos : 0 < (P.σ + P.g) / P.β₀ * T := mul_pos (div_pos hσg hβ) hT
    rw [one_div_mul_eq_div, one_lt_div hpos] at hRp_gt
    have hmul := mul_lt_mul_of_pos_left hRp_gt hβ
    have : P.β₀ * ((P.σ + P.g) / P.β₀ * T) = (P.σ + P.g) * T := by field_simp [hβ.ne']
    linarith
  let γ : ℝ := (P.β₀ * (P.A * T + log (1 - p)) - (P.σ + P.g) * T) / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hA_nhds : ∀ᶠ a in 𝓝 P.A, 0 < a ∧ p < 1 - exp (-(a * T)) ∧
      γ < P.β₀ * (a * T + log (1 - p)) - (P.σ + P.g) * T := by
    filter_upwards [lt_mem_nhds hA,
      (by fun_prop : ContinuousAt (fun a : ℝ => 1 - exp (-(a * T))) P.A).eventually
        (lt_mem_nhds hp₁),
      (by fun_prop : ContinuousAt
        (fun a : ℝ => P.β₀ * (a * T + log (1 - p)) - (P.σ + P.g) * T) P.A).eventually
        (lt_mem_nhds
          (show γ < P.β₀ * (P.A * T + log (1 - p)) - (P.σ + P.g) * T by
            dsimp [γ]; linarith))] with a h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hA_nhds
  let η : ℝ := min (r / (2 * P.β₀)) C₂
  have hη : 0 < η := lt_min (div_pos hr (by positivity)) hC₂
  let A' : ℝ := P.A - P.β₀ * η
  have hdistA' : dist A' P.A < r := by
    rw [Real.dist_eq, show A' - P.A = -(P.β₀ * η) by dsimp [A']; ring, abs_neg,
      abs_of_pos (mul_pos hβ hη)]
    have hη1 : η ≤ r / (2 * P.β₀) := min_le_left _ _
    have := mul_le_mul_of_nonneg_left hη1 hβ.le
    have heq : P.β₀ * (r / (2 * P.β₀)) = r / 2 := by field_simp [hβ.ne']
    linarith
  obtain ⟨hA', hp1', hγ'⟩ := hball hdistA'
  let P' : Params := ⟨A', P.β₀, P.σ, P.g⟩
  have hfp' : 0 < P'.fixedPoint T p := (P'.fixedPoint_pos_iff hA' hT).mpr hp1'
  let δ_S : ℝ := min (P.criticalLevel / 2) (P'.fixedPoint T p / 2)
  have hδ_S : 0 < δ_S := lt_min (half_pos hSc_pos) (half_pos hfp')
  let T_dec : ℝ := (2 / (P.σ + P.g)) * max 0 (log (C₂ / η)) + 1
  let K_dec : ℕ := ⌈T_dec / T⌉₊ + 2
  let M_S : ℝ := |P.A| + C₁ + P.β₀ * C₂
  let c₁ : ℝ := (1 - p) ^ (K_dec + 2) * exp (-M_S * ((K_dec + 2 : ℝ) * T)) * δ_S
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    exact mul_pos (mul_pos (pow_pos (sub_pos.mpr hp_lt1) _) (exp_pos _)) hδ_S
  let q' : ℝ := ((1 - p) * exp (A' * T))⁻¹
  have hq'0 : 0 < q' := inv_pos.mpr (mul_pos (sub_pos.mpr hp_lt1) (exp_pos _))
  have hq'1 : q' < 1 := strobe_contraction_lt_one (P := P') hp1'
  have hlim_rec : Tendsto (fun k : ℕ => q' ^ k * (c₁⁻¹ + (P'.fixedPoint T p)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq'0.le hq'1).mul_const
      (c₁⁻¹ + (P'.fixedPoint T p)⁻¹)
  obtain ⟨N_rec, hN_rec⟩ := eventually_atTop.mp
    (hlim_rec.eventually (gt_mem_nhds (by positivity : 0 < (γ / (2 * P.β₀ * T)) / (A' ^ 2))))
  let c₂ : ℝ := η * exp (-((P.σ + P.g) * ((N_rec + 3 : ℝ) * T)))
  have hc₂ : 0 < c₂ := mul_pos hη (exp_pos _)
  refine ⟨c₁, c₂, C₁, C₂, hc₁, hc₂, ?_⟩
  intro S I h hS hI hS0 hI0
  have hSC₁_ev : ∀ᶠ t in atTop, S t ≤ C₁ := by
    filter_upwards [eventually_S_le_diseaseFree_add h hA hβ.le hT hp0.le hp₁ hS hI hS0
      zero_lt_one] with t ht
    linarith [(diseaseFree_bounds hA hT hp0.le hp₁ t).2]
  have hIC₂_ev : ∀ᶠ t in atTop, I t ≤ C₂ := by
    filter_upwards [eventually_S_add_I_le h hσg hT hp0.le hS,
      eventually_ge_atTop (0 : ℝ)] with t ht ht0
    linarith [hS t ht0]
  obtain ⟨T_up, hT_up⟩ := eventually_atTop.mp (hSC₁_ev.and hIC₂_ev)
  let T_b : ℝ := max T_up 0
  have hT_b0 : 0 ≤ T_b := le_max_right _ _
  have hSC₁_on : ∀ t ≥ T_b, S t ≤ C₁ := fun t ht => (hT_up t (le_trans (le_max_left _ _) ht)).1
  have hIC₂_on : ∀ t ≥ T_b, I t ≤ C₂ := fun t ht => (hT_up t (le_trans (le_max_left _ _) ht)).2
  obtain ⟨t₁, ht₁_ge, hS_ge_c₁⟩ := eventually_S_ge_c₁ h hA hβ hσg hT hp0 hp_lt1 hη hC₁ hC₂
    hA' hp1' hS hI hS0 hT_b0 hSC₁_on hIC₂_on
  obtain ⟨t₂, ht₂_ge, hI_ge_c₂⟩ := eventually_I_ge_c₂ h hβ hσg hT hp0 hp_lt1 hη hγ hc₁
    hA' hp1' hγ' hS hI hS0 hI0 N_rec hN_rec (le_trans hT_b0 ht₁_ge) hS_ge_c₁
  filter_upwards [eventually_ge_atTop t₂] with t ht
  exact ⟨hS_ge_c₁ t (le_trans ht₂_ge ht), hSC₁_on t (le_trans ht₁_ge (le_trans ht₂_ge ht)),
    hI_ge_c₂ t ht, hIC₂_on t (le_trans ht₁_ge (le_trans ht₂_ge ht))⟩

/-! ### Theorem A (5): convergence to the endemic equilibrium without vaccination -/

private lemma barbalat {f : ℝ → ℝ} {L : ℝ}
    (hf_uc : UniformContinuousOn f (Ici 0))
    (hf_cont : ContinuousOn f (Ici 0))
    (hint : Tendsto (fun t => ∫ u in (0 : ℝ)..t, f u) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (ε / 2) (half_pos hε)
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hlim : Tendsto (fun t => (∫ u in (0 : ℝ)..(t + δ), f u) - ∫ u in (0 : ℝ)..t, f u)
      atTop (𝓝 (L - L)) :=
    (hint.comp (tendsto_id.atTop_add tendsto_const_nhds)).sub hint
  rw [sub_self] at hlim
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (hlim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε * δ / 2)))
  refine ⟨max T₀ 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have h1 : IntervalIntegrable f volume 0 t :=
    (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht0
  have h2 : IntervalIntegrable f volume t (t + δ) :=
    (hf_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0))).intervalIntegrable_of_Icc
      (by linarith)
  have hsub : (∫ u in (0 : ℝ)..(t + δ), f u) - ∫ u in (0 : ℝ)..t, f u = ∫ u in t..(t + δ), f u := by
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hball : |∫ u in t..(t + δ), f u| < ε * δ / 2 := by
    have := Metric.mem_ball.mp (hT₀ t htT₀)
    rwa [Real.dist_eq, sub_zero, hsub] at this
  have hclose : ∀ u ∈ Icc t (t + δ), |f u - f t| ≤ ε / 2 := by
    intro u hu
    have hdist : dist u t < δ₀ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
      dsimp [δ] at hu; linarith [hu.2]
    have := huc u (le_trans ht0 hu.1) t ht0 hdist
    rw [Real.dist_eq] at this; exact this.le
  have hint_diff : |∫ u in t..(t + δ), (f u - f t)| ≤ (ε / 2) * δ := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + δ)
      (f := fun u => f u - f t) (C := ε / 2) (fun u hu => by
        rw [uIoc_of_le (by linarith)] at hu
        exact hclose u ⟨hu.1.le, hu.2⟩)
    rw [Real.norm_eq_abs, show t + δ - t = δ by ring, abs_of_pos hδ] at hnorm
    linarith
  have hsplit : ∫ u in t..(t + δ), (f u - f t) = (∫ u in t..(t + δ), f u) - δ * f t := by
    rw [intervalIntegral.integral_sub h2 intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul, add_sub_cancel_left]
  rw [hsplit] at hint_diff
  have habs_ft : δ * |f t| < ε * δ := by
    have htri : |δ * f t| ≤ |∫ u in t..(t + δ), f u| + |(∫ u in t..(t + δ), f u) - δ * f t| := by
      simpa [sub_sub_cancel] using
        abs_sub (∫ u in t..(t + δ), f u) ((∫ u in t..(t + δ), f u) - δ * f t)
    rw [abs_mul, abs_of_pos hδ] at htri
    linarith
  rw [Real.dist_eq, sub_zero]
  nlinarith

private lemma integral_eq_sub_of_piecewise_deriv {T : ℝ} (hT : 0 < T) {F f : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Ici 0)) (hf_cont : ContinuousOn f (Ici 0))
    (hFd : ∀ n : ℕ, ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T), HasDerivAt F (f t) t) :
    ∀ t ≥ 0, ∫ u in (0 : ℝ)..t, f u = F t - F 0 := by
  have hpiece : ∀ n : ℕ, ∀ u v : ℝ,
      u ∈ Icc ((n : ℝ) * T) ((n + 1) * T) → v ∈ Icc ((n : ℝ) * T) ((n + 1) * T) → u ≤ v →
      ∫ w in u..v, f w = F v - F u := by
    intro n u v hu hv huv
    have hu0 : 0 ≤ u := le_trans (by positivity) hu.1
    have hsub : Icc u v ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu0)
    have hf_c : ContinuousOn f (Icc u v) := hf_cont.mono hsub
    let G : ℝ → ℝ := fun w => F w - ∫ z in u..w, f z
    have hI_c : ContinuousOn (fun w => ∫ z in u..w, f z) (Icc u v) := by
      have hint : IntegrableOn f (uIcc u v) volume := by
        rw [uIcc_of_le huv]; exact hf_c.integrableOn_Icc
      have := intervalIntegral.continuousOn_primitive_interval hint
      rwa [uIcc_of_le huv] at this
    have hG_c : ContinuousOn G (Icc u v) := (hF_cont.mono hsub).sub hI_c
    have hderiv0 : ∀ z ∈ interior (Icc u v), deriv G z = 0 := by
      intro z hz
      rw [interior_Icc] at hz
      have hz_oo : z ∈ Ioo ((n : ℝ) * T) ((n + 1) * T) :=
        ⟨lt_of_le_of_lt hu.1 hz.1, lt_of_lt_of_le hz.2 hv.2⟩
      have hId := integral_hasDerivAt_of_continuousOn hf_c huv hz
      have hd : HasDerivAt G 0 z := by
        have h1 := (hFd n z hz_oo).sub hId
        convert h1 using 1; ring
      exact hd.deriv
    have hdiff_G : DifferentiableOn ℝ G (interior (Icc u v)) := by
      intro z hz
      rw [interior_Icc] at hz
      have hz_oo : z ∈ Ioo ((n : ℝ) * T) ((n + 1) * T) :=
        ⟨lt_of_le_of_lt hu.1 hz.1, lt_of_lt_of_le hz.2 hv.2⟩
      exact ((hFd n z hz_oo).sub
        (integral_hasDerivAt_of_continuousOn hf_c huv hz)).differentiableAt.differentiableWithinAt
    have hG_mono : MonotoneOn G (Icc u v) :=
      monotoneOn_of_deriv_nonneg (convex_Icc u v) hG_c hdiff_G fun z hz => (hderiv0 z hz).ge
    have hG_anti : AntitoneOn G (Icc u v) :=
      antitoneOn_of_deriv_nonpos (convex_Icc u v) hG_c hdiff_G fun z hz => (hderiv0 z hz).le
    have hconst : G v = G u :=
      le_antisymm (hG_anti ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv)
        (hG_mono ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv)
    dsimp [G] at hconst
    simp only [intervalIntegral.integral_same, sub_zero] at hconst
    linarith
  have hgrid : ∀ n : ℕ, ∫ u in (0 : ℝ)..(n * T), f u = F (n * T) - F 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hp := hpiece k (k * T) ((k + 1) * T) ⟨le_rfl, by nlinarith⟩ ⟨by nlinarith, le_rfl⟩
        (by nlinarith)
      have hint1 : IntervalIntegrable f volume 0 (k * T) :=
        (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (by positivity)
      have hint2 : IntervalIntegrable f volume (k * T) ((k + 1) * T) :=
        ((hf_cont.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr (by positivity)))).intervalIntegrable_of_Icc (by nlinarith))
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      push_cast; linarith
  intro t ht
  have hmem := period_mem_Ico hT ht
  set n := ⌊t / T⌋₊
  have hp := hpiece n (n * T) t ⟨le_rfl, by nlinarith⟩ (Ico_subset_Icc_self hmem) hmem.1
  have hint1 : IntervalIntegrable f volume 0 (n * T) :=
    (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (by positivity)
  have hint2 : IntervalIntegrable f volume (n * T) t :=
    (hf_cont.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by positivity)))).intervalIntegrable_of_Icc
      hmem.1
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  linarith [hgrid n]

private lemma lip_of_piecewise_deriv {T L : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (_hL : 0 ≤ L) (hf_c : ContinuousOn f (Ici 0))
    (hfd : ∀ n : ℕ, ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T), ∃ d, HasDerivAt f d t ∧ |d| ≤ L) :
    ∀ u ≥ 0, ∀ v ≥ 0, |f v - f u| ≤ L * |v - u| := by
  have hle : ∀ u ≥ 0, ∀ v ≥ u, |f v - f u| ≤ L * (v - u) := by
    have hpiece : ∀ n : ℕ, ∀ a b : ℝ,
        a ∈ Icc ((n : ℝ) * T) ((n + 1) * T) → b ∈ Icc ((n : ℝ) * T) ((n + 1) * T) → a ≤ b →
        |f b - f a| ≤ L * (b - a) := by
      intro n a b ha hb hab
      have ha0 : 0 ≤ a := le_trans (by positivity) ha.1
      have hsub : Icc a b ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha0)
      have h1 : MonotoneOn (fun t => f t + L * t) (Icc a b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
          ((hf_c.mono hsub).add (continuous_const.mul continuous_id).continuousOn) ?_ ?_
        · intro t ht; rw [interior_Icc] at ht
          obtain ⟨d, hd, _⟩ := hfd n t ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩
          exact (hd.add ((hasDerivAt_id t).const_mul L)).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          obtain ⟨d, hd, hdL⟩ := hfd n t ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩
          have h2 : HasDerivAt (fun w => f w + L * w) (d + L) t := by
            convert hd.add ((hasDerivAt_id t).const_mul L) using 1
            · ext w; rfl
            · ring
          rw [h2.deriv]; linarith [(abs_le.mp hdL).1]
      have h2 : AntitoneOn (fun t => f t - L * t) (Icc a b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
          ((hf_c.mono hsub).sub (continuous_const.mul continuous_id).continuousOn) ?_ ?_
        · intro t ht; rw [interior_Icc] at ht
          obtain ⟨d, hd, _⟩ := hfd n t ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩
          exact (hd.sub ((hasDerivAt_id t).const_mul L)).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          obtain ⟨d, hd, hdL⟩ := hfd n t ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩
          have h2' : HasDerivAt (fun w => f w - L * w) (d - L) t := by
            convert hd.sub ((hasDerivAt_id t).const_mul L) using 1
            · ext w; rfl
            · ring
          rw [h2'.deriv]; linarith [(abs_le.mp hdL).2]
      have hm1 := h1 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      have hm2 := h2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    intro u hu v huv
    set n₀ := ⌊u / T⌋₊
    set n := ⌊v / T⌋₊
    have hn₀n : n₀ ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right huv hT.le)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn₀n
    have hu_mem := period_mem_Ico hT hu
    have hv_mem := period_mem_Ico hT (le_trans hu huv)
    change u ∈ Ico ((n₀ : ℝ) * T) (((n₀ : ℝ) + 1) * T) at hu_mem
    change v ∈ Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T) at hv_mem
    cases d with
    | zero =>
      have hn_eq : n = n₀ := by omega
      rw [hn_eq] at hv_mem
      exact hpiece n₀ u v (Ico_subset_Icc_self hu_mem) (Ico_subset_Icc_self hv_mem) huv
    | succ d =>
      have hchain : ∀ k : ℕ,
          |f (((n₀ + k + 1 : ℕ) : ℝ) * T) - f (((n₀ : ℝ) + 1) * T)| ≤
            L * (((n₀ + k + 1 : ℕ) : ℝ) * T - ((n₀ : ℝ) + 1) * T) := by
        intro k
        induction k with
        | zero => simp [Nat.cast_add, Nat.cast_one]
        | succ k ih =>
          have hp := hpiece (n₀ + k + 1) (((n₀ + k + 1 : ℕ) : ℝ) * T)
            ((((n₀ + k + 1 : ℕ) : ℝ) + 1) * T) ⟨le_rfl, by nlinarith⟩ ⟨by nlinarith, le_rfl⟩
            (by nlinarith)
          have harg : (((n₀ + k + 1 : ℕ) : ℝ) + 1) * T = ((n₀ + (k + 1) + 1 : ℕ) : ℝ) * T := by
            push_cast; ring
          rw [harg] at hp
          have htri := abs_sub_le (f (((n₀ + (k + 1) + 1 : ℕ) : ℝ) * T))
            (f (((n₀ + k + 1 : ℕ) : ℝ) * T)) (f (((n₀ : ℝ) + 1) * T))
          linarith
      have h1 := hpiece n₀ u (((n₀ : ℝ) + 1) * T) (Ico_subset_Icc_self hu_mem)
        ⟨by nlinarith, le_rfl⟩ hu_mem.2.le
      have h2 := hchain d
      have hn_eq : n₀ + d + 1 = n := by omega
      rw [hn_eq] at h2
      have h3 := hpiece n ((n : ℝ) * T) v ⟨le_rfl, by nlinarith⟩ (Ico_subset_Icc_self hv_mem)
        hv_mem.1
      have htri1 := abs_sub_le (f v) (f ((n : ℝ) * T)) (f u)
      have htri2 := abs_sub_le (f ((n : ℝ) * T)) (f (((n₀ : ℝ) + 1) * T)) (f u)
      linarith
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]; exact hle u hu v huv
  · rw [abs_sub_comm (f v), abs_sub_comm v, abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hle v hv u hvu

private lemma endemic_S_bounds_and_tendsto (P : Params) {T : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) (hc : P.criticalLevel < P.A) (hT : 0 < T)
    {S I : ℝ → ℝ} (h : P.IsSolution T 0 S I) (hS : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0) (hI0 : 0 < I 0)
    (hS_cont : ContinuousOn S (Ici 0)) (hI_cont : ContinuousOn I (Ici 0)) :
    ∃ M L_S L_I : ℝ, 0 ≤ M ∧ 0 ≤ L_S ∧ 0 ≤ L_I ∧
      (∀ t ≥ 0, S t ≤ M) ∧ (∀ t ≥ 0, I t ≤ M) ∧
      (∀ u ≥ 0, ∀ v ≥ 0, |S v - S u| ≤ L_S * |v - u|) ∧
      (∀ u ≥ 0, ∀ v ≥ 0, |I v - I u| ≤ L_I * |v - u|) ∧
      Tendsto S atTop (𝓝 P.criticalLevel) := by
  have hSpos := S_pos_on_Ici h hβ.le hT zero_lt_one hS hS0
  have hIpos := I_pos_on_Ici h hβ.le hT hS hI hI0
  let Sstar : ℝ := P.criticalLevel
  let Istar : ℝ := (P.A - P.criticalLevel) / P.β₀
  have hSstar : 0 < Sstar := div_pos hσg hβ
  have hIstar : 0 < Istar := div_pos (sub_pos.mpr hc) hβ
  let ψ : ℝ → ℝ → ℝ := fun c x => x - c - c * log (x / c)
  have hψ_nn : ∀ {c x : ℝ}, 0 < c → 0 < x → 0 ≤ ψ c x := by
    intro c x hc0 hx0
    have h1 := log_le_sub_one_of_pos (div_pos hx0 hc0)
    have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hc0.ne'] at h2
    dsimp [ψ]; linarith
  let V : ℝ → ℝ := fun t => ψ Sstar (S t) + ψ Istar (I t)
  have hV_cont : ContinuousOn V (Ici 0) := by
    have h1 : ContinuousOn (fun t => ψ Sstar (S t)) (Ici 0) :=
      (hS_cont.sub continuousOn_const).sub
        (continuousOn_const.mul ((hS_cont.div_const Sstar).log
          (fun t ht => (div_pos (hSpos t ht) hSstar).ne')))
    have h2 : ContinuousOn (fun t => ψ Istar (I t)) (Ici 0) :=
      (hI_cont.sub continuousOn_const).sub
        (continuousOn_const.mul ((hI_cont.div_const Istar).log
          (fun t ht => (div_pos (hIpos t ht) hIstar).ne')))
    exact h1.add h2
  have hV_deriv : ∀ n : ℕ, ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
      HasDerivAt V (-(S t - Sstar) ^ 2) t := by
    intro n t ht
    have ht0 : 0 ≤ t := le_trans (by positivity) ht.1.le
    have hSt := hSpos t ht0
    have hIt := hIpos t ht0
    have hdS := h.hasDerivAt_S n t ht
    have hdI := h.hasDerivAt_I n t ht
    have hlogS : HasDerivAt (fun u => log (S u / Sstar))
        ((S t * (P.A - S t) - P.β₀ * I t * S t) / S t) t := by
      have h1 := (hdS.div_const Sstar).log (div_pos hSt hSstar).ne'
      convert h1 using 1; field_simp [hSt.ne', hSstar.ne']
    have hlogI : HasDerivAt (fun u => log (I u / Istar))
        ((P.β₀ * I t * S t - (P.σ + P.g) * I t) / I t) t := by
      have h1 := (hdI.div_const Istar).log (div_pos hIt hIstar).ne'
      convert h1 using 1; field_simp [hIt.ne', hIstar.ne']
    have hdV := ((hdS.sub_const Sstar).sub (hlogS.const_mul Sstar)).add
      ((hdI.sub_const Istar).sub (hlogI.const_mul Istar))
    convert hdV using 1
    have hA_eq : P.A = Sstar + P.β₀ * Istar := by
      dsimp [Sstar, Istar]; field_simp [hβ.ne']; ring
    have hσg_eq : P.σ + P.g = P.β₀ * Sstar := by
      dsimp [Sstar, Params.criticalLevel]; field_simp [hβ.ne']
    rw [hA_eq, hσg_eq]
    field_simp [hSt.ne', hIt.ne']
    ring
  have hV_ftc : ∀ t ≥ 0, V t + ∫ u in (0 : ℝ)..t, (S u - Sstar) ^ 2 = V 0 := by
    intro t ht
    have hneg_cont : ContinuousOn (fun u => -(S u - Sstar) ^ 2) (Ici 0) :=
      ((hS_cont.sub continuousOn_const).pow 2).neg
    have h1 := integral_eq_sub_of_piecewise_deriv hT hV_cont hneg_cont hV_deriv t ht
    rw [intervalIntegral.integral_neg] at h1
    linarith
  have hV_le : ∀ t ≥ 0, V t ≤ V 0 := fun t ht => by
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..t, (S u - Sstar) ^ 2 :=
      intervalIntegral.integral_nonneg ht (fun u _ => sq_nonneg _)
    linarith [hV_ftc t ht]
  have hψ_bdd : ∀ {c x B : ℝ}, 0 < c → 0 < x → 0 ≤ B → ψ c x ≤ B → x ≤ 2 * (B + c) := by
    intro c x B hc0 hx0 hB hle
    have hlog2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_half : log (x / (2 * c)) ≤ x / (2 * c) - 1 :=
      log_le_sub_one_of_pos (div_pos hx0 (by positivity))
    have hlog_split : log (x / c) = log 2 + log (x / (2 * c)) := by
      rw [← log_mul (by norm_num) (div_pos hx0 (by positivity)).ne']
      congr 1; field_simp [hc0.ne']
    have h1 : c * log (x / c) ≤ x / 2 := by
      rw [hlog_split]
      have h2 := mul_le_mul_of_nonneg_left (add_le_add hlog2 hlog_half) hc0.le
      have h3 : c * (1 + (x / (2 * c) - 1)) = x / 2 := by field_simp [hc0.ne']; ring
      linarith
    dsimp [ψ] at hle; linarith
  have hV0_nn : 0 ≤ V 0 := add_nonneg (hψ_nn hSstar hS0) (hψ_nn hIstar hI0)
  let M : ℝ := 2 * (V 0 + max Sstar Istar)
  have hS_bdd : ∀ t ≥ 0, S t ≤ M := fun t ht => by
    have h1 : ψ Sstar (S t) ≤ V 0 := by linarith [hV_le t ht, hψ_nn hIstar (hIpos t ht)]
    have h2 := hψ_bdd hSstar (hSpos t ht) hV0_nn h1
    dsimp [M]; linarith [le_max_left Sstar Istar]
  have hI_bdd : ∀ t ≥ 0, I t ≤ M := fun t ht => by
    have h1 : ψ Istar (I t) ≤ V 0 := by linarith [hV_le t ht, hψ_nn hSstar (hSpos t ht)]
    have h2 := hψ_bdd hIstar (hIpos t ht) hV0_nn h1
    dsimp [M]; linarith [le_max_right Sstar Istar]
  let L_S : ℝ := M * (P.A + M + P.β₀ * M)
  let L_I : ℝ := M * (P.β₀ * M + (P.σ + P.g))
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hS_lip : ∀ u ≥ 0, ∀ v ≥ 0, |S v - S u| ≤ L_S * |v - u| :=
    lip_of_piecewise_deriv hT (by dsimp [L_S]; positivity) hS_cont fun n t ht => by
      have ht0 : 0 ≤ t := le_trans (by positivity) ht.1.le
      refine ⟨_, h.hasDerivAt_S n t ht, ?_⟩
      have h1 : |S t * (P.A - S t) - P.β₀ * I t * S t| = S t * |P.A - S t - P.β₀ * I t| := by
        rw [show S t * (P.A - S t) - P.β₀ * I t * S t = S t * (P.A - S t - P.β₀ * I t) by ring,
          abs_mul, abs_of_nonneg (hS t ht0)]
      rw [h1]
      have h2 : |P.A - S t - P.β₀ * I t| ≤ P.A + M + P.β₀ * M := by
        rw [abs_le]; constructor <;> nlinarith [hS t ht0, hS_bdd t ht0, hI t ht0, hI_bdd t ht0]
      exact mul_le_mul (hS_bdd t ht0) h2 (abs_nonneg _) hM0
  have hI_lip : ∀ u ≥ 0, ∀ v ≥ 0, |I v - I u| ≤ L_I * |v - u| :=
    lip_of_piecewise_deriv hT (by dsimp [L_I]; positivity) hI_cont fun n t ht => by
      have ht0 : 0 ≤ t := le_trans (by positivity) ht.1.le
      refine ⟨_, h.hasDerivAt_I n t ht, ?_⟩
      have h1 : |P.β₀ * I t * S t - (P.σ + P.g) * I t| = I t * |P.β₀ * S t - (P.σ + P.g)| := by
        rw [show P.β₀ * I t * S t - (P.σ + P.g) * I t = I t * (P.β₀ * S t - (P.σ + P.g)) by ring,
          abs_mul, abs_of_nonneg (hI t ht0)]
      rw [h1]
      have h2 : |P.β₀ * S t - (P.σ + P.g)| ≤ P.β₀ * M + (P.σ + P.g) := by
        rw [abs_le]; constructor <;> nlinarith [hS t ht0, hS_bdd t ht0]
      exact mul_le_mul (hI_bdd t ht0) h2 (abs_nonneg _) hM0
  have hF_mono : MonotoneOn (fun t => ∫ u in (0 : ℝ)..t, (S u - Sstar) ^ 2) (Ici 0) := by
    intro a ha b hb hab
    have hint1 : IntervalIntegrable (fun u => (S u - Sstar) ^ 2) volume 0 a :=
      (((hS_cont.mono Icc_subset_Ici_self).sub continuousOn_const).pow 2).intervalIntegrable_of_Icc
        ha
    have hint2 : IntervalIntegrable (fun u => (S u - Sstar) ^ 2) volume a b :=
      (((hS_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).sub
        continuousOn_const).pow 2).intervalIntegrable_of_Icc hab
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hnn : 0 ≤ ∫ u in a..b, (S u - Sstar) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun u _ => sq_nonneg _)
    linarith
  have hF_bdd : BddAbove ((fun t => ∫ u in (0 : ℝ)..t, (S u - Sstar) ^ 2) '' Ici 0) := by
    refine ⟨V 0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hVt_nn : 0 ≤ V t := add_nonneg (hψ_nn hSstar (hSpos t ht)) (hψ_nn hIstar (hIpos t ht))
    linarith [hV_ftc t ht]
  let L_sq : ℝ := sSup ((fun t => ∫ u in (0 : ℝ)..t, (S u - Sstar) ^ 2) '' Ici 0)
  have hF_tendsto : Tendsto (fun t => ∫ u in (0 : ℝ)..t, (S u - Sstar) ^ 2) atTop (𝓝 L_sq) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hne : ((fun t => ∫ u in (0 : ℝ)..t, (S u - Sstar) ^ 2) '' Ici 0).Nonempty :=
      ⟨0, 0, le_rfl, by simp⟩
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne (show L_sq - ε < L_sq by linarith)
    refine ⟨t₀, fun t ht => ?_⟩
    have h1 := hF_mono ht₀ (le_trans ht₀ ht) ht
    have h2 : (∫ u in (0 : ℝ)..t, (S u - Sstar) ^ 2) ≤ L_sq :=
      le_csSup hF_bdd ⟨t, le_trans ht₀ ht, rfl⟩
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  have hsq_uc : UniformContinuousOn (fun t => (S t - Sstar) ^ 2) (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    let K : ℝ := 2 * (M + Sstar) * L_S + 1
    have hK : 0 < K := by dsimp [K, L_S]; positivity
    refine ⟨ε / K, div_pos hε hK, fun u hu v hv huv => ?_⟩
    rw [Real.dist_eq] at huv ⊢
    have hdiff : (S u - Sstar) ^ 2 - (S v - Sstar) ^ 2 = (S u + S v - 2 * Sstar) * (S u - S v) := by
      ring
    rw [hdiff, abs_mul]
    have h1 : |S u + S v - 2 * Sstar| ≤ 2 * (M + Sstar) := by
      rw [abs_le]; constructor <;> linarith [hS u hu, hS v hv, hS_bdd u hu, hS_bdd v hv]
    have h2 : |S u - S v| ≤ L_S * |u - v| := by
      rw [abs_sub_comm (S u), abs_sub_comm u]; exact hS_lip u hu v hv
    have hK_ge : 2 * (M + Sstar) * L_S ≤ K := by dsimp [K]; linarith
    calc |S u + S v - 2 * Sstar| * |S u - S v|
        ≤ 2 * (M + Sstar) * (L_S * |u - v|) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (2 * (M + Sstar) * L_S) * |u - v| := by ring
      _ ≤ K * |u - v| := mul_le_mul_of_nonneg_right hK_ge (abs_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left huv hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have hsq_tendsto : Tendsto (fun t => (S t - Sstar) ^ 2) atTop (𝓝 0) :=
    barbalat hsq_uc ((hS_cont.sub continuousOn_const).pow 2) hF_tendsto
  have hS_tendsto : Tendsto S atTop (𝓝 Sstar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      (hsq_tendsto.eventually (Metric.ball_mem_nhds 0 (sq_pos_of_pos hε)))
    refine ⟨T₀, fun t ht => ?_⟩
    have h1 := Metric.mem_ball.mp (hT₀ t ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq]
    have h2 : |S t - Sstar| ^ 2 < ε ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (S t - Sstar)]
  exact ⟨M, L_S, L_I, hM0, by dsimp [L_S]; positivity, by dsimp [L_I]; positivity,
    hS_bdd, hI_bdd, hS_lip, hI_lip, hS_tendsto⟩

/-- **Theorem A (5): convergence to the endemic equilibrium without vaccination.** For
`A, β₀, σ + g, T > 0`, `S_c < A` and `p = 0`, every solution `(S, I)` that is nonnegative on
`[0, ∞)` and has `S(0) > 0` and `I(0) > 0` tends to the endemic equilibrium `(S_c, (A - S_c) / β₀)`
of Eq. (7).

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.3, Eq. (7), and
Section 3.4, Theorem A (5). -/
theorem tendsto_endemic_of_p_eq_zero (P : Params) {T : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) (hc : P.criticalLevel < P.A) (hT : 0 < T)
    {S I : ℝ → ℝ} (h : P.IsSolution T 0 S I) (hS : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    Tendsto S atTop (𝓝 P.criticalLevel) ∧
      Tendsto I atTop (𝓝 ((P.A - P.criticalLevel) / P.β₀)) := by
  have hSpos := S_pos_on_Ici h hβ.le hT zero_lt_one hS hS0
  have hI_cont := continuousOn_I_Ici h hT
  have hS_cont : ContinuousOn S (Ici 0) := by
    intro t ht
    have hmem := period_mem_Ico hT ht
    set n := ⌊t / T⌋₊
    by_cases h0 : t = (n : ℝ) * T
    · by_cases hn0 : n = 0
      · rw [h0, hn0, Nat.cast_zero, zero_mul]
        simpa using h.right_S 0
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        obtain ⟨L, hL, hSp⟩ := h.pulse_S k
        have hSp' : S (((k : ℝ) + 1) * T) = L := by simpa using hSp
        have ht_k : t = ((k : ℝ) + 1) * T := by rw [h0, hk]; push_cast; ring
        have hleft : ContinuousWithinAt S (Iio t) t := by
          rw [ht_k, ContinuousWithinAt, hSp']; exact hL
        have hright : ContinuousWithinAt S (Ioi t) t := by
          rw [h0, hk]; exact (h.right_S (k + 1)).mono Ioi_subset_Ici_self
        exact (continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩).continuousWithinAt
    · have ht_oo : t ∈ Ioo ((n : ℝ) * T) (((n : ℝ) + 1) * T) :=
        ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0), hmem.2⟩
      exact (h.hasDerivAt_S n t ht_oo).continuousAt.continuousWithinAt
  obtain ⟨M, L_S, L_I, hM0, hLS0, hLI0, hS_bdd, hI_bdd, hS_lip, hI_lip, hS_tendsto⟩ :=
    endemic_S_bounds_and_tendsto P hA hβ hσg hc hT h hS hI hS0 hI0 hS_cont hI_cont
  let Sstar : ℝ := P.criticalLevel
  have hSstar : 0 < Sstar := div_pos hσg hβ
  let g : ℝ → ℝ := fun t => S t * (P.A - S t) - P.β₀ * I t * S t
  have hg_cont : ContinuousOn g (Ici 0) :=
    (hS_cont.mul (continuousOn_const.sub hS_cont)).sub
      ((continuousOn_const.mul hI_cont).mul hS_cont)
  have hg_ftc : ∀ t ≥ 0, ∫ u in (0 : ℝ)..t, g u = S t - S 0 :=
    integral_eq_sub_of_piecewise_deriv hT hS_cont hg_cont h.hasDerivAt_S
  have hg_uc : UniformContinuousOn g (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    let K : ℝ := (P.A + 2 * M + P.β₀ * M) * L_S + P.β₀ * M * L_I + 1
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨ε / K, div_pos hε hK, fun u hu v hv huv => ?_⟩
    rw [Real.dist_eq] at huv ⊢
    have hdiff : g u - g v =
        (P.A - S u - S v - P.β₀ * I u) * (S u - S v) - P.β₀ * S v * (I u - I v) := by
      dsimp [g]; ring
    rw [hdiff]
    have h1 : |P.A - S u - S v - P.β₀ * I u| ≤ P.A + 2 * M + P.β₀ * M := by
      rw [abs_le]; constructor <;>
        nlinarith [hS u hu, hS v hv, hI u hu, hS_bdd u hu, hS_bdd v hv, hI_bdd u hu]
    have h2 : |S u - S v| ≤ L_S * |u - v| := by
      rw [abs_sub_comm (S u), abs_sub_comm u]; exact hS_lip u hu v hv
    have h3 : |I u - I v| ≤ L_I * |u - v| := by
      rw [abs_sub_comm (I u), abs_sub_comm u]; exact hI_lip u hu v hv
    have h4 : |P.β₀ * S v| ≤ P.β₀ * M := by
      rw [abs_of_nonneg (mul_nonneg hβ.le (hS v hv))]
      exact mul_le_mul_of_nonneg_left (hS_bdd v hv) hβ.le
    have hK_ge : (P.A + 2 * M + P.β₀ * M) * L_S + P.β₀ * M * L_I ≤ K := by dsimp [K]; linarith
    calc |(P.A - S u - S v - P.β₀ * I u) * (S u - S v) - P.β₀ * S v * (I u - I v)|
        ≤ |(P.A - S u - S v - P.β₀ * I u) * (S u - S v)| + |P.β₀ * S v * (I u - I v)| :=
          abs_sub _ _
      _ = |P.A - S u - S v - P.β₀ * I u| * |S u - S v| + |P.β₀ * S v| * |I u - I v| := by
          rw [abs_mul, abs_mul]
      _ ≤ (P.A + 2 * M + P.β₀ * M) * (L_S * |u - v|) + (P.β₀ * M) * (L_I * |u - v|) :=
          add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
            (mul_le_mul h4 h3 (abs_nonneg _) (by positivity))
      _ = ((P.A + 2 * M + P.β₀ * M) * L_S + P.β₀ * M * L_I) * |u - v| := by ring
      _ ≤ K * |u - v| := mul_le_mul_of_nonneg_right hK_ge (abs_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left huv hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have hg_int_tendsto : Tendsto (fun t => ∫ u in (0 : ℝ)..t, g u) atTop (𝓝 (Sstar - S 0)) := by
    refine (hS_tendsto.sub tendsto_const_nhds).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hg_ftc t ht).symm
  have hg_tendsto : Tendsto g atTop (𝓝 0) := barbalat hg_uc hg_cont hg_int_tendsto
  refine ⟨hS_tendsto, ?_⟩
  have hI_eq : ∀ᶠ t in atTop, I t = (P.A - S t - g t / S t) / P.β₀ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hSt := (hSpos t ht).ne'
    dsimp [g]
    field_simp [hSt, hβ.ne']
    ring
  have hlim_rhs : Tendsto (fun t => (P.A - S t - g t / S t) / P.β₀) atTop
      (𝓝 ((P.A - Sstar - 0 / Sstar) / P.β₀)) :=
    ((tendsto_const_nhds.sub hS_tendsto).sub (hg_tendsto.div hS_tendsto hSstar.ne')).div_const P.β₀
  simp only [zero_div, sub_zero] at hlim_rhs
  exact hlim_rhs.congr' (hI_eq.mono fun _ h => h.symm)

end WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted
