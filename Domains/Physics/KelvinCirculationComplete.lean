/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening

/-! # Kelvin's circulation theorem -/

open Set

namespace WantedExt.Physics

section Helpers

open Filter MeasureTheory Metric Topology
open scoped NNReal

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Uniform upper bound `gronwallBound δ K ε x ≤ (δ + ε * T) * exp (K * T)` for `0 ≤ x ≤ T`. -/
private lemma gronwallBound_le_mul_exp {δ K ε x T : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 ≤ x) (hxT : x ≤ T) :
    gronwallBound δ K ε x ≤ (δ + ε * T) * Real.exp (K * T) := by
  by_cases hK0 : K = 0
  · rw [hK0, gronwallBound_K0, zero_mul, Real.exp_zero, mul_one]
    nlinarith
  · rw [gronwallBound_of_K_ne_0 hK0]
    have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hexp_le : Real.exp (K * x) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxT hK)
    have hexp_sub : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have h1 : 1 - K * x ≤ Real.exp (-(K * x)) := by
        have := Real.add_one_le_exp (-(K * x))
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (K * x))
      have hcancel : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [hcancel] at h2
      nlinarith
    have hdiv_le : (Real.exp (K * x) - 1) / K ≤ T * Real.exp (K * T) := by
      rw [div_le_iff₀ hKpos]
      have h1 : x * Real.exp (K * x) ≤ T * Real.exp (K * T) :=
        mul_le_mul hxT hexp_le (Real.exp_nonneg _) (hx.trans hxT)
      have h2 := mul_le_mul_of_nonneg_left h1 hK
      linarith
    have h1 := mul_le_mul_of_nonneg_left hexp_le hδ
    have h2 := mul_le_mul_of_nonneg_left hdiv_le hε
    dsimp only
    have hmul : ε / K * (Real.exp (K * x) - 1) = ε * ((Real.exp (K * x) - 1) / K) := by ring
    linarith

/-- Single-step Picard–Lindelöf existence for a continuous linear ODE `w'(t) = A(t)(w(t))` on
`[t₁, t₂]` whenever `M * (t₂ - t₁) ≤ 1 / 2`. -/
private lemma exists_linear_ode_Icc_step {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (A : ℝ → E3 →L[ℝ] E3) (hA_cont : ContinuousOn A (Icc t₁ t₂))
    {M : ℝ≥0} (hA_bound : ∀ t ∈ Icc t₁ t₂, ‖A t‖ ≤ M)
    (hstep : (M : ℝ) * (t₂ - t₁) ≤ 1 / 2) (w₀ : E3) :
    ∃ w : ℝ → E3, w t₁ = w₀ ∧
      ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt w (A t (w t)) (Icc t₁ t₂) t := by
  let a : ℝ≥0 := ‖w₀‖₊ + 1
  let L : ℝ≥0 := M * (2 * ‖w₀‖₊ + 1)
  have hPL : IsPicardLindelof (fun t x => A t x) ⟨t₁, left_mem_Icc.mpr hle⟩ w₀ a 0 L M :=
    { lipschitzOnWith := fun t ht => by
        intro x _ y _
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub]
        calc ENNReal.ofReal ‖A t (x - y)‖
            ≤ ENNReal.ofReal (‖A t‖ * ‖x - y‖) :=
              ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm (A t) (x - y))
          _ ≤ ENNReal.ofReal ((M : ℝ) * ‖x - y‖) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hA_bound t ht) (norm_nonneg _))
          _ = (M : ENNReal) * ENNReal.ofReal ‖x - y‖ := by
              rw [ENNReal.ofReal_mul (NNReal.coe_nonneg M), ENNReal.ofReal_coe_nnreal]
      continuousOn := fun x _ =>
        (ContinuousLinearMap.apply ℝ E3 x).continuous.comp_continuousOn hA_cont
      norm_le := fun t ht x hx => by
        have hx' : ‖x‖ ≤ ‖w₀‖ + (a : ℝ) := by
          have h1 : ‖x - w₀‖ ≤ a := by simpa [mem_closedBall, dist_eq_norm] using hx
          calc ‖x‖ = ‖(x - w₀) + w₀‖ := by abel_nf
            _ ≤ ‖x - w₀‖ + ‖w₀‖ := norm_add_le _ _
            _ ≤ ‖w₀‖ + (a : ℝ) := by linarith
        calc ‖A t x‖ ≤ ‖A t‖ * ‖x‖ := ContinuousLinearMap.le_opNorm (A t) x
          _ ≤ (M : ℝ) * (‖w₀‖ + (a : ℝ)) :=
              mul_le_mul (hA_bound t ht) hx' (norm_nonneg _) (NNReal.coe_nonneg M)
          _ = (L : ℝ) := by
              simp only [L, a, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_one,
                coe_nnNorm]
              ring
      mul_max_le := by
        have hmax : max (t₂ - t₁) (t₁ - t₁) = t₂ - t₁ := by
          rw [sub_self, max_eq_left (sub_nonneg.mpr hle)]
        rw [hmax, NNReal.coe_zero, sub_zero]
        simp only [L, a, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_one,
          coe_nnNorm]
        have h1 : (M : ℝ) * (2 * ‖w₀‖ + 1) * (t₂ - t₁) =
            ((M : ℝ) * (t₂ - t₁)) * (2 * ‖w₀‖ + 1) := by ring
        rw [h1]
        have hpos : 0 ≤ 2 * ‖w₀‖ + 1 := by positivity
        nlinarith }
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Gluing two solutions of `w'(t) = A(t)(w(t))` on adjacent closed intervals `[t₁, tm]` and
`[tm, t₂]`. -/
private lemma glue_linear_ode_Icc {t₁ tm t₂ : ℝ} (h1 : t₁ ≤ tm) (h2 : tm ≤ t₂)
    (A : ℝ → E3 →L[ℝ] E3) (w₁ w₂ : ℝ → E3)
    (hw₁ : ∀ t ∈ Icc t₁ tm, HasDerivWithinAt w₁ (A t (w₁ t)) (Icc t₁ tm) t)
    (hw₂ : ∀ t ∈ Icc tm t₂, HasDerivWithinAt w₂ (A t (w₂ t)) (Icc tm t₂) t)
    (hmatch : w₁ tm = w₂ tm) :
    let w : ℝ → E3 := fun t => if t ≤ tm then w₁ t else w₂ t
    w t₁ = w₁ t₁ ∧ ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt w (A t (w t)) (Icc t₁ t₂) t := by
  intro w
  refine ⟨by simp [w, h1], ?_⟩
  intro t ht
  have hunion : Icc t₁ tm ∪ Icc tm t₂ = Icc t₁ t₂ := Icc_union_Icc_eq_Icc h1 h2
  rcases lt_trichotomy t tm with hlt | rfl | hgt
  · have hmem : t ∈ Icc t₁ tm := ⟨ht.1, hlt.le⟩
    have hnhds : Icc t₁ tm ∈ 𝓝[Icc t₁ t₂] t := by
      refine mem_nhdsWithin.mpr ⟨Iio tm, isOpen_Iio, hlt, ?_⟩
      intro x hx
      exact ⟨hx.2.1, hx.1.le⟩
    have hderiv : HasDerivWithinAt w₁ (A t (w₁ t)) (Icc t₁ t₂) t :=
      (hw₁ t hmem).mono_of_mem_nhdsWithin hnhds
    have heq : EqOn w w₁ (Icc t₁ tm) := fun x hx => by simp [w, hx.2]
    have hwt : w t = w₁ t := heq hmem
    rw [hwt]
    exact hderiv.congr_of_eventuallyEq (eventually_of_mem hnhds heq) hwt
  · have hleft : HasDerivWithinAt w (A t (w t)) (Icc t₁ t) t := by
      have hwt : w t = w₁ t := by simp [w]
      rw [hwt]
      exact (hw₁ t ⟨h1, le_rfl⟩).congr (fun x hx => by simp [w, hx.2]) hwt
    have hright : HasDerivWithinAt w (A t (w t)) (Icc t t₂) t := by
      have hwt : w t = w₂ t := by simp [w, hmatch]
      rw [hwt]
      refine (hw₂ t ⟨le_rfl, h2⟩).congr (fun x hx => ?_) hwt
      by_cases hxt : x ≤ t
      · have hxeq : x = t := le_antisymm hxt hx.1
        simp [w, hxeq, hmatch]
      · simp [w, hxt]
    rw [← hunion]
    exact hleft.union hright
  · have hmem : t ∈ Icc tm t₂ := ⟨hgt.le, ht.2⟩
    have hnhds : Icc tm t₂ ∈ 𝓝[Icc t₁ t₂] t := by
      refine mem_nhdsWithin.mpr ⟨Ioi tm, isOpen_Ioi, hgt, ?_⟩
      intro x hx
      exact ⟨hx.1.le, hx.2.2⟩
    have hderiv : HasDerivWithinAt w₂ (A t (w₂ t)) (Icc t₁ t₂) t :=
      (hw₂ t hmem).mono_of_mem_nhdsWithin hnhds
    have hnhds' : Ioi tm ∈ 𝓝[Icc t₁ t₂] t :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)
    have hwt : w t = w₂ t := by simp [w, not_le.mpr hgt]
    rw [hwt]
    exact hderiv.congr_of_eventuallyEq
      (eventually_of_mem hnhds' (fun x hx => by simp [w, not_le.mpr hx])) hwt

/-- Global existence on any compact interval `[t₁, t₂]` for a continuous linear ODE
`w'(t) = A(t)(w(t))` with `w(t₁) = w₀`. -/
private lemma exists_linear_ode_Icc {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (A : ℝ → E3 →L[ℝ] E3) (hA_cont : ContinuousOn A (Icc t₁ t₂))
    {M : ℝ≥0} (hA_bound : ∀ t ∈ Icc t₁ t₂, ‖A t‖ ≤ M) (w₀ : E3) :
    ∃ w : ℝ → E3, w t₁ = w₀ ∧
      ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt w (A t (w t)) (Icc t₁ t₂) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (M : ℝ) * (t₂ - t₁))
  have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  let h : ℝ := (t₂ - t₁) / (N + 1 : ℕ)
  have hh_nonneg : 0 ≤ h := div_nonneg (sub_nonneg.mpr hle) hNpos.le
  have hstep : (M : ℝ) * h ≤ 1 / 2 := by
    have hlt : 2 * (M : ℝ) * (t₂ - t₁) < (N + 1 : ℕ) := by push_cast; linarith
    have h1 : (M : ℝ) * (t₂ - t₁) ≤ (1 / 2) * (N + 1 : ℕ) := by linarith
    calc (M : ℝ) * h = ((M : ℝ) * (t₂ - t₁)) / (N + 1 : ℕ) := by simp [h, mul_div_assoc]
      _ ≤ ((1 / 2) * (N + 1 : ℕ)) / (N + 1 : ℕ) := div_le_div_of_nonneg_right h1 hNpos.le
      _ = 1 / 2 := by field_simp [hNpos.ne']
  have hbuild : ∀ k : ℕ, k ≤ N + 1 →
      ∃ w : ℝ → E3, w t₁ = w₀ ∧
        ∀ t ∈ Icc t₁ (t₁ + k * h),
          HasDerivWithinAt w (A t (w t)) (Icc t₁ (t₁ + k * h)) t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => w₀, rfl, ?_⟩
      intro t ht
      have ht_eq : t = t₁ := by
        simp only [Nat.cast_zero, zero_mul, add_zero] at ht; linarith [ht.1, ht.2]
      have hsing : Icc t₁ (t₁ + (0 : ℕ) * h) = {t₁} := by simp [Icc_self]
      rw [ht_eq, hsing, hasDerivWithinAt_iff_tendsto_slope]
      simp
    | succ k ih =>
      intro hk
      obtain ⟨w₁, hw₁0, hw₁⟩ := ih (Nat.le_of_succ_le hk)
      let tm : ℝ := t₁ + k * h
      let tn : ℝ := t₁ + (k + 1 : ℕ) * h
      have h1 : t₁ ≤ tm := by simp only [tm]; nlinarith
      have h2 : tm ≤ tn := by simp only [tm, tn]; push_cast; linarith
      have htn_le : tn ≤ t₂ := by
        have hk' : ((k + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk
        have hmul : ((k + 1 : ℕ) : ℝ) * h ≤ ((N + 1 : ℕ) : ℝ) * h :=
          mul_le_mul_of_nonneg_right hk' hh_nonneg
        have htot : ((N + 1 : ℕ) : ℝ) * h = t₂ - t₁ := by
          simp only [h]; field_simp [hNpos.ne']
        simp only [tn]; linarith
      have hsub : Icc tm tn ⊆ Icc t₁ t₂ := Icc_subset_Icc h1 htn_le
      have hstep' : (M : ℝ) * (tn - tm) ≤ 1 / 2 := by
        have hdiff : tn - tm = h := by simp only [tm, tn]; push_cast; ring
        rw [hdiff]; exact hstep
      obtain ⟨w₂, hw₂0, hw₂⟩ := exists_linear_ode_Icc_step h2 A (hA_cont.mono hsub)
        (fun t ht => hA_bound t (hsub ht)) hstep' (w₁ tm)
      obtain ⟨hinit, hderiv⟩ := glue_linear_ode_Icc h1 h2 A w₁ w₂ hw₁ hw₂ hw₂0.symm
      exact ⟨fun t => if t ≤ tm then w₁ t else w₂ t, by rw [hinit, hw₁0], hderiv⟩
  obtain ⟨w, hw0, hw⟩ := hbuild (N + 1) le_rfl
  have hend : t₁ + ((N + 1 : ℕ) : ℝ) * h = t₂ := by
    simp only [h]; field_simp [hNpos.ne']; ring
  rw [hend] at hw
  exact ⟨w, hw0, hw⟩

/-- Partial derivative decomposition of a `C¹` function on an open product `U ×ˢ J`. -/
private lemma hasFDerivAt_prod_mem {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E3} (hU : IsOpen U) {J : Set ℝ} (hJ : IsOpen J)
    {F : E3 → ℝ → G} (hF : ContDiffOn ℝ 1 (fun z : E3 × ℝ => F z.1 z.2) (U ×ˢ J))
    {x : E3} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) :
    DifferentiableAt ℝ (fun z : E3 × ℝ => F z.1 z.2) (x, t) ∧
    HasFDerivAt (fun y => F y t) (fderiv ℝ (fun y => F y t) x) x ∧
    HasDerivAt (fun τ => F x τ) (deriv (fun τ => F x τ) t) t ∧
    ∀ u : E3, fderiv ℝ (fun z : E3 × ℝ => F z.1 z.2) (x, t) (u, (1 : ℝ)) =
      fderiv ℝ (fun y => F y t) x u + deriv (fun τ => F x τ) t := by
  have hmem : (x, t) ∈ U ×ˢ J := ⟨hx, ht⟩
  have hopen : IsOpen (U ×ˢ J) := hU.prod hJ
  have hdiff : DifferentiableAt ℝ (fun z : E3 × ℝ => F z.1 z.2) (x, t) :=
    (hF.differentiableOn (by simp) (x, t) hmem).differentiableAt (hopen.mem_nhds hmem)
  have hpair_x : HasFDerivAt (fun y : E3 => (y, t))
      ((ContinuousLinearMap.id ℝ E3).prod 0) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)
  have hcomp_x := hdiff.hasFDerivAt.comp x hpair_x
  change HasFDerivAt (fun y => F y t) _ x at hcomp_x
  have hpair_t : HasFDerivAt (fun τ : ℝ => (x, τ))
      ((0 : ℝ →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
    (hasFDerivAt_const (𝕜 := ℝ) x t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)
  have hcomp_t := hdiff.hasFDerivAt.comp t hpair_t
  change HasFDerivAt (fun τ => F x τ) _ t at hcomp_t
  refine ⟨hdiff, hcomp_x.differentiableAt.hasFDerivAt, hcomp_t.differentiableAt.hasDerivAt, ?_⟩
  intro u
  have hsplit : (u, (1 : ℝ)) = (u, (0 : ℝ)) + ((0 : E3), (1 : ℝ)) := by ext <;> simp
  rw [hsplit, map_add]
  have h1 : fderiv ℝ (fun y => F y t) x u =
      fderiv ℝ (fun z : E3 × ℝ => F z.1 z.2) (x, t) (u, (0 : ℝ)) := by
    rw [hcomp_x.fderiv]; simp
  have h2 : deriv (fun τ => F x τ) t =
      fderiv ℝ (fun z : E3 × ℝ => F z.1 z.2) (x, t) ((0 : E3), (1 : ℝ)) := by
    have hdt : HasDerivAt (fun τ => F x τ)
        (fderiv ℝ (fun z : E3 × ℝ => F z.1 z.2) (x, t) ((0 : E3), (1 : ℝ))) t := by
      have h := hcomp_t.hasDerivAt
      simpa using h
    exact hdt.deriv
  rw [h1, h2]

private lemma continuousOn_fderiv_fst_of_contDiffOn {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {U : Set E3} (hU : IsOpen U) {J : Set ℝ} (hJ : IsOpen J)
    {F : E3 → ℝ → G} (hF : ContDiffOn ℝ 1 (fun z : E3 × ℝ => F z.1 z.2) (U ×ˢ J)) :
    ContinuousOn (fun z : E3 × ℝ => fderiv ℝ (fun y => F y z.2) z.1) (U ×ˢ J) := by
  have hopen : IsOpen (U ×ˢ J) := hU.prod hJ
  have hcont : ContinuousOn (fun z : E3 × ℝ => fderiv ℝ (fun w : E3 × ℝ => F w.1 w.2) z)
      (U ×ˢ J) := by
    have h1 := hF.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl
    refine h1.congr ?_
    intro z hz
    exact (fderivWithin_of_isOpen hopen hz).symm
  let inl : E3 →L[ℝ] E3 × ℝ := ContinuousLinearMap.inl ℝ E3 ℝ
  have hpost : Continuous (fun L : (E3 × ℝ) →L[ℝ] G => L.comp inl) :=
    Continuous.clm_comp (X := (E3 × ℝ) →L[ℝ] G) continuous_id (continuous_const (y := inl))
  refine (hpost.comp_continuousOn hcont).congr ?_
  intro z hz
  ext u
  have hdiff : DifferentiableAt ℝ (fun w : E3 × ℝ => F w.1 w.2) z :=
    (hF.differentiableOn (by simp) z hz).differentiableAt (hopen.mem_nhds hz)
  have hpair_x : HasFDerivAt (fun y : E3 => (y, z.2))
      ((ContinuousLinearMap.id ℝ E3).prod 0) z.1 :=
    (hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) z.2 z.1)
  have hcomp := hdiff.hasFDerivAt.comp z.1 hpair_x
  change HasFDerivAt (fun y => F y z.2) _ z.1 at hcomp
  change fderiv ℝ (fun y => F y z.2) z.1 u =
    fderiv ℝ (fun w : E3 × ℝ => F w.1 w.2) z (u, (0 : ℝ))
  rw [hcomp.fderiv]
  simp

private lemma continuousOn_gradient_fst_of_contDiffOn
    {U : Set E3} (hU : IsOpen U) {J : Set ℝ} (hJ : IsOpen J)
    {F : E3 → ℝ → ℝ} (hF : ContDiffOn ℝ 1 (fun z : E3 × ℝ => F z.1 z.2) (U ×ˢ J)) :
    ContinuousOn (fun z : E3 × ℝ => gradient (fun y => F y z.2) z.1) (U ×ˢ J) := by
  have hcont := continuousOn_fderiv_fst_of_contDiffOn hU hJ hF
  exact (InnerProductSpace.toDual ℝ E3).symm.continuous.comp_continuousOn hcont

/-- Right-derivative restriction of `HasDerivWithinAt` on `Icc a b` at any `x ∈ Ico a b`. -/
private lemma hasDerivWithinAt_Ici_of_Icc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {f' : G} {a b x : ℝ} (hx : x ∈ Ico a b)
    (hf : HasDerivWithinAt f f' (Icc a b) x) :
    HasDerivWithinAt f f' (Ici x) x := by
  refine hf.mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hx.2, ?_⟩
  intro y hy
  exact ⟨hx.1.trans hy.2, hy.1.le⟩

/-- MVT Lipschitz bound for `v · t` on any closed ball inside `K_U ⊆ U`. -/
private lemma v_lip_on_closedBall {U : Set E3} (hU : IsOpen U) {J : Set ℝ} (hJ : IsOpen J)
    {v : E3 → ℝ → E3} (hv : ContDiffOn ℝ 1 (fun z : E3 × ℝ => v z.1 z.2) (U ×ˢ J))
    {t₀ t₁ : ℝ} (hJcc : Icc t₀ t₁ ⊆ J) {K_U : Set E3} (hKU : K_U ⊆ U)
    {L : ℝ} (hbound : ∀ x ∈ K_U, ∀ t ∈ Icc t₀ t₁, ‖fderiv ℝ (fun y => v y t) x‖ ≤ L)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) {x₀ : E3} {r : ℝ} (hball : closedBall x₀ r ⊆ K_U)
    {x₁ x₂ : E3} (hx₁ : x₁ ∈ closedBall x₀ r) (hx₂ : x₂ ∈ closedBall x₀ r) :
    ‖v x₁ t - v x₂ t‖ ≤ L * ‖x₁ - x₂‖ := by
  have hfd : ∀ x ∈ closedBall x₀ r,
      HasFDerivWithinAt (fun y => v y t) (fderiv ℝ (fun y => v y t) x) (closedBall x₀ r) x :=
    fun x hx => (hasFDerivAt_prod_mem hU hJ hv (hKU (hball hx)) (hJcc ht)).2.1.hasFDerivWithinAt
  exact (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le hfd
    (fun x hx => hbound x (hball hx) t ht) hx₂ hx₁

/-- Grönwall bootstrap on a tubular neighborhood around a trajectory `t ↦ C t s₀`. -/
private lemma kelvin_gronwall_bootstrap {U : Set E3} (hU : IsOpen U) {J : Set ℝ} (hJ : IsOpen J)
    {v : E3 → ℝ → E3} (hv : ContDiffOn ℝ 1 (fun z : E3 × ℝ => v z.1 z.2) (U ×ˢ J))
    {t₀ t₁ : ℝ} (hJcc : Icc t₀ t₁ ⊆ J) {γ : ℝ → E3} {C : ℝ → ℝ → E3}
    (hC_init : ∀ s ∈ Icc (0 : ℝ) 1, C t₀ s = γ s)
    (hC_deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun τ => C τ s) (v (C t s) t) (Icc t₀ t₁) t)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {K_U : Set E3} (hKU : K_U ⊆ U)
    {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (htube : ∀ t ∈ Icc t₀ t₁, closedBall (C t s₀) r ⊆ K_U)
    (hbound : ∀ x ∈ K_U, ∀ t ∈ Icc t₀ t₁, ‖fderiv ℝ (fun y => v y t) x‖ ≤ L)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hδ : ‖γ s - γ s₀‖ < (r / 2) * Real.exp (-L * (t₁ - t₀))) :
    ∀ t ∈ Icc t₀ t₁, C t s ∈ closedBall (C t s₀) r ∧
      ‖C t s - C t s₀‖ ≤ ‖γ s - γ s₀‖ * Real.exp (L * (t - t₀)) := by
  have hC_cont_t : ∀ s' ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t => C t s') (Icc t₀ t₁) :=
    fun s' hs' t ht => (hC_deriv s' hs' t ht).continuousWithinAt
  have hdiff_cont : ContinuousOn (fun t => C t s - C t s₀) (Icc t₀ t₁) :=
    (hC_cont_t s hs).sub (hC_cont_t s₀ hs₀)
  have hno_exit : ∀ t ∈ Icc t₀ t₁, ‖C t s - C t s₀‖ < r := by
    by_contra hcontra
    push Not at hcontra
    let Sbad : Set ℝ := {t ∈ Icc t₀ t₁ | r ≤ ‖C t s - C t s₀‖}
    have hSbad_ne : Sbad.Nonempty := hcontra
    have hSbad_closed : IsClosed Sbad := by
      have hcomp : ContinuousOn (fun t => ‖C t s - C t s₀‖) (Icc t₀ t₁) :=
        continuous_norm.comp_continuousOn hdiff_cont
      exact hcomp.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSbad_comp : IsCompact Sbad :=
      isCompact_Icc.of_isClosed_subset hSbad_closed (fun _ hx => hx.1)
    obtain ⟨tstar, htstar_mem, htstar_min⟩ := hSbad_comp.exists_isLeast hSbad_ne
    have hsub : Icc t₀ tstar ⊆ Icc t₀ t₁ := Icc_subset_Icc_right htstar_mem.1.2
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun t => C t s - C t s₀) (f' := fun t => v (C t s) t - v (C t s₀) t)
      (δ := ‖γ s - γ s₀‖) (K := L) (ε := 0) (a := t₀) (b := tstar)
      (hdiff_cont.mono hsub)
      (fun t ht => hasDerivWithinAt_Ici_of_Icc ht
        (((hC_deriv s hs t (hsub ⟨ht.1, ht.2.le⟩)).sub
          (hC_deriv s₀ hs₀ t (hsub ⟨ht.1, ht.2.le⟩))).mono hsub))
      (by rw [hC_init s hs, hC_init s₀ hs₀])
      (fun t ht => by
        have ht_in : t ∈ Icc t₀ t₁ := hsub ⟨ht.1, ht.2.le⟩
        have hlt_r : ‖C t s - C t s₀‖ < r := by
          by_contra hge
          push Not at hge
          have hle_min : tstar ≤ t := htstar_min ⟨ht_in, hge⟩
          linarith [ht.2]
        have hmem_ball : C t s ∈ closedBall (C t s₀) r := by
          simpa [mem_closedBall, dist_eq_norm] using hlt_r.le
        have hlip := v_lip_on_closedBall hU hJ hv hJcc hKU hbound ht_in (htube t ht_in)
          hmem_ball (mem_closedBall_self hr.le)
        linarith)
      tstar ⟨htstar_mem.1.1, le_rfl⟩
    rw [gronwallBound_ε0] at hgron
    have hexp_le : Real.exp (L * (tstar - t₀)) ≤ Real.exp (L * (t₁ - t₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right htstar_mem.1.2 t₀) hL)
    have hmul_lt : ‖γ s - γ s₀‖ * Real.exp (L * (t₁ - t₀)) < r / 2 := by
      have hpos : 0 < Real.exp (L * (t₁ - t₀)) := Real.exp_pos _
      have h1 := mul_lt_mul_of_pos_right hδ hpos
      have hcancel : Real.exp (-L * (t₁ - t₀)) * Real.exp (L * (t₁ - t₀)) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      nlinarith
    have hle2 : ‖γ s - γ s₀‖ * Real.exp (L * (tstar - t₀)) ≤
        ‖γ s - γ s₀‖ * Real.exp (L * (t₁ - t₀)) :=
      mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
    linarith [htstar_mem.2]
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun t => C t s - C t s₀) (f' := fun t => v (C t s) t - v (C t s₀) t)
    (δ := ‖γ s - γ s₀‖) (K := L) (ε := 0) (a := t₀) (b := t₁)
    hdiff_cont
    (fun t ht => hasDerivWithinAt_Ici_of_Icc ht
      ((hC_deriv s hs t ⟨ht.1, ht.2.le⟩).sub (hC_deriv s₀ hs₀ t ⟨ht.1, ht.2.le⟩)))
    (by rw [hC_init s hs, hC_init s₀ hs₀])
    (fun t ht => by
      have ht_in : t ∈ Icc t₀ t₁ := ⟨ht.1, ht.2.le⟩
      have hmem_ball : C t s ∈ closedBall (C t s₀) r := by
        simpa [mem_closedBall, dist_eq_norm] using (hno_exit t ht_in).le
      have hlip := v_lip_on_closedBall hU hJ hv hJcc hKU hbound ht_in (htube t ht_in)
        hmem_ball (mem_closedBall_self hr.le)
      linarith)
  intro t ht
  refine ⟨by simpa [mem_closedBall, dist_eq_norm] using (hno_exit t ht).le, ?_⟩
  simpa [gronwallBound_ε0] using hgron t ht

/-- Variational ODE solution `W s t = ∂_s C(t, s)` and its joint continuity on a single `C¹`
piece `[a₀, a₁]`. -/
private lemma kelvin_piece_variational
    {U : Set E3} (hU : IsOpen U) {J : Set ℝ} (hJ : IsOpen J)
    {v : E3 → ℝ → E3}
    (hv : ContDiffOn ℝ 1 (fun z : E3 × ℝ => v z.1 z.2) (U ×ˢ J))
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (hJcc : Icc t₀ t₁ ⊆ J)
    {γ : ℝ → E3} {C : ℝ → ℝ → E3}
    (hC_init : ∀ s ∈ Icc (0 : ℝ) 1, C t₀ s = γ s)
    (hC_deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun τ => C τ s) (v (C t s) t) (Icc t₀ t₁) t)
    (hC_U : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (0 : ℝ) 1, C t s ∈ U)
    (hC_cont : ContinuousOn (fun z : ℝ × ℝ => C z.1 z.2) (Icc t₀ t₁ ×ˢ Icc 0 1))
    {K_U : Set E3} (hKU_sub : K_U ⊆ U) {rU : ℝ} (hrU : 0 < rU)
    (hKU_tube : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (0 : ℝ) 1, closedBall (C t s) rU ⊆ K_U)
    {M : ℝ≥0} (hM_bound : ∀ x ∈ K_U, ∀ t ∈ Icc t₀ t₁, ‖fderiv ℝ (fun y => v y t) x‖ ≤ (M : ℝ))
    (hdv_unif : UniformContinuousOn
      (fun z : E3 × ℝ => fderiv ℝ (fun y => v y z.2) z.1) (K_U ×ˢ Icc t₀ t₁))
    {a₀ a₁ : ℝ} (ha_lt : a₀ < a₁) (hIi_sub : Icc a₀ a₁ ⊆ Icc (0 : ℝ) 1)
    (hγi : ContDiffOn ℝ 1 γ (Icc a₀ a₁)) :
    ∃ W : ℝ → ℝ → E3,
      (∀ s ∈ Icc a₀ a₁, ∀ t ∈ Icc t₀ t₁,
        HasDerivWithinAt (W s) (fderiv ℝ (fun y => v y t) (C t s) (W s t)) (Icc t₀ t₁) t) ∧
      (∀ s ∈ Icc a₀ a₁, ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (C t) (W s t) (Icc a₀ a₁) s) ∧
      ContinuousOn (fun z : ℝ × ℝ => W z.2 z.1) (Icc t₀ t₁ ×ˢ Icc a₀ a₁) := by
  have hle : t₀ ≤ t₁ := hlt.le
  let Ii : Set ℝ := Icc a₀ a₁
  have hC_cont_t : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t => C t s) (Icc t₀ t₁) :=
    fun s hs t ht => (hC_deriv s hs t ht).continuousWithinAt
  have hdv_cont : ContinuousOn (fun z : E3 × ℝ => fderiv ℝ (fun y => v y z.2) z.1) (U ×ˢ J) :=
    continuousOn_fderiv_fst_of_contDiffOn hU hJ hv
  have hγi_diff : DifferentiableOn ℝ γ Ii := hγi.differentiableOn (by simp)
  have hγi_dcont : ContinuousOn (derivWithin γ Ii) Ii :=
    hγi.continuousOn_derivWithin (uniqueDiffOn_Icc ha_lt) le_rfl
  obtain ⟨Lγ0, hLγ0⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_norm.comp_continuousOn hγi_dcont)).isBounded.subset_closedBall 0
  let Lγ := max Lγ0 0
  have hLγ_nonneg : 0 ≤ Lγ := le_max_right Lγ0 0
  have hγi_dbound : ∀ s ∈ Ii, ‖derivWithin γ Ii s‖ ≤ Lγ := by
    intro s hs
    have h1 := hLγ0 ⟨s, hs, rfl⟩
    simp only [mem_closedBall, dist_zero_right, Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left Lγ0 0)
  have hγi_lip : ∀ s₁ ∈ Ii, ∀ s₂ ∈ Ii, ‖γ s₁ - γ s₂‖ ≤ Lγ * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    have hfd : ∀ s ∈ Ii, HasDerivWithinAt γ (derivWithin γ Ii s) Ii s :=
      fun s hs => (hγi_diff s hs).hasDerivWithinAt
    have h1 := (convex_Icc a₀ a₁).norm_image_sub_le_of_norm_hasDerivWithin_le hfd
      hγi_dbound hs₂ hs₁
    simpa [Real.norm_eq_abs] using h1
  -- Construct the variational ODE solution `W s t` for each `s ∈ Ii`
  let A : ℝ → ℝ → E3 →L[ℝ] E3 := fun s t => fderiv ℝ (fun y => v y t) (C t s)
  have hmap_cont : ContinuousOn (fun z : ℝ × ℝ => (C z.1 z.2, z.1)) (Icc t₀ t₁ ×ˢ Ii) :=
    (hC_cont.mono (prod_mono Subset.rfl hIi_sub)).prodMk continuousOn_fst
  have hmap_mem : MapsTo (fun z : ℝ × ℝ => (C z.1 z.2, z.1)) (Icc t₀ t₁ ×ˢ Ii) (U ×ˢ J) :=
    fun ⟨t, s⟩ ⟨ht, hs⟩ => ⟨hC_U t ht s (hIi_sub hs), hJcc ht⟩
  have hA_cont : ContinuousOn (fun z : ℝ × ℝ => A z.2 z.1) (Icc t₀ t₁ ×ˢ Ii) :=
    hdv_cont.comp hmap_cont hmap_mem
  have hW_exists : ∀ s ∈ Ii, ∃ w : ℝ → E3, w t₀ = derivWithin γ Ii s ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt w (A s t (w t)) (Icc t₀ t₁) t := by
    intro s hs
    have hAs_cont : ContinuousOn (A s) (Icc t₀ t₁) :=
      hA_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hs⟩)
    have hAs_bound : ∀ t ∈ Icc t₀ t₁, ‖A s t‖ ≤ (M : ℝ) := fun t ht =>
      hM_bound (C t s) (hKU_tube t ht s (hIi_sub hs) (mem_closedBall_self hrU.le)) t ht
    exact exists_linear_ode_Icc hle (A s) hAs_cont hAs_bound (derivWithin γ Ii s)
  obtain ⟨W, hW0, hW_deriv⟩ : ∃ W : ℝ → ℝ → E3,
      (∀ s ∈ Ii, W s t₀ = derivWithin γ Ii s) ∧
      (∀ s ∈ Ii, ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (W s) (A s t (W s t)) (Icc t₀ t₁) t) := by
    refine ⟨fun s => if hs : s ∈ Ii then (hW_exists s hs).choose else 0, ?_, ?_⟩
    · intro s hs
      simp only [hs, ↓reduceDIte]
      exact (hW_exists s hs).choose_spec.1
    · intro s hs
      simp only [hs, ↓reduceDIte]
      exact (hW_exists s hs).choose_spec.2
  have hW_cont_t : ∀ s ∈ Ii, ContinuousOn (W s) (Icc t₀ t₁) :=
    fun s hs t ht => (hW_deriv s hs t ht).continuousWithinAt
  have hW_bound : ∀ s ∈ Ii, ∀ t ∈ Icc t₀ t₁,
      ‖W s t‖ ≤ Lγ * Real.exp ((M : ℝ) * (t₁ - t₀)) := by
    intro s hs t ht
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := W s) (f' := fun τ => A s τ (W s τ))
      (δ := Lγ) (K := (M : ℝ)) (ε := 0) (a := t₀) (b := t₁)
      (hW_cont_t s hs)
      (fun τ hτ => hasDerivWithinAt_Ici_of_Icc hτ (hW_deriv s hs τ ⟨hτ.1, hτ.2.le⟩))
      (by rw [hW0 s hs]; exact hγi_dbound s hs)
      (fun τ hτ => by
        have hτ_in : τ ∈ Icc t₀ t₁ := ⟨hτ.1, hτ.2.le⟩
        have hAn := hM_bound (C τ s) (hKU_tube τ hτ_in s (hIi_sub hs)
          (mem_closedBall_self hrU.le)) τ hτ_in
        have h1 := (ContinuousLinearMap.le_opNorm (A s τ) (W s τ)).trans
          (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
        linarith)
      t ht
    rw [gronwallBound_ε0] at hgron
    exact hgron.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀)
        (NNReal.coe_nonneg M))) hLγ_nonneg)
  -- `s`-differentiability of `C t s` via difference-quotient Grönwall
  have hC_deriv_s : ∀ s ∈ Ii, ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (C t) (W s t) Ii s := by
    intro s hs t ht
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let Cexp := Real.exp ((M : ℝ) * (t₁ - t₀))
    have hexp_pos : 0 < Cexp := Real.exp_pos _
    let Cscale := (Lγ + 1) * Cexp
    have hCscale_pos : 0 < Cscale := by positivity
    let η := ε / (2 * (t₁ - t₀ + 1) * Cscale * Cexp)
    have hη_pos : 0 < η := by positivity
    obtain ⟨δv, hδv_pos, hdv_close⟩ := Metric.uniformContinuousOn_iff.mp hdv_unif η hη_pos
    have hγ_slope := hasDerivWithinAt_iff_tendsto_slope.mp ((hγi_diff s hs).hasDerivWithinAt)
    obtain ⟨δslope, hδslope_pos, hslope_close⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hγ_slope (ε / (2 * Cexp)) (by positivity)
    let δball := min rU δv
    have hδball_pos : 0 < δball := lt_min hrU hδv_pos
    let δs := min δslope ((δball / 2) * Real.exp (-(M : ℝ) * (t₁ - t₀)) / (Lγ + 1))
    have hδs_pos : 0 < δs := lt_min hδslope_pos (by positivity)
    refine ⟨δs, hδs_pos, ?_⟩
    intro s' hs' hdist_s
    have hs'_mem : s' ∈ Ii := hs'.1
    have hsub_ne : s' - s ≠ 0 := sub_ne_zero.mpr hs'.2
    have hds_lt : |s' - s| < δs := by simpa [dist_eq_norm, Real.norm_eq_abs] using hdist_s
    have hγ_close : ‖γ s' - γ s‖ < (δball / 2) * Real.exp (-(M : ℝ) * (t₁ - t₀)) := by
      have h1 := hγi_lip s' hs'_mem s hs
      have h2 : |s' - s| < (δball / 2) * Real.exp (-(M : ℝ) * (t₁ - t₀)) / (Lγ + 1) :=
        hds_lt.trans_le (min_le_right _ _)
      have h3 : Lγ * |s' - s| < (Lγ + 1) *
          ((δball / 2) * Real.exp (-(M : ℝ) * (t₁ - t₀)) / (Lγ + 1)) :=
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left h2 (by linarith))
      have h4 : (Lγ + 1) * ((δball / 2) * Real.exp (-(M : ℝ) * (t₁ - t₀)) / (Lγ + 1)) =
          (δball / 2) * Real.exp (-(M : ℝ) * (t₁ - t₀)) := by
        field_simp [(by linarith : Lγ + 1 ≠ 0)]
      linarith
    have hboot_s' := kelvin_gronwall_bootstrap hU hJ hv hJcc hC_init hC_deriv (hIi_sub hs) hKU_sub
      hδball_pos (NNReal.coe_nonneg M)
      (fun τ hτ => (closedBall_subset_closedBall (min_le_left rU δv)).trans
        (hKU_tube τ hτ s (hIi_sub hs)))
      hM_bound (hIi_sub hs'_mem) hγ_close
    let q : ℝ → E3 := fun τ => (s' - s)⁻¹ • (C τ s' - C τ s) - W s τ
    have hq_cont : ContinuousOn q (Icc t₀ t₁) :=
      (((hC_cont_t s' (hIi_sub hs'_mem)).sub (hC_cont_t s (hIi_sub hs))).const_smul (s' - s)⁻¹).sub
        (hW_cont_t s hs)
    have hq_deriv : ∀ τ ∈ Ico t₀ t₁, HasDerivWithinAt q
        ((s' - s)⁻¹ • (v (C τ s') τ - v (C τ s) τ) - A s τ (W s τ)) (Ici τ) τ := by
      intro τ hτ
      have hτ_in : τ ∈ Icc t₀ t₁ := ⟨hτ.1, hτ.2.le⟩
      have h1 := ((hC_deriv s' (hIi_sub hs'_mem) τ hτ_in).sub
        (hC_deriv s (hIi_sub hs) τ hτ_in)).const_smul (s' - s)⁻¹
      exact hasDerivWithinAt_Ici_of_Icc hτ (h1.sub (hW_deriv s hs τ hτ_in))
    have hq0 : ‖q t₀‖ ≤ ε / (2 * Cexp) := by
      have h1 : q t₀ = slope γ s s' - derivWithin γ Ii s := by
        simp only [q, slope_def_module, hC_init s' (hIi_sub hs'_mem), hC_init s (hIi_sub hs),
          hW0 s hs]
      rw [h1]
      simpa [dist_eq_norm] using (hslope_close hs' (hdist_s.trans_le (min_le_left _ _))).le
    have hq_bound : ∀ τ ∈ Ico t₀ t₁,
        ‖(s' - s)⁻¹ • (v (C τ s') τ - v (C τ s) τ) - A s τ (W s τ)‖ ≤
          (M : ℝ) * ‖q τ‖ + η * Cscale := by
      intro τ hτ
      have hτ_in : τ ∈ Icc t₀ t₁ := ⟨hτ.1, hτ.2.le⟩
      have hsplit : (s' - s)⁻¹ • (v (C τ s') τ - v (C τ s) τ) - A s τ (W s τ) =
          A s τ (q τ) + (s' - s)⁻¹ • (v (C τ s') τ - v (C τ s) τ - A s τ (C τ s' - C τ s)) := by
        simp only [q, map_sub, map_smul, smul_sub]; abel
      rw [hsplit]
      have htermA : ‖A s τ (q τ)‖ ≤ (M : ℝ) * ‖q τ‖ := by
        have hAn := hM_bound (C τ s) (hKU_tube τ hτ_in s (hIi_sub hs)
          (mem_closedBall_self hrU.le)) τ hτ_in
        exact (ContinuousLinearMap.le_opNorm (A s τ) (q τ)).trans
          (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
      have hC_dist : ‖C τ s' - C τ s‖ < δball / 2 := by
        have h1 := (hboot_s' τ hτ_in).2
        have hexp_le : Real.exp ((M : ℝ) * (τ - t₀)) ≤ Cexp :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hτ_in.2 t₀)
            (NNReal.coe_nonneg M))
        have h2 : ‖γ s' - γ s‖ * Real.exp ((M : ℝ) * (τ - t₀)) ≤ ‖γ s' - γ s‖ * Cexp :=
          mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
        have h3 := mul_lt_mul_of_pos_right hγ_close hexp_pos
        have hcancel : Real.exp (-(M : ℝ) * (t₁ - t₀)) * Cexp = 1 := by
          simp only [Cexp]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        nlinarith
      have hball_sub : closedBall (C τ s) (δball / 2) ⊆ K_U :=
        (closedBall_subset_closedBall (by linarith [min_le_left rU δv])).trans
          (hKU_tube τ hτ_in s (hIi_sub hs))
      have hfd_rem : ∀ y ∈ closedBall (C τ s) (δball / 2),
          HasFDerivWithinAt (fun x => v x τ - A s τ x)
            (fderiv ℝ (fun x => v x τ) y - A s τ) (closedBall (C τ s) (δball / 2)) y := fun y hy =>
        ((hasFDerivAt_prod_mem hU hJ hv (hKU_sub (hball_sub hy)) (hJcc hτ_in)).2.1.sub
          (A s τ).hasFDerivAt).hasFDerivWithinAt
      have hfd_rem_bound : ∀ y ∈ closedBall (C τ s) (δball / 2),
          ‖fderiv ℝ (fun x => v x τ) y - A s τ‖ ≤ η := by
        intro y hy
        have hdist_z : dist (y, τ) (C τ s, τ) < δv := by
          have h1 : dist y (C τ s) ≤ δball / 2 := by simpa [mem_closedBall] using hy
          have h2 : δball / 2 < δv := by linarith [min_le_right rU δv]
          simpa [Prod.dist_eq, dist_self] using h1.trans_lt h2
        simpa [A, dist_eq_norm] using (hdv_close (y, τ) ⟨hball_sub hy, hτ_in⟩
          (C τ s, τ) ⟨hball_sub (mem_closedBall_self (by positivity)), hτ_in⟩ hdist_z).le
      have hmvt :=
        (convex_closedBall (C τ s) (δball / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
          hfd_rem hfd_rem_bound (mem_closedBall_self (by positivity))
          (by simpa [mem_closedBall, dist_eq_norm] using hC_dist.le)
      have hmvt' : ‖v (C τ s') τ - v (C τ s) τ - A s τ (C τ s' - C τ s)‖ ≤
          η * ‖C τ s' - C τ s‖ := by
        have heq : (v (C τ s') τ - A s τ (C τ s')) - (v (C τ s) τ - A s τ (C τ s)) =
            v (C τ s') τ - v (C τ s) τ - A s τ (C τ s' - C τ s) := by
          rw [map_sub]; abel
        rwa [← heq]
      have hquot_le : |s' - s|⁻¹ * ‖C τ s' - C τ s‖ ≤ Cscale := by
        have h1 := (hboot_s' τ hτ_in).2
        have h2 := hγi_lip s' hs'_mem s hs
        have hexp_le : Real.exp ((M : ℝ) * (τ - t₀)) ≤ Cexp :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hτ_in.2 t₀)
            (NNReal.coe_nonneg M))
        have habs_pos : 0 < |s' - s| := abs_pos.mpr hsub_ne
        have h3 : ‖C τ s' - C τ s‖ ≤ (Lγ * |s' - s|) * Cexp :=
          h1.trans (mul_le_mul h2 hexp_le (Real.exp_nonneg _) (by positivity))
        calc |s' - s|⁻¹ * ‖C τ s' - C τ s‖
            ≤ |s' - s|⁻¹ * ((Lγ * |s' - s|) * Cexp) :=
              mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr habs_pos.le)
          _ = Lγ * Cexp := by field_simp [habs_pos.ne']
          _ ≤ Cscale := by simp only [Cscale]; nlinarith
      have htermB : ‖(s' - s)⁻¹ • (v (C τ s') τ - v (C τ s) τ -
          A s τ (C τ s' - C τ s))‖ ≤ η * Cscale := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv]
        calc |s' - s|⁻¹ * ‖v (C τ s') τ - v (C τ s) τ - A s τ (C τ s' - C τ s)‖
            ≤ |s' - s|⁻¹ * (η * ‖C τ s' - C τ s‖) :=
              mul_le_mul_of_nonneg_left hmvt' (inv_nonneg.mpr (abs_nonneg _))
          _ = η * (|s' - s|⁻¹ * ‖C τ s' - C τ s‖) := by ring
          _ ≤ η * Cscale := mul_le_mul_of_nonneg_left hquot_le hη_pos.le
      exact (norm_add_le _ _).trans (add_le_add htermA htermB)
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hq_cont hq_deriv hq0 hq_bound t ht
    have hbound_g := gronwallBound_le_mul_exp (by positivity : 0 ≤ ε / (2 * Cexp))
      (NNReal.coe_nonneg M) (by positivity : 0 ≤ η * Cscale) (sub_nonneg.mpr ht.1)
      (sub_le_sub_right ht.2 t₀)
    have hrhs : (ε / (2 * Cexp) + (η * Cscale) * (t₁ - t₀)) * Cexp < ε := by
      have h1 : ε / (2 * Cexp) * Cexp = ε / 2 := by field_simp [hexp_pos.ne']
      have h2 : η * Cscale * (t₁ - t₀) * Cexp = (ε / 2) * ((t₁ - t₀) / (t₁ - t₀ + 1)) := by
        simp only [η]; field_simp [hexp_pos.ne', hCscale_pos.ne', (by linarith : t₁ - t₀ + 1 ≠ 0)]
      have hfrac : (t₁ - t₀) / (t₁ - t₀ + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      nlinarith
    have hfinal : ‖slope (C t) s s' - W s t‖ = ‖q t‖ := by
      simp only [q, slope_def_module]
    rw [dist_eq_norm, hfinal]
    exact hgron.trans_lt (hbound_g.trans_lt hrhs)
  -- Joint continuity of `(t, s) ↦ W s t` on `Icc t₀ t₁ ×ˢ Ii`
  have hW_cont : ContinuousOn (fun z : ℝ × ℝ => W z.2 z.1) (Icc t₀ t₁ ×ˢ Ii) := by
    intro ⟨tbar, s₀⟩ ⟨htbar, hs₀⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let Cexp := Real.exp ((M : ℝ) * (t₁ - t₀))
    have hCexp_pos : 0 < Cexp := Real.exp_pos _
    let Bw := Lγ * Cexp + 1
    have hBw_pos : 0 < Bw := by positivity
    have hA_unif : UniformContinuousOn (fun z : ℝ × ℝ => A z.2 z.1) (Icc t₀ t₁ ×ˢ Ii) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hA_cont
    let η := ε / (4 * (t₁ - t₀ + 1) * Bw * Cexp)
    have hη_pos : 0 < η := by positivity
    obtain ⟨δA, hδA_pos, hA_close⟩ := Metric.uniformContinuousOn_iff.mp hA_unif η hη_pos
    obtain ⟨δγ, hδγ_pos, hγd_close⟩ := Metric.continuousWithinAt_iff.mp
      (hγi_dcont s₀ hs₀) (ε / (4 * Cexp)) (by positivity)
    obtain ⟨δt, hδt_pos, hWt_close⟩ := Metric.continuousWithinAt_iff.mp
      (hW_cont_t s₀ hs₀ tbar htbar) (ε / 2) (half_pos hε)
    refine ⟨min δt (min δA δγ), lt_min hδt_pos (lt_min hδA_pos hδγ_pos), ?_⟩
    rintro ⟨t', s'⟩ ⟨ht', hs'⟩ hdist
    have hdt : dist t' tbar < δt :=
      (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
    have hds_A : dist s' s₀ < δA :=
      (le_max_right _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hds_γ : dist s' s₀ < δγ :=
      (le_max_right _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun τ => W s' τ - W s₀ τ) (f' := fun τ => A s' τ (W s' τ) - A s₀ τ (W s₀ τ))
      (δ := ε / (4 * Cexp)) (K := (M : ℝ)) (ε := η * Bw) (a := t₀) (b := t₁)
      ((hW_cont_t s' hs').sub (hW_cont_t s₀ hs₀))
      (fun τ hτ => hasDerivWithinAt_Ici_of_Icc hτ
        ((hW_deriv s' hs' τ ⟨hτ.1, hτ.2.le⟩).sub (hW_deriv s₀ hs₀ τ ⟨hτ.1, hτ.2.le⟩)))
      (by rw [hW0 s' hs', hW0 s₀ hs₀]; simpa [dist_eq_norm] using (hγd_close hs' hds_γ).le)
      (fun τ hτ => by
        have hτ_in : τ ∈ Icc t₀ t₁ := ⟨hτ.1, hτ.2.le⟩
        have hsplit : A s' τ (W s' τ) - A s₀ τ (W s₀ τ) =
            A s' τ (W s' τ - W s₀ τ) + (A s' τ - A s₀ τ) (W s₀ τ) := by simp [map_sub]
        rw [hsplit]
        have hAn := hM_bound (C τ s') (hKU_tube τ hτ_in s' (hIi_sub hs')
          (mem_closedBall_self hrU.le)) τ hτ_in
        have h1 : ‖A s' τ (W s' τ - W s₀ τ)‖ ≤ (M : ℝ) * ‖W s' τ - W s₀ τ‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
        have hdist_p : dist (τ, s') (τ, s₀) < δA := by simpa [Prod.dist_eq, dist_self] using hds_A
        have hAdiff : ‖A s' τ - A s₀ τ‖ ≤ η := by
          simpa [dist_eq_norm] using (hA_close (τ, s') ⟨hτ_in, hs'⟩ (τ, s₀) ⟨hτ_in, hs₀⟩ hdist_p).le
        have h2 : ‖(A s' τ - A s₀ τ) (W s₀ τ)‖ ≤ η * Bw :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hAdiff ((hW_bound s₀ hs₀ τ hτ_in).trans (by linarith))
              (norm_nonneg _) hη_pos.le)
        exact (norm_add_le _ _).trans (add_le_add h1 h2))
      t' ht'
    have hbound_g := gronwallBound_le_mul_exp (by positivity : 0 ≤ ε / (4 * Cexp))
      (NNReal.coe_nonneg M) (by positivity : 0 ≤ η * Bw) (sub_nonneg.mpr ht'.1)
      (sub_le_sub_right ht'.2 t₀)
    have hterm1 : ‖W s' t' - W s₀ t'‖ < ε / 2 := by
      have hrhs : (ε / (4 * Cexp) + (η * Bw) * (t₁ - t₀)) * Cexp < ε / 2 := by
        have h1 : ε / (4 * Cexp) * Cexp = ε / 4 := by field_simp [hCexp_pos.ne']
        have h2 : η * Bw * (t₁ - t₀) * Cexp = (ε / 4) * ((t₁ - t₀) / (t₁ - t₀ + 1)) := by
          simp only [η]; field_simp [hCexp_pos.ne', hBw_pos.ne', (by linarith : t₁ - t₀ + 1 ≠ 0)]
        have hfrac : (t₁ - t₀) / (t₁ - t₀ + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith
      exact hgron.trans_lt (hbound_g.trans_lt hrhs)
    have hterm2 : ‖W s₀ t' - W s₀ tbar‖ < ε / 2 := by
      simpa [dist_eq_norm] using hWt_close ht' hdt
    calc dist (W s' t') (W s₀ tbar) = ‖(W s' t' - W s₀ t') + (W s₀ t' - W s₀ tbar)‖ := by
          rw [dist_eq_norm]; abel_nf
      _ ≤ ‖W s' t' - W s₀ t'‖ + ‖W s₀ t' - W s₀ tbar‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
      _ = ε := add_halves ε
  exact ⟨W, hW_deriv, hC_deriv_s, hW_cont⟩

/-- Single `C¹` piece `[a₀, a₁]` of the Kelvin circulation change via variational ODE, FTC, and
Fubini. -/
private lemma kelvin_piece_integral
    {U : Set E3} (hU : IsOpen U) {J : Set ℝ} (hJ : IsOpen J) {ρ : ℝ}
    {v : E3 → ℝ → E3} {p Φ : E3 → ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 (fun z : E3 × ℝ => v z.1 z.2) (U ×ˢ J))
    (hp : ContDiffOn ℝ 1 (fun z : E3 × ℝ => p z.1 z.2) (U ×ˢ J))
    (hΦ : ContDiffOn ℝ 1 (fun z : E3 × ℝ => Φ z.1 z.2) (U ×ˢ J))
    (hEuler : ∀ x ∈ U, ∀ t ∈ J,
      deriv (fun τ => v x τ) t + fderiv ℝ (fun y => v y t) x (v x t) =
        -(ρ⁻¹ • gradient (fun y => p y t) x) - gradient (fun y => Φ y t) x)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (hJcc : Icc t₀ t₁ ⊆ J)
    {γ : ℝ → E3} {C : ℝ → ℝ → E3}
    (hC_init : ∀ s ∈ Icc (0 : ℝ) 1, C t₀ s = γ s)
    (hC_deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun τ => C τ s) (v (C t s) t) (Icc t₀ t₁) t)
    (hC_U : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (0 : ℝ) 1, C t s ∈ U)
    (hC_cont : ContinuousOn (fun z : ℝ × ℝ => C z.1 z.2) (Icc t₀ t₁ ×ˢ Icc 0 1))
    {K_U : Set E3} (hKU_sub : K_U ⊆ U) {rU : ℝ} (hrU : 0 < rU)
    (hKU_tube : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (0 : ℝ) 1, closedBall (C t s) rU ⊆ K_U)
    {M : ℝ≥0} (hM_bound : ∀ x ∈ K_U, ∀ t ∈ Icc t₀ t₁, ‖fderiv ℝ (fun y => v y t) x‖ ≤ (M : ℝ))
    (hdv_unif : UniformContinuousOn
      (fun z : E3 × ℝ => fderiv ℝ (fun y => v y z.2) z.1) (K_U ×ˢ Icc t₀ t₁))
    {a₀ a₁ : ℝ} (ha_lt : a₀ < a₁) (hIi_sub : Icc a₀ a₁ ⊆ Icc (0 : ℝ) 1)
    (hγi : ContDiffOn ℝ 1 γ (Icc a₀ a₁)) :
    let H : ℝ → ℝ → ℝ := fun t s =>
      (1 / 2) * ‖v (C t s) t‖ ^ 2 - ρ⁻¹ * p (C t s) t - Φ (C t s) t
    ((∫ s in a₀..a₁, inner ℝ (v (C t₁ s) t₁) (derivWithin (C t₁) (Icc 0 1) s)) -
      (∫ s in a₀..a₁, inner ℝ (v (C t₀ s) t₀) (derivWithin (C t₀) (Icc 0 1) s)) =
      ∫ t in t₀..t₁, (H t a₁ - H t a₀)) ∧
    IntervalIntegrable (fun s => inner ℝ (v (C t₁ s) t₁) (derivWithin (C t₁) (Icc 0 1) s))
      volume a₀ a₁ ∧
    IntervalIntegrable (fun s => inner ℝ (v (C t₀ s) t₀) (derivWithin (C t₀) (Icc 0 1) s))
      volume a₀ a₁ := by
  intro H
  have hle : t₀ ≤ t₁ := hlt.le
  have ha_le : a₀ ≤ a₁ := ha_lt.le
  let Ii : Set ℝ := Icc a₀ a₁
  obtain ⟨W, hW_deriv, hC_deriv_s, hW_cont⟩ :=
    kelvin_piece_variational hU hJ hv hlt hJcc hC_init hC_deriv hC_U hC_cont
      hKU_sub hrU hKU_tube hM_bound hdv_unif ha_lt hIi_sub hγi
  let A : ℝ → ℝ → E3 →L[ℝ] E3 := fun s t => fderiv ℝ (fun y => v y t) (C t s)
  have hdv_cont : ContinuousOn (fun z : E3 × ℝ => fderiv ℝ (fun y => v y z.2) z.1) (U ×ˢ J) :=
    continuousOn_fderiv_fst_of_contDiffOn hU hJ hv
  have hgp_cont : ContinuousOn (fun z : E3 × ℝ => gradient (fun y => p y z.2) z.1) (U ×ˢ J) :=
    continuousOn_gradient_fst_of_contDiffOn hU hJ hp
  have hgΦ_cont : ContinuousOn (fun z : E3 × ℝ => gradient (fun y => Φ y z.2) z.1) (U ×ˢ J) :=
    continuousOn_gradient_fst_of_contDiffOn hU hJ hΦ
  have hmap_cont : ContinuousOn (fun z : ℝ × ℝ => (C z.1 z.2, z.1)) (Icc t₀ t₁ ×ˢ Ii) :=
    (hC_cont.mono (prod_mono Subset.rfl hIi_sub)).prodMk continuousOn_fst
  have hmap_mem : MapsTo (fun z : ℝ × ℝ => (C z.1 z.2, z.1)) (Icc t₀ t₁ ×ˢ Ii) (U ×ˢ J) :=
    fun ⟨t, s⟩ ⟨ht, hs⟩ => ⟨hC_U t ht s (hIi_sub hs), hJcc ht⟩
  have hA_cont : ContinuousOn (fun z : ℝ × ℝ => A z.2 z.1) (Icc t₀ t₁ ×ˢ Ii) :=
    hdv_cont.comp hmap_cont hmap_mem
  -- Kelvin identity `∂_t f(t, s) = g(t, s) = ∂_s H(t, s)` + FTC + Fubini
  let f : ℝ → ℝ → ℝ := fun t s => inner ℝ (v (C t s) t) (W s t)
  let g : ℝ → ℝ → ℝ := fun t s =>
    inner ℝ (-(ρ⁻¹ • gradient (fun y => p y t) (C t s)) -
      gradient (fun y => Φ y t) (C t s)) (W s t) +
    inner ℝ (v (C t s) t) (A s t (W s t))
  have hvC_cont : ContinuousOn (fun z : ℝ × ℝ => v (C z.1 z.2) z.1) (Icc t₀ t₁ ×ˢ Ii) :=
    hv.continuousOn.comp hmap_cont hmap_mem
  have hg_cont : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2) (Icc t₀ t₁ ×ˢ Ii) := by
    have hgpC : ContinuousOn (fun z : ℝ × ℝ => gradient (fun y => p y z.1) (C z.1 z.2))
        (Icc t₀ t₁ ×ˢ Ii) := hgp_cont.comp hmap_cont hmap_mem
    have hgΦC : ContinuousOn (fun z : ℝ × ℝ => gradient (fun y => Φ y z.1) (C z.1 z.2))
        (Icc t₀ t₁ ×ˢ Ii) := hgΦ_cont.comp hmap_cont hmap_mem
    have hterm1 : ContinuousOn (fun z : ℝ × ℝ =>
        inner ℝ (-(ρ⁻¹ • gradient (fun y => p y z.1) (C z.1 z.2)) -
          gradient (fun y => Φ y z.1) (C z.1 z.2)) (W z.2 z.1)) (Icc t₀ t₁ ×ˢ Ii) :=
      (((hgpC.const_smul ρ⁻¹).neg).sub hgΦC).inner hW_cont
    have hAW : ContinuousOn (fun z : ℝ × ℝ => A z.2 z.1 (W z.2 z.1)) (Icc t₀ t₁ ×ˢ Ii) :=
      hA_cont.clm_apply hW_cont
    exact hterm1.add (hvC_cont.inner hAW)
  have hftc_t : ∀ s ∈ Ii, ∫ t in t₀..t₁, g t s = f t₁ s - f t₀ s := by
    intro s hs
    have hderiv_t : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (fun τ => f τ s) (g t s) (Icc t₀ t₁) t := by
      intro t ht
      have hmem := hasFDerivAt_prod_mem hU hJ hv (hC_U t ht s (hIi_sub hs)) (hJcc ht)
      have hpair : HasDerivWithinAt (fun τ => (C τ s, τ)) (v (C t s) t, (1 : ℝ)) (Icc t₀ t₁) t :=
        (hC_deriv s (hIi_sub hs) t ht).prodMk (hasDerivWithinAt_id t (Icc t₀ t₁))
      have hv_dt : HasDerivWithinAt (fun τ => v (C τ s) τ)
          (-(ρ⁻¹ • gradient (fun y => p y t) (C t s)) - gradient (fun y => Φ y t) (C t s))
          (Icc t₀ t₁) t := by
        have hcomp := hmem.1.hasFDerivAt.comp_hasDerivWithinAt
          (f := fun τ => (C τ s, τ)) t hpair
        rw [hmem.2.2.2 (v (C t s) t), add_comm, hEuler (C t s) (hC_U t ht s (hIi_sub hs))
          t (hJcc ht)] at hcomp
        exact hcomp
      exact (hv_dt.inner ℝ (hW_deriv s hs t ht)).congr_deriv (add_comm _ _)
    have hts_cont : ContinuousOn (fun t : ℝ => (t, s)) (Icc t₀ t₁) :=
      continuousOn_id.prodMk continuousOn_const
    have hcont_t : ContinuousOn (fun t => g t s) (Icc t₀ t₁) := by
      simpa only [Function.comp_def] using hg_cont.comp hts_cont (fun t ht => ⟨ht, hs⟩)
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle
      (fun t ht => (hderiv_t t ht).continuousWithinAt)
      (fun t ht => (hasDerivWithinAt_Ici_of_Icc ⟨ht.1.le, ht.2⟩
        (hderiv_t t ⟨ht.1.le, ht.2.le⟩)).mono Ioi_subset_Ici_self)
      (hcont_t.intervalIntegrable_of_Icc hle)
  have hftc_s : ∀ t ∈ Icc t₀ t₁, ∫ s in a₀..a₁, g t s = H t a₁ - H t a₀ := by
    intro t ht
    have hderiv_s : ∀ s ∈ Ii, HasDerivWithinAt (fun σ => H t σ) (g t s) Ii s := by
      intro s hs
      have hU_ts : C t s ∈ U := hC_U t ht s (hIi_sub hs)
      have hJ_t : t ∈ J := hJcc ht
      have hv_fd := (hasFDerivAt_prod_mem hU hJ hv hU_ts hJ_t).2.1
      have hp_fd := (hasFDerivAt_prod_mem hU hJ hp hU_ts hJ_t).2.1
      have hΦ_fd := (hasFDerivAt_prod_mem hU hJ hΦ hU_ts hJ_t).2.1
      have hCs := hC_deriv_s s hs t ht
      have hv_ds : HasDerivWithinAt (fun σ => v (C t σ) t) (A s t (W s t)) Ii s :=
        hv_fd.comp_hasDerivWithinAt s hCs
      have hnorm_ds : HasDerivWithinAt (fun σ => (1 / 2) * ‖v (C t σ) t‖ ^ 2)
          (inner ℝ (v (C t s) t) (A s t (W s t))) Ii s := by
        have h1 := (hv_ds.inner ℝ hv_ds).const_mul (1 / 2 : ℝ)
        have heq : (fun σ => (1 / 2) * ‖v (C t σ) t‖ ^ 2) =
            fun σ => (1 / 2 : ℝ) * inner ℝ (v (C t σ) t) (v (C t σ) t) := by
          funext σ; rw [real_inner_self_eq_norm_sq]
        rw [heq]
        refine h1.congr_deriv ?_
        rw [real_inner_comm (A s t (W s t)) (v (C t s) t)]; ring
      have hp_ds : HasDerivWithinAt (fun σ => ρ⁻¹ * p (C t σ) t)
          (inner ℝ (ρ⁻¹ • gradient (fun y => p y t) (C t s)) (W s t)) Ii s := by
        refine ((hp_fd.comp_hasDerivWithinAt s hCs).const_mul ρ⁻¹).congr_deriv ?_
        rw [inner_smul_left, RCLike.conj_to_real, inner_gradient_left]
      have hΦ_ds : HasDerivWithinAt (fun σ => Φ (C t σ) t)
          (inner ℝ (gradient (fun y => Φ y t) (C t s)) (W s t)) Ii s := by
        refine (hΦ_fd.comp_hasDerivWithinAt s hCs).congr_deriv ?_
        rw [inner_gradient_left]
      refine ((hnorm_ds.sub hp_ds).sub hΦ_ds).congr_deriv ?_
      simp only [g, inner_sub_left, inner_neg_left]; ring
    have hst_cont : ContinuousOn (fun s : ℝ => (t, s)) Ii :=
      continuousOn_const.prodMk continuousOn_id
    have hcont_s : ContinuousOn (fun s => g t s) Ii := by
      simpa only [Function.comp_def] using hg_cont.comp hst_cont (fun s hs => ⟨ht, hs⟩)
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ha_le
      (fun s hs => (hderiv_s s hs).continuousWithinAt)
      (fun s hs => (hasDerivWithinAt_Ici_of_Icc ⟨hs.1.le, hs.2⟩
        (hderiv_s s ⟨hs.1.le, hs.2.le⟩)).mono Ioi_subset_Ici_self)
      (hcont_s.intervalIntegrable_of_Icc ha_le)
  have hfubini : (∫ s in a₀..a₁, ∫ t in t₀..t₁, g t s) = ∫ t in t₀..t₁, ∫ s in a₀..a₁, g t s := by
    rw [intervalIntegral.integral_of_le ha_le, intervalIntegral.integral_of_le hle]
    simp_rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le ha_le]
    have hint : Integrable (Function.uncurry g)
        ((volume.restrict (Ioc t₀ t₁)).prod (volume.restrict (Ioc a₀ a₁))) := by
      rw [Measure.prod_restrict]
      exact (hg_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact (MeasureTheory.integral_integral_swap hint).symm
  have hident_ae : ∀ t ∈ Icc t₀ t₁,
      EqOn (f t) (fun s => inner ℝ (v (C t s) t) (derivWithin (C t) (Icc 0 1) s)) (Ioo a₀ a₁) := by
    intro t ht s hs
    have hIi_nhds : Ii ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hIcc_nhds : Icc (0 : ℝ) 1 ∈ 𝓝 s := Filter.mem_of_superset hIi_nhds hIi_sub
    have hd_at : HasDerivAt (C t) (W s t) s :=
      (hC_deriv_s s (Ioo_subset_Icc_self hs) t ht).hasDerivAt hIi_nhds
    have hd_eq : derivWithin (C t) (Icc 0 1) s = W s t :=
      hd_at.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s (hIi_sub (Ioo_subset_Icc_self hs)))
    simp only [f, hd_eq]
  have hident : ∀ t ∈ Icc t₀ t₁,
      (∫ s in a₀..a₁, f t s) =
        ∫ s in a₀..a₁, inner ℝ (v (C t s) t) (derivWithin (C t) (Icc 0 1) s) := by
    intro t ht
    rw [intervalIntegral.integral_of_le ha_le, intervalIntegral.integral_of_le ha_le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (hident_ae t ht)
  have hf_int : ∀ t ∈ Icc t₀ t₁, IntervalIntegrable (f t) volume a₀ a₁ := by
    intro t ht
    have hc : ContinuousOn (f t) Ii :=
      (hvC_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨ht, hs⟩)).inner
      (hW_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨ht, hs⟩))
    exact hc.intervalIntegrable_of_Icc ha_le
  have hg_int_piece : ∀ t ∈ Icc t₀ t₁, IntervalIntegrable
      (fun s => inner ℝ (v (C t s) t) (derivWithin (C t) (Icc 0 1) s)) volume a₀ a₁ := by
    intro t ht
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha_le]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha_le).mp (hf_int t ht)).congr_fun
      (hident_ae t ht) measurableSet_Ioo
  refine ⟨?_, hg_int_piece t₁ (right_mem_Icc.mpr hle), hg_int_piece t₀ (left_mem_Icc.mpr hle)⟩
  rw [← hident t₁ (right_mem_Icc.mpr hle), ← hident t₀ (left_mem_Icc.mpr hle),
    ← intervalIntegral.integral_sub (hf_int t₁ (right_mem_Icc.mpr hle))
      (hf_int t₀ (left_mem_Icc.mpr hle))]
  have hcongr1 : (∫ s in a₀..a₁, (f t₁ s - f t₀ s)) = ∫ s in a₀..a₁, ∫ t in t₀..t₁, g t s :=
    intervalIntegral.integral_congr (fun s hs =>
      (hftc_t s (by rwa [uIcc_of_le ha_le] at hs)).symm)
  have hcongr2 : (∫ t in t₀..t₁, ∫ s in a₀..a₁, g t s) = ∫ t in t₀..t₁, (H t a₁ - H t a₀) :=
    intervalIntegral.integral_congr (fun t ht => hftc_s t (by rwa [uIcc_of_le hle] at ht))
  rw [hcongr1, hfubini, hcongr2]

/-- Core forward-time Kelvin circulation proof for `t₀ < t₁` (`Icc t₀ t₁ ⊆ I`). -/
private lemma kelvin_circulation_le
    (U : Set E3) (hU : IsOpen U) (J : Set ℝ) (hJ : IsOpen J) (ρ : ℝ)
    (v : E3 → ℝ → E3) (p Φ : E3 → ℝ → ℝ)
    (hv : ContDiffOn ℝ 1 (fun z : E3 × ℝ => v z.1 z.2) (U ×ˢ J))
    (hp : ContDiffOn ℝ 1 (fun z : E3 × ℝ => p z.1 z.2) (U ×ˢ J))
    (hΦ : ContDiffOn ℝ 1 (fun z : E3 × ℝ => Φ z.1 z.2) (U ×ˢ J))
    (hEuler : ∀ x ∈ U, ∀ t ∈ J,
      deriv (fun τ => v x τ) t + fderiv ℝ (fun y => v y t) x (v x t) =
        -(ρ⁻¹ • gradient (fun y => p y t) x) - gradient (fun y => Φ y t) x)
    (t₀ t₁ : ℝ) (hlt : t₀ < t₁)
    (γ : ℝ → E3) (hγContinuous : ContinuousOn γ (Icc 0 1))
    (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) (hγClosed : γ 0 = γ 1)
    (n : ℕ) (a : Fin (n + 1) → ℝ)
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) (ha1 : a (Fin.last n) = 1)
    (hγC1 : ∀ i : Fin n, ContDiffOn ℝ 1 γ (Icc (a i.castSucc) (a i.succ)))
    (I : Set ℝ) (hIJ : I ⊆ J) (hIcc : Icc t₀ t₁ ⊆ I)
    (X : ℝ → E3 → E3) (hXInitial : ∀ x ∈ U, X t₀ x = x)
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, IsIntegralCurveOn (fun t => X t (γ s)) (fun t x => v x t) I)
    (hXU : ∀ t ∈ I, ∀ s ∈ Icc (0 : ℝ) 1, X t (γ s) ∈ U) :
    let C : ℝ → ℝ → E3 := fun t s => X t (γ s)
    let Γ : ℝ → ℝ := fun t =>
      ∫ s in (0 : ℝ)..1, inner ℝ (v (C t s) t) (derivWithin (C t) (Icc 0 1) s)
    Γ t₁ = Γ t₀ := by
  intro C Γ
  have hle : t₀ ≤ t₁ := hlt.le
  have hJcc : Icc t₀ t₁ ⊆ J := hIcc.trans hIJ
  have hC_init : ∀ s ∈ Icc (0 : ℝ) 1, C t₀ s = γ s := fun s hs => hXInitial (γ s) (hγU s hs)
  have hC_deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun τ => C τ s) (v (C t s) t) (Icc t₀ t₁) t :=
    fun s hs t ht => (hX s hs t (hIcc ht)).mono hIcc
  have hC_cont_t : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t => C t s) (Icc t₀ t₁) :=
    fun s hs t ht => (hC_deriv s hs t ht).continuousWithinAt
  have hC_U : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (0 : ℝ) 1, C t s ∈ U :=
    fun t ht s hs => hXU t (hIcc ht) s hs
  have hdv_cont : ContinuousOn (fun z : E3 × ℝ => fderiv ℝ (fun y => v y z.2) z.1) (U ×ˢ J) :=
    continuousOn_fderiv_fst_of_contDiffOn hU hJ hv
  -- Step 1: Joint continuity of `C` on `Icc t₀ t₁ ×ˢ Icc 0 1`
  have hC_cont : ContinuousOn (fun z : ℝ × ℝ => C z.1 z.2) (Icc t₀ t₁ ×ˢ Icc 0 1) := by
    intro ⟨tbar, s₀⟩ ⟨htbar, hs₀⟩
    have hK0_comp : IsCompact ((fun t => C t s₀) '' Icc t₀ t₁) :=
      isCompact_Icc.image_of_continuousOn (hC_cont_t s₀ hs₀)
    have hK0_sub : (fun t => C t s₀) '' Icc t₀ t₁ ⊆ U := by
      rintro _ ⟨t, ht, rfl⟩; exact hC_U t ht s₀ hs₀
    obtain ⟨r₀, hr₀, hthick0⟩ := hK0_comp.exists_cthickening_subset_open hU hK0_sub
    obtain ⟨r₁, hr₁, hcomp1⟩ := hK0_comp.exists_isCompact_cthickening
    let r := min r₀ r₁
    have hr : 0 < r := lt_min hr₀ hr₁
    let K_U := cthickening r ((fun t => C t s₀) '' Icc t₀ t₁)
    have hKU_sub : K_U ⊆ U := (cthickening_mono (min_le_left r₀ r₁) _).trans hthick0
    have hKU_comp : IsCompact K_U :=
      hcomp1.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right r₀ r₁) _)
    have hprod_sub : K_U ×ˢ Icc t₀ t₁ ⊆ U ×ˢ J := prod_mono hKU_sub hJcc
    obtain ⟨L₀, hL₀⟩ := ((hKU_comp.prod isCompact_Icc).image_of_continuousOn
      (continuous_norm.comp_continuousOn (hdv_cont.mono hprod_sub))).isBounded.subset_closedBall 0
    let L := max L₀ 0
    have hL : 0 ≤ L := le_max_right L₀ 0
    have hbound : ∀ x ∈ K_U, ∀ t ∈ Icc t₀ t₁, ‖fderiv ℝ (fun y => v y t) x‖ ≤ L := by
      intro x hx t ht
      have h1 := hL₀ ⟨(x, t), ⟨hx, ht⟩, rfl⟩
      simp only [mem_closedBall, dist_zero_right, Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left L₀ 0)
    have htube : ∀ t ∈ Icc t₀ t₁, closedBall (C t s₀) r ⊆ K_U := fun t ht =>
      closedBall_subset_cthickening
        (show C t s₀ ∈ (fun t => C t s₀) '' Icc t₀ t₁ from ⟨t, ht, rfl⟩) r
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δs, hδs, hγ_ball⟩ := Metric.continuousWithinAt_iff.mp (hγContinuous s₀ hs₀)
      (min ((r / 2) * Real.exp (-L * (t₁ - t₀))) ((ε / 2) * Real.exp (-L * (t₁ - t₀))))
      (lt_min (by positivity) (by positivity))
    obtain ⟨δt, hδt, ht_ball⟩ := Metric.continuousWithinAt_iff.mp
      (hC_cont_t s₀ hs₀ tbar htbar) (ε / 2) (half_pos hε)
    refine ⟨min δt δs, lt_min hδt hδs, ?_⟩
    rintro ⟨t', s'⟩ ⟨ht', hs'⟩ hdist
    have hdt : dist t' tbar < δt := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
    have hds : dist s' s₀ < δs := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
    have hγd : ‖γ s' - γ s₀‖ <
        min ((r / 2) * Real.exp (-L * (t₁ - t₀))) ((ε / 2) * Real.exp (-L * (t₁ - t₀))) := by
      simpa [dist_eq_norm] using hγ_ball hs' hds
    have hboot_res := (kelvin_gronwall_bootstrap hU hJ hv hJcc hC_init hC_deriv hs₀ hKU_sub hr hL
      htube hbound hs' (hγd.trans_le (min_le_left _ _)) t' ht').2
    have hterm1 : ‖C t' s' - C t' s₀‖ < ε / 2 := by
      have hexp_le : Real.exp (L * (t' - t₀)) ≤ Real.exp (L * (t₁ - t₀)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht'.2 t₀) hL)
      have h1 := mul_lt_mul_of_pos_right (hγd.trans_le (min_le_right _ _))
        (Real.exp_pos (L * (t₁ - t₀)))
      have hcancel : Real.exp (-L * (t₁ - t₀)) * Real.exp (L * (t₁ - t₀)) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have h2 := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg (γ s' - γ s₀))
      nlinarith
    have hterm2 : ‖C t' s₀ - C tbar s₀‖ < ε / 2 := by simpa [dist_eq_norm] using ht_ball ht' hdt
    calc dist (C t' s') (C tbar s₀) = ‖(C t' s' - C t' s₀) + (C t' s₀ - C tbar s₀)‖ := by
          rw [dist_eq_norm]; abel_nf
      _ ≤ ‖C t' s' - C t' s₀‖ + ‖C t' s₀ - C tbar s₀‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
      _ = ε := add_halves ε
  -- Step 2: Uniform compact neighborhood `K_U ⊆ U` around `C '' (Icc t₀ t₁ ×ˢ Icc 0 1)`
  have hKC_comp : IsCompact ((fun z : ℝ × ℝ => C z.1 z.2) '' (Icc t₀ t₁ ×ˢ Icc 0 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hC_cont
  have hKC_sub : (fun z : ℝ × ℝ => C z.1 z.2) '' (Icc t₀ t₁ ×ˢ Icc 0 1) ⊆ U := by
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩; exact hC_U t ht s hs
  obtain ⟨rU0, hrU0, hthickU0⟩ := hKC_comp.exists_cthickening_subset_open hU hKC_sub
  obtain ⟨rU1, hrU1, hcompU1⟩ := hKC_comp.exists_isCompact_cthickening
  let rU := min rU0 rU1
  have hrU : 0 < rU := lt_min hrU0 hrU1
  let K_U := cthickening rU ((fun z : ℝ × ℝ => C z.1 z.2) '' (Icc t₀ t₁ ×ˢ Icc 0 1))
  have hKU_sub : K_U ⊆ U := (cthickening_mono (min_le_left rU0 rU1) _).trans hthickU0
  have hKU_comp : IsCompact K_U :=
    hcompU1.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right rU0 rU1) _)
  have hKU_tube : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (0 : ℝ) 1, closedBall (C t s) rU ⊆ K_U :=
    fun t ht s hs => closedBall_subset_cthickening
      (show C t s ∈ (fun z : ℝ × ℝ => C z.1 z.2) '' (Icc t₀ t₁ ×ˢ Icc 0 1) from
        ⟨(t, s), ⟨ht, hs⟩, rfl⟩) rU
  have hprodU_comp : IsCompact (K_U ×ˢ Icc t₀ t₁) := hKU_comp.prod isCompact_Icc
  have hprodU_sub : K_U ×ˢ Icc t₀ t₁ ⊆ U ×ˢ J := prod_mono hKU_sub hJcc
  obtain ⟨M0, hM0⟩ := (hprodU_comp.image_of_continuousOn
    (continuous_norm.comp_continuousOn (hdv_cont.mono hprodU_sub))).isBounded.subset_closedBall 0
  let M : ℝ≥0 := ⟨max M0 0, le_max_right M0 0⟩
  have hM_bound : ∀ x ∈ K_U, ∀ t ∈ Icc t₀ t₁, ‖fderiv ℝ (fun y => v y t) x‖ ≤ (M : ℝ) := by
    intro x hx t ht
    have h1 := hM0 ⟨(x, t), ⟨hx, ht⟩, rfl⟩
    simp only [mem_closedBall, dist_zero_right, Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left M0 0)
  have hdv_unif : UniformContinuousOn
      (fun z : E3 × ℝ => fderiv ℝ (fun y => v y z.2) z.1) (K_U ×ˢ Icc t₀ t₁) :=
    hprodU_comp.uniformContinuousOn_of_continuous (hdv_cont.mono hprodU_sub)
  -- Step 3: Apply `kelvin_piece_integral` on each piece and telescope
  let H : ℝ → ℝ → ℝ := fun t s =>
    (1 / 2) * ‖v (C t s) t‖ ^ 2 - ρ⁻¹ * p (C t s) t - Φ (C t s) t
  have ha_mem : ∀ k : Fin (n + 1), a k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨by linarith [ha0, ha_mono.monotone (Fin.zero_le k)],
     by linarith [ha1, ha_mono.monotone (Fin.le_last k)]⟩
  have hpiece : ∀ i : Fin n,
      ((∫ s in a i.castSucc..a i.succ,
        inner ℝ (v (C t₁ s) t₁) (derivWithin (C t₁) (Icc 0 1) s)) -
      (∫ s in a i.castSucc..a i.succ,
        inner ℝ (v (C t₀ s) t₀) (derivWithin (C t₀) (Icc 0 1) s)) =
      ∫ t in t₀..t₁, (H t (a i.succ) - H t (a i.castSucc))) ∧
      IntervalIntegrable
        (fun s => inner ℝ (v (C t₁ s) t₁) (derivWithin (C t₁) (Icc 0 1) s))
        volume (a i.castSucc) (a i.succ) ∧
      IntervalIntegrable
        (fun s => inner ℝ (v (C t₀ s) t₀) (derivWithin (C t₀) (Icc 0 1) s))
        volume (a i.castSucc) (a i.succ) := fun i =>
    kelvin_piece_integral hU hJ hv hp hΦ hEuler hlt hJcc hC_init hC_deriv hC_U hC_cont
      hKU_sub hrU hKU_tube hM_bound hdv_unif (ha_mono (Fin.castSucc_lt_succ (i := i)))
      (fun s hs => ⟨by linarith [hs.1, (ha_mem i.castSucc).1],
        by linarith [hs.2, (ha_mem i.succ).2]⟩)
      (hγC1 i)
  have hH_int : ∀ k : Fin (n + 1), IntervalIntegrable (fun t => H t (a k)) volume t₀ t₁ := by
    intro k
    have hmap : ContinuousOn (fun t : ℝ => (C t (a k), t)) (Icc t₀ t₁) :=
      (hC_cont_t (a k) (ha_mem k)).prodMk continuousOn_id
    have hmaps : MapsTo (fun t : ℝ => (C t (a k), t)) (Icc t₀ t₁) (U ×ˢ J) :=
      fun t ht => ⟨hC_U t ht (a k) (ha_mem k), hJcc ht⟩
    have hc : ContinuousOn (fun t => H t (a k)) (Icc t₀ t₁) :=
      ((((hv.continuousOn.comp hmap hmaps).norm.pow 2).const_mul (1 / 2)).sub
        ((hp.continuousOn.comp hmap hmaps).const_mul ρ⁻¹)).sub
        (hΦ.continuousOn.comp hmap hmaps)
    exact hc.intervalIntegrable_of_Icc hle
  let aNat : ℕ → ℝ := fun k => if hk : k < n + 1 then a ⟨k, hk⟩ else 1
  have haNat_castSucc : ∀ i : Fin n, aNat i.1 = a i.castSucc := fun i => by simp [aNat]; rfl
  have haNat_succ : ∀ i : Fin n, aNat (i.1 + 1) = a i.succ := fun i => by simp [aNat]; rfl
  have haNat0 : aNat 0 = 0 := by simp [aNat, ha0]
  have haNatn : aNat n = 1 := by
    have : aNat n = a (Fin.last n) := by simp [aNat, Fin.last]
    rw [this, ha1]
  have hsum1 : (∑ i : Fin n, ∫ s in a i.castSucc..a i.succ,
      inner ℝ (v (C t₁ s) t₁) (derivWithin (C t₁) (Icc 0 1) s)) = Γ t₁ := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := fun s =>
      inner ℝ (v (C t₁ s) t₁) (derivWithin (C t₁) (Icc 0 1) s)) (a := aNat) (n := n)
      (fun k hk => by
        have h1 := (hpiece ⟨k, hk⟩).2.1
        rwa [← haNat_castSucc ⟨k, hk⟩, ← haNat_succ ⟨k, hk⟩] at h1)
    rw [haNat0, haNatn] at h
    simp only [Γ]
    rw [← h, ← Fin.sum_univ_eq_sum_range (fun k => ∫ s in aNat k..aNat (k + 1),
      inner ℝ (v (C t₁ s) t₁) (derivWithin (C t₁) (Icc 0 1) s))]
    exact Finset.sum_congr rfl (fun i _ => by rw [haNat_castSucc i, haNat_succ i])
  have hsum0 : (∑ i : Fin n, ∫ s in a i.castSucc..a i.succ,
      inner ℝ (v (C t₀ s) t₀) (derivWithin (C t₀) (Icc 0 1) s)) = Γ t₀ := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := fun s =>
      inner ℝ (v (C t₀ s) t₀) (derivWithin (C t₀) (Icc 0 1) s)) (a := aNat) (n := n)
      (fun k hk => by
        have h1 := (hpiece ⟨k, hk⟩).2.2
        rwa [← haNat_castSucc ⟨k, hk⟩, ← haNat_succ ⟨k, hk⟩] at h1)
    rw [haNat0, haNatn] at h
    simp only [Γ]
    rw [← h, ← Fin.sum_univ_eq_sum_range (fun k => ∫ s in aNat k..aNat (k + 1),
      inner ℝ (v (C t₀ s) t₀) (derivWithin (C t₀) (Icc 0 1) s))]
    exact Finset.sum_congr rfl (fun i _ => by rw [haNat_castSucc i, haNat_succ i])
  have hdiff : Γ t₁ - Γ t₀ = 0 := by
    rw [← hsum1, ← hsum0, ← Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin n,
        ((∫ s in a i.castSucc..a i.succ,
          inner ℝ (v (C t₁ s) t₁) (derivWithin (C t₁) (Icc 0 1) s)) -
        (∫ s in a i.castSucc..a i.succ,
          inner ℝ (v (C t₀ s) t₀) (derivWithin (C t₀) (Icc 0 1) s)))) =
        ∑ i : Fin n, ∫ t in t₀..t₁, (H t (a i.succ) - H t (a i.castSucc)) :=
      Finset.sum_congr rfl (fun i _ => (hpiece i).1)
    rw [h1]
    simp_rw [intervalIntegral.integral_of_le hle]
    have hint_sum : ∀ (S : Finset (Fin n)),
        IntegrableOn (fun t => ∑ i ∈ S, (H t (a i.succ) - H t (a i.castSucc)))
          (Ioc t₀ t₁) volume ∧
        (∑ i ∈ S, ∫ t in Ioc t₀ t₁, (H t (a i.succ) - H t (a i.castSucc))) =
        ∫ t in Ioc t₀ t₁, ∑ i ∈ S, (H t (a i.succ) - H t (a i.castSucc)) := by
      classical
      intro S
      induction S using Finset.induction with
      | empty => simp
      | @insert i S hi ih =>
        have hi_int : IntegrableOn (fun t => H t (a i.succ) - H t (a i.castSucc))
            (Ioc t₀ t₁) volume := ((hH_int i.succ).sub (hH_int i.castSucc)).1
        refine ⟨?_, ?_⟩
        · have hadd : IntegrableOn (fun t => (H t (a i.succ) - H t (a i.castSucc)) +
              ∑ j ∈ S, (H t (a j.succ) - H t (a j.castSucc))) (Ioc t₀ t₁) volume := hi_int.add ih.1
          simpa only [Finset.sum_insert hi] using hadd
        · rw [Finset.sum_insert hi, ih.2, ← MeasureTheory.integral_add hi_int ih.1]
          simp_rw [Finset.sum_insert hi]
    rw [(hint_sum Finset.univ).2]
    have htele : ∀ t : ℝ, (∑ i : Fin n, (H t (a i.succ) - H t (a i.castSucc))) = 0 := by
      intro t
      have hcongr : (∑ i : Fin n, (H t (a i.succ) - H t (a i.castSucc))) =
          ∑ k ∈ Finset.range n, (H t (aNat (k + 1)) - H t (aNat k)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => H t (aNat (k + 1)) - H t (aNat k))]
        exact Finset.sum_congr rfl (fun i _ => by rw [haNat_castSucc i, haNat_succ i])
      rw [hcongr, Finset.sum_range_sub (fun k => H t (aNat k)) n, haNatn, haNat0]
      have hCeq : C t 1 = C t 0 := by simp only [C, hγClosed]
      simp only [H, hCeq, sub_self]
    simp [htele]
  linarith

end Helpers

/-- In an inviscid incompressible fluid on an open set `U ⊆ ℝ³` and an open time interval `J`,
let the velocity `v`, pressure `p`, and body-force potential `Φ` be jointly `C¹`, with constant
density `ρ > 0`, satisfying Euler's momentum equation and zero spatial divergence. If `X` follows
the fluid, starts at the identity at `t₀ ∈ J`, and transports a continuous closed piecewise `C¹`
curve `γ` inside `U` throughout an interval `I ⊆ J` containing `t₀`, then the circulation
`Γ t = ∫ s in 0..1, ⟪v (X t (γ s)) t, ∂ₛ(X t (γ s))⟫` is constant on `I`.

Piecewise `C¹` means `C¹` on each closed subinterval of a finite strictly increasing partition
of `[0, 1]`; tangents need not match at the joins. The parameter derivative is taken within
`[0, 1]`. Its values at the finitely many corners do not affect the integral. Particle paths are
required on `I` only for labels on the initial curve; derivatives within `I` allow endpoints and
singleton intervals. Spatial divergence is the sum of the diagonal entries of the spatial
Fréchet derivative in the standard orthonormal basis of `ℝ³`.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Section 2.2.2,
"Kelvin's Circulation Theorem", p. 29, with Euler equation (2.6) of Section 2.1; published as
*Fluid Mechanics*, Lectures on Theoretical Physics, Volume 4, Cambridge University Press. -/
public theorem kelvin_circulation_constant
    (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    (J : Set ℝ) (hJ : IsOpen J) (hJInterval : J.OrdConnected)
    (ρ : ℝ) (hρ : 0 < ρ)
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p Φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (hv : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => v z.1 z.2) (U ×ˢ J))
    (hp : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => p z.1 z.2) (U ×ˢ J))
    (hΦ : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => Φ z.1 z.2) (U ×ˢ J))
    (hEuler : ∀ x ∈ U, ∀ t ∈ J,
      deriv (fun τ => v x τ) t + fderiv ℝ (fun y => v y t) x (v x t) =
        -(ρ⁻¹ • gradient (fun y => p y t) x) - gradient (fun y => Φ y t) x)
    (hIncompressible : ∀ x ∈ U, ∀ t ∈ J,
      (∑ i : Fin 3, (fderiv ℝ (fun y => v y t) x (EuclideanSpace.single i 1)) i) = 0)
    (t₀ : ℝ) (ht₀ : t₀ ∈ J)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (hγContinuous : ContinuousOn γ (Icc 0 1))
    (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U)
    (hγClosed : γ 0 = γ 1)
    (hγC1 : ∃ (n : ℕ) (a : Fin (n + 1) → ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last n) = 1 ∧
        ∀ i : Fin n, ContDiffOn ℝ 1 γ (Icc (a i.castSucc) (a i.succ)))
    (I : Set ℝ) (hIInterval : I.OrdConnected) (hIJ : I ⊆ J) (ht₀I : t₀ ∈ I)
    (X : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hXInitial : ∀ a ∈ U, X t₀ a = a)
    (hX : ∀ s ∈ Icc (0 : ℝ) 1,
      IsIntegralCurveOn (fun t => X t (γ s)) (fun t x => v x t) I)
    (hXU : ∀ t ∈ I, ∀ s ∈ Icc (0 : ℝ) 1, X t (γ s) ∈ U) :
    let C : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun t s => X t (γ s)
    let Γ : ℝ → ℝ := fun t =>
      ∫ s in (0 : ℝ)..1, inner ℝ (v (C t s) t) (derivWithin (C t) (Icc 0 1) s)
    ∀ t ∈ I, Γ t = Γ t₀ := by
  have _ := hJInterval
  have _ := hρ
  have _ := hIncompressible
  have _ := ht₀
  intro C Γ t₁ ht₁
  obtain ⟨n, a, ha_mono, ha0, ha1, hγC1'⟩ := hγC1
  rcases lt_trichotomy t₀ t₁ with hlt | rfl | hgt
  · exact kelvin_circulation_le U hU J hJ ρ v p Φ hv hp hΦ hEuler t₀ t₁ hlt
      γ hγContinuous hγU hγClosed n a ha_mono ha0 ha1 hγC1' I hIJ
      (hIInterval.out ht₀I ht₁) X hXInitial hX hXU
  · rfl
  · -- Time reversal `τ ↦ -τ` reduces `t₁ < t₀` to `-t₀ < -t₁`
    let J' : Set ℝ := Neg.neg ⁻¹' J
    let I' : Set ℝ := Neg.neg ⁻¹' I
    let v' : E3 → ℝ → E3 := fun x τ => -v x (-τ)
    let p' : E3 → ℝ → ℝ := fun x τ => p x (-τ)
    let Φ' : E3 → ℝ → ℝ := fun x τ => Φ x (-τ)
    let X' : ℝ → E3 → E3 := fun τ x => X (-τ) x
    have hJ' : IsOpen J' := hJ.preimage continuous_neg
    have hmap_neg : MapsTo (fun z : E3 × ℝ => (z.1, -z.2)) (U ×ˢ J') (U ×ˢ J) :=
      fun z hz => ⟨hz.1, hz.2⟩
    have hcd_neg : ContDiff ℝ 1 (fun z : E3 × ℝ => (z.1, -z.2)) :=
      contDiff_fst.prodMk contDiff_snd.neg
    have hv' : ContDiffOn ℝ 1 (fun z : E3 × ℝ => v' z.1 z.2) (U ×ˢ J') :=
      (hv.comp hcd_neg.contDiffOn hmap_neg).neg
    have hp' : ContDiffOn ℝ 1 (fun z : E3 × ℝ => p' z.1 z.2) (U ×ˢ J') :=
      hp.comp hcd_neg.contDiffOn hmap_neg
    have hΦ' : ContDiffOn ℝ 1 (fun z : E3 × ℝ => Φ' z.1 z.2) (U ×ˢ J') :=
      hΦ.comp hcd_neg.contDiffOn hmap_neg
    have hEuler' : ∀ x ∈ U, ∀ τ ∈ J',
        deriv (fun s => v' x s) τ + fderiv ℝ (fun y => v' y τ) x (v' x τ) =
          -(ρ⁻¹ • gradient (fun y => p' y τ) x) - gradient (fun y => Φ' y τ) x := by
      intro x hx τ hτ
      have hτJ : -τ ∈ J := hτ
      have hv_d := (hasFDerivAt_prod_mem hU hJ hv hx hτJ).2.2.1
      have hdt : deriv (fun s => v' x s) τ = deriv (fun s => v x s) (-τ) := by
        have h1 : HasDerivAt (fun s => -v x (-s)) (-((-1 : ℝ) • deriv (fun s => v x s) (-τ))) τ :=
          (hv_d.scomp τ (hasDerivAt_neg τ)).neg
        simpa [v'] using h1.deriv
      have hdx : fderiv ℝ (fun y => v' y τ) x (v' x τ) =
          fderiv ℝ (fun y => v y (-τ)) x (v x (-τ)) := by
        have hfd := (hasFDerivAt_prod_mem hU hJ hv hx hτJ).2.1
        have hneg : HasFDerivAt (fun y => -v y (-τ)) (-(fderiv ℝ (fun y => v y (-τ)) x)) x :=
          hfd.neg
        rw [hneg.fderiv]
        simp [v']
      rw [hdt, hdx]
      exact hEuler x hx (-τ) hτJ
    have hX' : ∀ s ∈ Icc (0 : ℝ) 1,
        IsIntegralCurveOn (fun τ => X' τ (γ s)) (fun τ x => v' x τ) I' := by
      intro s hs τ hτ
      have h1 := hX s hs (-τ) hτ
      have hneg_maps : MapsTo Neg.neg I' I := fun _ h => h
      have hcomp : HasDerivWithinAt (fun τ => X (-τ) (γ s))
          ((-1 : ℝ) • v (X (-τ) (γ s)) (-τ)) I' τ :=
        h1.scomp τ (hasDerivWithinAt_neg τ I') hneg_maps
      simpa [X', v'] using hcomp
    have hIcc' : Icc (-t₀) (-t₁) ⊆ I' := by
      intro τ hτ
      exact hIInterval.out ht₁ ht₀I ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hres := kelvin_circulation_le U hU J' hJ' ρ v' p' Φ' hv' hp' hΦ' hEuler'
      (-t₀) (-t₁) (neg_lt_neg hgt) γ hγContinuous hγU hγClosed n a ha_mono ha0 ha1 hγC1'
      I' (fun _ h => hIJ h) hIcc' X' (fun x hx => by simpa [X'] using hXInitial x hx)
      hX' (fun τ hτ s hs => hXU (-τ) hτ s hs)
    have hΓ_neg : ∀ t : ℝ,
        (∫ s in (0 : ℝ)..1, inner ℝ (v' (X' (-t) (γ s)) (-t))
          (derivWithin (fun s => X' (-t) (γ s)) (Icc 0 1) s)) = -Γ t := by
      intro t
      simp only [Γ, C, v', X', neg_neg, inner_neg_left, intervalIntegral.integral_neg]
    dsimp only at hres
    rw [hΓ_neg t₁, hΓ_neg t₀] at hres
    linarith

end WantedExt.Physics
