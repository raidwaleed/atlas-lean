/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Proof of the finite shape law and root-Horton law for Kingman trees

Proves the two deferred theorems of Y. Kovchegov and I. Zaliapin,
*Random self-similar trees: A mathematical theory of Horton laws*, arXiv:1905.02629v2
(Theorems 21 and 23), in the namespace
`WantedExt.Biology.PopulationGenetics.Coalescent.KingmanHortonWanted`.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.Coalescent.KingmanHortonWanted

open Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton
open MathlibExt.Biology.PopulationGenetics.Coalescent MeasureTheory Filter Topology

section ODESystem

/-- One step of the triangular Smoluchowski ODE: given a continuous function $f$,
returns the solution $h$ to $h' + f h = f^2 / 2$ with $h(0) = 0$. -/
private noncomputable def psiStep (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ u in (0 : ℝ)..t, f u)) *
    ∫ u in (0 : ℝ)..t, Real.exp (∫ v in (0 : ℝ)..u, f v) * ((f u) ^ 2 / 2)

/-- Tail cluster densities $g_j(t)$ for Kingman's coalescent, extended continuously to $\mathbb{R}$
by clamping $g_1(t) = 2 / (\max(t, 0) + 2)$. -/
private noncomputable def kingmanG : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun t => 2 / (max t 0 + 2)
  | j + 2 => psiStep (kingmanG (j + 1))

private lemma psiStep_zero (f : ℝ → ℝ) : psiStep f 0 = 0 := by
  simp [psiStep]

private lemma kingmanG_one_eq {t : ℝ} (ht : 0 ≤ t) :
    kingmanG 1 t = 2 / (t + 2) := by
  simp [kingmanG, max_eq_left ht]

private lemma kingmanG_zero {j : ℕ} (hj : 2 ≤ j) : kingmanG j 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  change psiStep (kingmanG (k + 1)) 0 = 0
  exact psiStep_zero (kingmanG (k + 1))

private lemma hasDerivAt_psiStep {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (psiStep f) ((f t) ^ 2 / 2 - f t * psiStep f t) t := by
  let F : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, f u
  have hF : ∀ x, HasDerivAt F (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  let integrand : ℝ → ℝ := fun u => Real.exp (F u) * ((f u) ^ 2 / 2)
  have hint_cont : Continuous integrand :=
    (Real.continuous_exp.comp hF_cont).mul ((hf.pow 2).div_const 2)
  let I : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, integrand u
  have hI : HasDerivAt I (integrand t) t :=
    intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 t)
      (hint_cont.stronglyMeasurableAtFilter _ _) hint_cont.continuousAt
  have hE : HasDerivAt (fun x => Real.exp (-F x)) (Real.exp (-F t) * (-f t)) t :=
    (hF t).neg.exp
  have hmul : HasDerivAt (psiStep f)
      (Real.exp (-F t) * (-f t) * I t + Real.exp (-F t) * integrand t) t := hE.mul hI
  convert hmul using 1
  simp only [psiStep, F, I, integrand]
  have hexp : Real.exp (-∫ u in (0 : ℝ)..t, f u) * Real.exp (∫ u in (0 : ℝ)..t, f u) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    (f t) ^ 2 / 2 - f t * (Real.exp (-∫ u in (0 : ℝ)..t, f u) *
        ∫ u in (0 : ℝ)..t, Real.exp (∫ v in (0 : ℝ)..u, f v) * (f u ^ 2 / 2))
      = Real.exp (-∫ u in (0 : ℝ)..t, f u) * (-f t) *
          (∫ u in (0 : ℝ)..t, Real.exp (∫ v in (0 : ℝ)..u, f v) * (f u ^ 2 / 2)) +
        (Real.exp (-∫ u in (0 : ℝ)..t, f u) * Real.exp (∫ u in (0 : ℝ)..t, f u)) *
          (f t ^ 2 / 2) := by rw [hexp]; ring
    _ = _ := by ring

private lemma continuous_psiStep {f : ℝ → ℝ} (hf : Continuous f) : Continuous (psiStep f) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_psiStep hf t).continuousAt

private lemma continuous_kingmanG (j : ℕ) : Continuous (kingmanG j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    cases j with
    | zero =>
      refine continuous_const.div ((continuous_id.max continuous_const).add continuous_const) ?_
      intro t
      have h : (0 : ℝ) ≤ max t 0 := le_max_right t 0
      linarith
    | succ j => exact continuous_psiStep ih

private lemma hasDerivAt_kingmanG {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    HasDerivAt (kingmanG (j + 1))
      ((kingmanG j t) ^ 2 / 2 - kingmanG j t * kingmanG (j + 1) t) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simpa [Nat.add_comm, kingmanG] using hasDerivAt_psiStep (continuous_kingmanG (k + 1)) t

private lemma psiStep_nonneg {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ psiStep f t := by
  unfold psiStep
  refine mul_nonneg (Real.exp_nonneg _) ?_
  refine intervalIntegral.integral_nonneg ht fun u _ => ?_
  exact mul_nonneg (Real.exp_nonneg _) (by positivity)

private lemma kingmanG_nonneg (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kingmanG j t := by
  cases j with
  | zero => simp [kingmanG]
  | succ j =>
    cases j with
    | zero => rw [kingmanG_one_eq ht]; positivity
    | succ j => exact psiStep_nonneg ht

private lemma kingmanG_pos {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t) : 0 < kingmanG j t := by
  induction j, hj using Nat.le_induction with
  | base => rw [kingmanG_one_eq ht.le]; positivity
  | succ j hj ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have hcont : Continuous (kingmanG (k + 1)) := continuous_kingmanG (k + 1)
    change 0 < psiStep (kingmanG (k + 1)) t
    unfold psiStep
    refine mul_pos (Real.exp_pos _) ?_
    let F : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, kingmanG (k + 1) v
    have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x =>
      (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).continuousAt
    have hint_cont : Continuous (fun u => Real.exp (F u) * (kingmanG (k + 1) u ^ 2 / 2)) :=
      (Real.continuous_exp.comp hF_cont).mul ((hcont.pow 2).div_const 2)
    refine intervalIntegral.integral_pos ht hint_cont.continuousOn (fun u _ => by positivity) ?_
    refine ⟨t, ⟨ht.le, le_rfl⟩, ?_⟩
    have hpos : 0 < kingmanG (k + 1) t := ih
    positivity

/-- Monotonicity helper: if $u(0) \ge 0$ and $u'(t) + a(t) u(t) \ge 0$ on $[0, \infty)$, then
$u(t) \ge 0$ for all $t \ge 0$. -/
private lemma nonneg_of_gronwall_lower {a u : ℝ → ℝ} (ha : Continuous a)
    (hu : ∀ t ∈ Set.Ici (0 : ℝ), ∃ d, HasDerivWithinAt u d (Set.Ici 0) t ∧ 0 ≤ d + a t * u t)
    (h0 : 0 ≤ u 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ u t := by
  let A : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, a s
  have hA : ∀ x, HasDerivAt A (a x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 x)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  let φ : ℝ → ℝ := fun x => Real.exp (A x) * u x
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro x hx
      obtain ⟨d, hd, _⟩ := hu x hx
      exact ((hA x).exp.hasDerivWithinAt.mul hd).continuousWithinAt
    · intro x hx
      obtain ⟨d, hd, _⟩ := hu x (interior_subset hx)
      have hhd : HasDerivAt u d x := hd.hasDerivAt (Ici_mem_nhds (by simpa using hx))
      exact ((hA x).exp.mul hhd).differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d, hd, hge⟩ := hu x (interior_subset hx)
      have hhd : HasDerivAt u d x := hd.hasDerivAt (Ici_mem_nhds (by simpa using hx))
      have hprod : HasDerivAt φ (Real.exp (A x) * a x * u x + Real.exp (A x) * d) x :=
        (hA x).exp.mul hhd
      rw [hprod.deriv]
      have : Real.exp (A x) * a x * u x + Real.exp (A x) * d =
          Real.exp (A x) * (d + a x * u x) := by ring
      rw [this]
      exact mul_nonneg (Real.exp_nonneg _) hge
  have hle : φ 0 ≤ φ t := hφ_mono Set.self_mem_Ici ht ht
  have hφ0 : 0 ≤ φ 0 := by
    simp only [φ, A, intervalIntegral.integral_same, Real.exp_zero, one_mul]
    exact h0
  have hφt : 0 ≤ Real.exp (A t) * u t := hφ0.trans hle
  exact nonneg_of_mul_nonneg_right hφt (Real.exp_pos _)

private lemma kingmanG_one_hasDerivWithinAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (kingmanG 1) (-(kingmanG 1 t) ^ 2 / 2) (Set.Ici 0) t := by
  have h1 : HasDerivAt (fun x : ℝ => 2 / (x + 2)) (-(2 / (t + 2)) ^ 2 / 2) t := by
    have hden : t + 2 ≠ 0 := by linarith
    have hd : HasDerivAt (fun x : ℝ => (x + 2)⁻¹) (-1 / (t + 2) ^ 2) t :=
      (hasDerivAt_id t |>.add_const (2 : ℝ)).inv hden
    convert hd.const_mul (2 : ℝ) using 1
    · ext x; rw [div_eq_mul_inv]
    · field_simp
  rw [kingmanG_one_eq ht]
  exact (h1.hasDerivWithinAt (s := Set.Ici 0)).congr (fun x hx => kingmanG_one_eq hx)
    (kingmanG_one_eq ht)

private lemma kingmanG_antitone_j {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    kingmanG (j + 1) t ≤ kingmanG j t := by
  induction j, hj using Nat.le_induction generalizing t with
  | base =>
    suffices 0 ≤ (fun x => kingmanG 1 x - kingmanG 2 x) t by linarith
    refine nonneg_of_gronwall_lower (u := fun x => kingmanG 1 x - kingmanG 2 x)
      (continuous_kingmanG 1) ?_ ?_ ht
    · intro x hx
      refine ⟨-(kingmanG 1 x) ^ 2 / 2 -
        ((kingmanG 1 x) ^ 2 / 2 - kingmanG 1 x * kingmanG 2 x), ?_, ?_⟩
      · exact (kingmanG_one_hasDerivWithinAt hx).sub
          (hasDerivAt_kingmanG le_rfl x).hasDerivWithinAt
      · linarith
    · rw [kingmanG_one_eq le_rfl, kingmanG_zero le_rfl]; norm_num
  | succ j hj _ =>
    suffices 0 ≤ (fun x => kingmanG (j + 1) x - kingmanG (j + 2) x) t by linarith
    refine nonneg_of_gronwall_lower (u := fun x => kingmanG (j + 1) x - kingmanG (j + 2) x)
      (continuous_kingmanG (j + 1)) ?_ ?_ ht
    · intro x hx
      refine ⟨((kingmanG j x) ^ 2 / 2 - kingmanG j x * kingmanG (j + 1) x) -
        ((kingmanG (j + 1) x) ^ 2 / 2 - kingmanG (j + 1) x * kingmanG (j + 2) x), ?_, ?_⟩
      · exact (hasDerivAt_kingmanG hj x).hasDerivWithinAt.sub
          (hasDerivAt_kingmanG (by omega) x).hasDerivWithinAt
      · have hsq : 0 ≤ (kingmanG j x - kingmanG (j + 1) x) ^ 2 / 2 := by positivity
        linarith
    · rw [kingmanG_zero (by omega), kingmanG_zero (by omega), sub_self]

private lemma kingmanG_le_one {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    kingmanG j t ≤ 2 / (t + 2) := by
  induction j, hj using Nat.le_induction with
  | base => exact (kingmanG_one_eq ht).le
  | succ j hj ih => exact (kingmanG_antitone_j hj ht).trans ih

private lemma integrableOn_Ioi_inv_add_sq {a b : ℝ} (hab : 0 < a + b) :
    IntegrableOn (fun t : ℝ => (1 / (t + b)) ^ 2) (Set.Ioi a) := by
  have hderiv : ∀ t ∈ Set.Ioi a,
      HasDerivAt (fun x : ℝ => -1 / (x + b)) ((1 / (t + b)) ^ 2) t := by
    intro t ht
    have hden : t + b ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hd : HasDerivAt (fun x : ℝ => (x + b)⁻¹) (-1 / (t + b) ^ 2) t :=
      (hasDerivAt_id t |>.add_const b).inv hden
    convert hd.const_mul (-1 : ℝ) using 1
    · ext x; rw [div_eq_mul_inv]
    · field_simp
  have hcont : ContinuousWithinAt (fun x : ℝ => -1 / (x + b)) (Set.Ici a) a :=
    (continuousAt_const.div (continuousAt_id.add continuousAt_const)
      (by simpa using hab.ne')).continuousWithinAt
  have htend : Tendsto (fun x : ℝ => -1 / (x + b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun t _ => sq_nonneg _) htend

private lemma integrableOn_inv_add_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (1 / (t + a)) ^ 2) (Set.Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_inv_add_sq (by linarith)

private lemma kingmanG_sq_integrableOn {j : ℕ} (hj : 1 ≤ j) :
    IntegrableOn (fun t => (kingmanG j t) ^ 2) (Set.Ici 0) := by
  refine ((integrableOn_inv_add_sq (by norm_num : (0 : ℝ) < 2)).const_mul 4).mono'
    ((continuous_kingmanG j).pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hnn : 0 ≤ kingmanG j t := kingmanG_nonneg j ht
  have hle : kingmanG j t ≤ 2 / (t + 2) := kingmanG_le_one hj ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq : (kingmanG j t) ^ 2 ≤ (2 / (t + 2)) ^ 2 :=
    pow_le_pow_left₀ hnn hle 2
  have heq : 4 * (1 / (t + 2)) ^ 2 = (2 / (t + 2)) ^ 2 := by ring
  linarith

/-- Limiting branch frequencies $c_j = \frac{1}{2} \int_0^\infty g_j(t)^2\,dt$. -/
private noncomputable def kingmanC (j : ℕ) : ℝ :=
  (1 / 2) * ∫ t in Set.Ici (0 : ℝ), (kingmanG j t) ^ 2

private lemma kingmanC_pos {j : ℕ} (hj : 1 ≤ j) : 0 < kingmanC j := by
  unfold kingmanC
  refine mul_pos (by norm_num) ?_
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact sq_nonneg _
  · exact (kingmanG_sq_integrableOn hj).mono_set Set.Ioi_subset_Ici_self
  · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun t => (kingmanG j t) ^ 2) ∩ Set.Ioi 0 := by
      intro t ht
      refine ⟨?_, ht⟩
      exact pow_ne_zero 2 (kingmanG_pos hj ht).ne'
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)

private lemma kingmanG_tendsto_zero {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (kingmanG j) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop
    (tendsto_id.atTop_add tendsto_const_nhds) : Tendsto (fun t : ℝ => 2 / (t + 2)) atTop (𝓝 0))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact kingmanG_nonneg j ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact kingmanG_le_one hj ht

private lemma kingmanG_mul_integrableOn {j : ℕ} (hj : 1 ≤ j) :
    IntegrableOn (fun t => kingmanG j t * kingmanG (j + 1) t) (Set.Ici 0) := by
  refine (kingmanG_sq_integrableOn hj).mono'
    ((continuous_kingmanG j).mul (continuous_kingmanG (j + 1))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have h1 := kingmanG_nonneg j ht
  have h2 := kingmanG_nonneg (j + 1) ht
  have hle := kingmanG_antitone_j hj ht
  rw [Real.norm_of_nonneg (mul_nonneg h1 h2), sq]
  exact mul_le_mul_of_nonneg_left hle h1

private lemma kingmanC_eq_integral_mul {j : ℕ} (hj : 1 ≤ j) :
    kingmanC j = ∫ t in Set.Ici (0 : ℝ), kingmanG j t * kingmanG (j + 1) t := by
  have hsq_ioi : IntegrableOn (fun t => (kingmanG j t) ^ 2 / 2) (Set.Ioi 0) :=
    ((kingmanG_sq_integrableOn hj).mono_set Set.Ioi_subset_Ici_self).div_const 2
  have hmul_ioi : IntegrableOn (fun t => kingmanG j t * kingmanG (j + 1) t) (Set.Ioi 0) :=
    (kingmanG_mul_integrableOn hj).mono_set Set.Ioi_subset_Ici_self
  have hint : IntegrableOn
      (fun t => (kingmanG j t) ^ 2 / 2 - kingmanG j t * kingmanG (j + 1) t) (Set.Ioi 0) :=
    hsq_ioi.sub hmul_ioi
  have hzero : ∫ t in Set.Ioi (0 : ℝ),
      ((kingmanG j t) ^ 2 / 2 - kingmanG j t * kingmanG (j + 1) t) = 0 - kingmanG (j + 1) 0 :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (continuous_kingmanG (j + 1)).continuousWithinAt
      (fun t _ => hasDerivAt_kingmanG hj t) hint (kingmanG_tendsto_zero (by omega))
  rw [kingmanG_zero (by omega), sub_zero] at hzero
  rw [MeasureTheory.integral_sub hsq_ioi hmul_ioi] at hzero
  have heq : ∫ t in Set.Ioi (0 : ℝ), (kingmanG j t) ^ 2 / 2 =
      ∫ t in Set.Ioi (0 : ℝ), kingmanG j t * kingmanG (j + 1) t := sub_eq_zero.mp hzero
  unfold kingmanC
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_Ici_eq_integral_Ioi,
    ← heq, ← MeasureTheory.integral_const_mul]
  congr 1; ext t; ring

private lemma kingmanC_ratio_mem_Icc {j : ℕ} (hj : 1 ≤ j) :
    kingmanC j / kingmanC (j + 1) ∈ Set.Icc (2 : ℝ) 4 := by
  have hc1 : 0 < kingmanC j := kingmanC_pos hj
  have hc2 : 0 < kingmanC (j + 1) := kingmanC_pos (by omega)
  constructor
  · rw [le_div_iff₀ hc2]
    have hle : ∫ t in Set.Ici (0 : ℝ), (kingmanG (j + 1) t) ^ 2 ≤
        ∫ t in Set.Ici (0 : ℝ), kingmanG j t * kingmanG (j + 1) t := by
      refine MeasureTheory.setIntegral_mono_on (kingmanG_sq_integrableOn (by omega))
        (kingmanG_mul_integrableOn hj) measurableSet_Ici fun t ht => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (kingmanG_antitone_j hj ht) (kingmanG_nonneg (j + 1) ht)
    rw [kingmanC_eq_integral_mul hj]
    unfold kingmanC
    linarith
  · rw [div_le_iff₀ hc2]
    let α : ℝ := kingmanC j / (2 * kingmanC (j + 1))
    have hsq_nn : 0 ≤ ∫ t in Set.Ici (0 : ℝ),
        (kingmanG j t - α * kingmanG (j + 1) t) ^ 2 :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ici fun t _ => sq_nonneg _
    have hexpand : (fun t => (kingmanG j t - α * kingmanG (j + 1) t) ^ 2) =
        fun t => (kingmanG j t) ^ 2 - (2 * α) * (kingmanG j t * kingmanG (j + 1) t) +
          (α ^ 2) * (kingmanG (j + 1) t) ^ 2 := by
      ext t; ring
    rw [hexpand] at hsq_nn
    have hI1 := kingmanG_sq_integrableOn hj
    have hI2 := (kingmanG_mul_integrableOn hj).const_mul (2 * α)
    have hI3 := (kingmanG_sq_integrableOn (by omega : 1 ≤ j + 1)).const_mul (α ^ 2)
    have hI12 : Integrable (fun t => (kingmanG j t) ^ 2 -
        2 * α * (kingmanG j t * kingmanG (j + 1) t)) (volume.restrict (Set.Ici 0)) := hI1.sub hI2
    rw [MeasureTheory.integral_add hI12 hI3,
      MeasureTheory.integral_sub hI1 hI2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hsq_nn
    have h1 : ∫ t in Set.Ici (0 : ℝ), (kingmanG j t) ^ 2 = 2 * kingmanC j := by
      unfold kingmanC; ring
    have h2 : ∫ t in Set.Ici (0 : ℝ), kingmanG j t * kingmanG (j + 1) t = kingmanC j :=
      (kingmanC_eq_integral_mul hj).symm
    have h3 : ∫ t in Set.Ici (0 : ℝ), (kingmanG (j + 1) t) ^ 2 = 2 * kingmanC (j + 1) := by
      unfold kingmanC; ring
    rw [h1, h2, h3] at hsq_nn
    have hcalc : 2 * kingmanC j - 2 * α * kingmanC j + α ^ 2 * (2 * kingmanC (j + 1)) =
        kingmanC j * (4 * kingmanC (j + 1) - kingmanC j) / (2 * kingmanC (j + 1)) := by
      dsimp only [α]
      field_simp
      ring
    rw [hcalc] at hsq_nn
    have hnum : 0 ≤ kingmanC j * (4 * kingmanC (j + 1) - kingmanC j) :=
      (div_nonneg_iff.mp hsq_nn).elim (fun h => h.1) (fun h => by linarith)
    have hdiff : 0 ≤ 4 * kingmanC (j + 1) - kingmanC j :=
      nonneg_of_mul_nonneg_right hnum hc1
    linarith

private lemma integral_Ioi_inv_add_sq {a b : ℝ} (hab : 0 < a + b) :
    ∫ t in Set.Ioi a, (1 / (t + b)) ^ 2 = 1 / (a + b) := by
  have hderiv : ∀ t ∈ Set.Ioi a,
      HasDerivAt (fun x : ℝ => -1 / (x + b)) ((1 / (t + b)) ^ 2) t := by
    intro t ht
    have hden : t + b ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hd : HasDerivAt (fun x : ℝ => (x + b)⁻¹) (-1 / (t + b) ^ 2) t :=
      (hasDerivAt_id t |>.add_const b).inv hden
    convert hd.const_mul (-1 : ℝ) using 1
    · ext x; rw [div_eq_mul_inv]
    · field_simp
  have hcont : ContinuousWithinAt (fun x : ℝ => -1 / (x + b)) (Set.Ici a) a :=
    (continuousAt_const.div (continuousAt_id.add continuousAt_const)
      (by simpa using hab.ne')).continuousWithinAt
  have htend : Tendsto (fun x : ℝ => -1 / (x + b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have hint : IntegrableOn (fun t : ℝ => (1 / (t + b)) ^ 2) (Set.Ioi a) :=
    integrableOn_Ioi_inv_add_sq hab
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend]
  ring

private lemma kingmanC_one : kingmanC 1 = 1 := by
  unfold kingmanC
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), (kingmanG 1 t) ^ 2 =
      4 * ∫ t in Set.Ioi (0 : ℝ), (1 / (t + 2)) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [kingmanG_one_eq (le_of_lt ht)]; ring
  rw [hcongr, integral_Ioi_inv_add_sq (by norm_num)]
  norm_num

/-! ### Log-time rescaling and Fekete submultiplicativity for the root-Horton law -/

/-- Rescaled lineage fraction $y_j(s) = e^s g_j(2 e^s - 2)$. -/
private noncomputable def kingmanY (j : ℕ) (s : ℝ) : ℝ :=
  Real.exp s * kingmanG j (2 * Real.exp s - 2)

/-- Rescaled tail deficit $w_j(s) = e^s (1 - y_j(s))$. -/
private noncomputable def kingmanW (j : ℕ) (s : ℝ) : ℝ :=
  Real.exp s * (1 - kingmanY j s)

private lemma kingmanY_one {s : ℝ} (hs : 0 ≤ s) : kingmanY 1 s = 1 := by
  have harg : 0 ≤ 2 * Real.exp s - 2 := by
    have := Real.one_le_exp hs; linarith
  simp only [kingmanY, kingmanG_one_eq harg]
  have hexp : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  field_simp; ring

private lemma kingmanW_one {s : ℝ} (hs : 0 ≤ s) : kingmanW 1 s = 0 := by
  simp [kingmanW, kingmanY_one hs]

private lemma kingmanY_le_one {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : 0 ≤ s) :
    kingmanY j s ≤ 1 := by
  have harg : 0 ≤ 2 * Real.exp s - 2 := by have := Real.one_le_exp hs; linarith
  have hle := kingmanG_le_one hj harg
  have : 2 * Real.exp s - 2 + 2 = 2 * Real.exp s := by ring
  rw [this] at hle
  unfold kingmanY
  have hexp : 0 < Real.exp s := Real.exp_pos s
  calc Real.exp s * kingmanG j (2 * Real.exp s - 2)
      ≤ Real.exp s * (2 / (2 * Real.exp s)) := mul_le_mul_of_nonneg_left hle hexp.le
    _ = 1 := by field_simp

private lemma kingmanY_antitone_j {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : 0 ≤ s) :
    kingmanY (j + 1) s ≤ kingmanY j s := by
  have harg : 0 ≤ 2 * Real.exp s - 2 := by have := Real.one_le_exp hs; linarith
  exact mul_le_mul_of_nonneg_left (kingmanG_antitone_j hj harg) (Real.exp_nonneg s)

private lemma kingmanW_mono_j {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : 0 ≤ s) :
    kingmanW j s ≤ kingmanW (j + 1) s := by
  unfold kingmanW
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (kingmanY_antitone_j hj hs) 1)
    (Real.exp_nonneg s)

private lemma kingmanW_nonneg {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ kingmanW j s := by
  unfold kingmanW
  exact mul_nonneg (Real.exp_nonneg s) (sub_nonneg.mpr (kingmanY_le_one hj hs))

private lemma kingmanW_zero {j : ℕ} (hj : 2 ≤ j) : kingmanW j 0 = 1 := by
  simp [kingmanW, kingmanY, kingmanG_zero hj]

private lemma hasDerivAt_kingmanY {j : ℕ} (hj : 1 ≤ j) (s : ℝ) :
    HasDerivAt (kingmanY (j + 1))
      ((kingmanY j s) ^ 2 - (2 * kingmanY j s - 1) * kingmanY (j + 1) s) s := by
  have harg : HasDerivAt (fun x : ℝ => 2 * Real.exp x - 2) (2 * Real.exp s) s := by
    simpa using ((Real.hasDerivAt_exp s).const_mul 2).sub_const 2
  have hcomp : HasDerivAt (fun x => kingmanG (j + 1) (2 * Real.exp x - 2))
      (((kingmanG j (2 * Real.exp s - 2)) ^ 2 / 2 -
        kingmanG j (2 * Real.exp s - 2) * kingmanG (j + 1) (2 * Real.exp s - 2)) *
        (2 * Real.exp s)) s :=
    (hasDerivAt_kingmanG hj (2 * Real.exp s - 2)).comp s harg
  have hmul : HasDerivAt (kingmanY (j + 1)) _ s := (Real.hasDerivAt_exp s).mul hcomp
  convert hmul using 1
  simp only [kingmanY]
  ring

private lemma hasDerivAt_kingmanW {j : ℕ} (hj : 1 ≤ j) (s : ℝ) :
    HasDerivAt (kingmanW (j + 1))
      ((1 - kingmanY j s) * (2 * kingmanW (j + 1) s - kingmanW j s)) s := by
  have h1 : HasDerivAt (fun x => 1 - kingmanY (j + 1) x)
      (-((kingmanY j s) ^ 2 - (2 * kingmanY j s - 1) * kingmanY (j + 1) s)) s :=
    (hasDerivAt_kingmanY hj s).const_sub 1
  have hmul : HasDerivAt (kingmanW (j + 1)) _ s := (Real.hasDerivAt_exp s).mul h1
  convert hmul using 1
  simp only [kingmanW]
  ring

private lemma kingmanW_monotoneOn {j : ℕ} (hj : 1 ≤ j) :
    MonotoneOn (kingmanW j) (Set.Ici 0) := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      intro a ha b hb _
      rw [kingmanW_one ha, kingmanW_one hb]
    | succ j =>
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.mpr fun s =>
          (hasDerivAt_kingmanW (by omega : 1 ≤ j + 1) s).continuousAt).continuousOn
      · intro s _
        exact (hasDerivAt_kingmanW (by omega : 1 ≤ j + 1) s).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : 0 ≤ s := interior_subset hs
        rw [(hasDerivAt_kingmanW (by omega : 1 ≤ j + 1) s).deriv]
        have h1 : 0 ≤ 1 - kingmanY (j + 1) s := sub_nonneg.mpr (kingmanY_le_one (by omega) hs0)
        have h2 : kingmanW (j + 1) s ≤ kingmanW (j + 2) s := kingmanW_mono_j (by omega) hs0
        have h3 : 0 ≤ kingmanW (j + 2) s := kingmanW_nonneg (by omega) hs0
        exact mul_nonneg h1 (by linarith)

private lemma kingmanW_bddAbove {j : ℕ} (hj : 1 ≤ j) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Ici (0 : ℝ), kingmanW j s ≤ M := by
  induction j, hj using Nat.le_induction with
  | base =>
    exact ⟨0, le_rfl, fun s hs => (kingmanW_one hs).le⟩
  | succ j hj ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    refine ⟨Real.exp (2 * M), (Real.exp_pos _).le, fun s hs => ?_⟩
    let φ : ℝ → ℝ := fun x => Real.exp (2 * M * Real.exp (-x)) * kingmanW (j + 1) x
    have hφ_anti : AntitoneOn φ (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · refine Continuous.continuousOn ?_
        exact (Real.continuous_exp.comp
          (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).mul
          (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_kingmanW hj x).continuousAt)
      · intro x _
        have hE : HasDerivAt (fun t => Real.exp (2 * M * Real.exp (-t)))
            (Real.exp (2 * M * Real.exp (-x)) * (2 * M * (Real.exp (-x) * (-1)))) x :=
          (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul (2 * M)).exp
        exact (hE.mul (hasDerivAt_kingmanW hj x)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := interior_subset hx
        have hE : HasDerivAt (fun t => Real.exp (2 * M * Real.exp (-t)))
            (Real.exp (2 * M * Real.exp (-x)) * (2 * M * (Real.exp (-x) * (-1)))) x :=
          (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul (2 * M)).exp
        have hprod : HasDerivAt φ _ x := hE.mul (hasDerivAt_kingmanW hj x)
        rw [hprod.deriv]
        have hle1 : 1 - kingmanY j x ≤ M * Real.exp (-x) := by
          have hw := hM x hx0
          unfold kingmanW at hw
          rw [Real.exp_neg]
          calc 1 - kingmanY j x
              = (Real.exp x * (1 - kingmanY j x)) * (Real.exp x)⁻¹ := by
                field_simp [(Real.exp_pos x).ne']
            _ ≤ M * (Real.exp x)⁻¹ :=
                mul_le_mul_of_nonneg_right hw (inv_nonneg.mpr (Real.exp_nonneg x))
        have hw1 : 0 ≤ kingmanW (j + 1) x := kingmanW_nonneg (by omega) hx0
        have hw0 : 0 ≤ kingmanW j x := kingmanW_nonneg hj hx0
        have h1 : 0 ≤ 1 - kingmanY j x := sub_nonneg.mpr (kingmanY_le_one hj hx0)
        have hbound : (1 - kingmanY j x) * (2 * kingmanW (j + 1) x - kingmanW j x) ≤
            2 * M * Real.exp (-x) * kingmanW (j + 1) x := by
          calc (1 - kingmanY j x) * (2 * kingmanW (j + 1) x - kingmanW j x)
              ≤ (1 - kingmanY j x) * (2 * kingmanW (j + 1) x) :=
                mul_le_mul_of_nonneg_left (by linarith) h1
            _ ≤ (M * Real.exp (-x)) * (2 * kingmanW (j + 1) x) :=
                mul_le_mul_of_nonneg_right hle1 (by linarith)
            _ = 2 * M * Real.exp (-x) * kingmanW (j + 1) x := by ring
        have hEpos : 0 < Real.exp (2 * M * Real.exp (-x)) := Real.exp_pos _
        nlinarith
    have hle := hφ_anti Set.self_mem_Ici hs hs
    have hφ0 : φ 0 = Real.exp (2 * M) := by
      simp [φ, kingmanW_zero (by omega : 2 ≤ j + 1)]
    rw [hφ0] at hle
    have h1 : 1 ≤ Real.exp (2 * M * Real.exp (-s)) :=
      Real.one_le_exp (mul_nonneg (by linarith) (Real.exp_nonneg _))
    have hwnn : 0 ≤ kingmanW (j + 1) s := kingmanW_nonneg (by omega) hs
    calc kingmanW (j + 1) s = 1 * kingmanW (j + 1) s := (one_mul _).symm
      _ ≤ Real.exp (2 * M * Real.exp (-s)) * kingmanW (j + 1) s :=
        mul_le_mul_of_nonneg_right h1 hwnn
      _ ≤ Real.exp (2 * M) := hle

private noncomputable def kingmanL (j : ℕ) : ℝ :=
  sSup (kingmanW j '' Set.Ici 0)

private lemma kingmanW_le_L {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : 0 ≤ s) :
    kingmanW j s ≤ kingmanL j := by
  obtain ⟨M, _, hM⟩ := kingmanW_bddAbove hj
  exact le_csSup ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩ ⟨s, hs, rfl⟩

private lemma kingmanW_tendsto_L {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (kingmanW j) atTop (𝓝 (kingmanL j)) := by
  obtain ⟨M, _, hM⟩ := kingmanW_bddAbove hj
  have hbdd : BddAbove (kingmanW j '' Set.Ici 0) :=
    ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨_, ⟨s₀, hs₀, rfl⟩, has⟩ := exists_lt_of_lt_csSup
      (Set.nonempty_iff_ne_empty.mpr (by
        intro h
        exact Set.eq_empty_iff_forall_notMem.mp h (kingmanW j 0) ⟨0, Set.self_mem_Ici, rfl⟩)) ha
    filter_upwards [eventually_ge_atTop s₀] with s hs
    exact has.trans_le (kingmanW_monotoneOn hj hs₀ (hs₀.trans hs) hs)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact (kingmanW_le_L hj hs).trans_lt hb

private lemma kingmanL_one : kingmanL 1 = 0 := by
  have h1 : Tendsto (kingmanW 1) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      exact (kingmanW_one hs).symm)
  exact tendsto_nhds_unique (kingmanW_tendsto_L le_rfl) h1

private lemma one_le_kingmanL {j : ℕ} (hj : 2 ≤ j) : 1 ≤ kingmanL j := by
  rw [← kingmanW_zero hj]
  exact kingmanW_le_L (by omega) le_rfl

private lemma kingmanL_nonneg {j : ℕ} (hj : 1 ≤ j) : 0 ≤ kingmanL j :=
  (kingmanW_nonneg hj le_rfl).trans (kingmanW_le_L hj le_rfl)

private noncomputable def kingmanLam (j : ℕ) : ℝ :=
  1 / (1 + kingmanL j)

private lemma kingmanLam_pos {j : ℕ} (hj : 1 ≤ j) : 0 < kingmanLam j := by
  unfold kingmanLam
  have := kingmanL_nonneg hj
  positivity

private lemma kingmanLam_one : kingmanLam 1 = 1 := by
  simp [kingmanLam, kingmanL_one]

private lemma kingmanG_inv_sub_antitone {j : ℕ} (hj : 1 ≤ j) :
    AntitoneOn (fun t : ℝ => 2 / kingmanG j t - t) (Set.Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · refine ContinuousOn.sub ?_ continuousOn_id
    refine continuousOn_const.div (continuous_kingmanG j).continuousOn ?_
    intro t ht
    exact (kingmanG_pos hj ht).ne'
  · intro t ht
    have ht0 : 0 < t := interior_subset ht
    have hgpos : kingmanG j t ≠ 0 := (kingmanG_pos hj ht0).ne'
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        have hd : HasDerivAt (kingmanG 1) (-(kingmanG 1 t) ^ 2 / 2) t :=
          (kingmanG_one_hasDerivWithinAt ht0.le).hasDerivAt (Ici_mem_nhds ht0)
        exact (((hd.inv hgpos).const_mul 2).sub
          (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
      | succ j =>
        have hd := hasDerivAt_kingmanG (by omega : 1 ≤ j + 1) t
        exact (((hd.inv hgpos).const_mul 2).sub
          (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht0 : 0 < t := interior_subset ht
    have hgpos : 0 < kingmanG j t := kingmanG_pos hj ht0
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        have hd : HasDerivAt (kingmanG 1) (-(kingmanG 1 t) ^ 2 / 2) t :=
          (kingmanG_one_hasDerivWithinAt ht0.le).hasDerivAt (Ici_mem_nhds ht0)
        have hfull : HasDerivAt (fun x => 2 / kingmanG 1 x - x)
            (2 * (-(-(kingmanG 1 t) ^ 2 / 2) / (kingmanG 1 t) ^ 2) - 1) t := by
          convert ((hd.inv hgpos.ne').const_mul 2).sub (hasDerivAt_id t) using 1
          ext x; simp [div_eq_mul_inv]
        rw [hfull.deriv]
        have hne : kingmanG 1 t ≠ 0 := hgpos.ne'
        field_simp
        linarith
      | succ j =>
        have hd := hasDerivAt_kingmanG (by omega : 1 ≤ j + 1) t
        have hfull : HasDerivAt (fun x => 2 / kingmanG (j + 2) x - x)
            (2 * (-((kingmanG (j + 1) t) ^ 2 / 2 - kingmanG (j + 1) t * kingmanG (j + 2) t) /
              (kingmanG (j + 2) t) ^ 2) - 1) t := by
          convert ((hd.inv hgpos.ne').const_mul 2).sub (hasDerivAt_id t) using 1
          ext x; simp [div_eq_mul_inv]
        rw [hfull.deriv]
        have hne : (kingmanG (j + 2) t) ^ 2 ≠ 0 := pow_ne_zero 2 hgpos.ne'
        have heq : 2 * (-((kingmanG (j + 1) t) ^ 2 / 2 -
            kingmanG (j + 1) t * kingmanG (j + 2) t) / (kingmanG (j + 2) t) ^ 2) - 1 =
            -((kingmanG (j + 1) t - kingmanG (j + 2) t) ^ 2 / (kingmanG (j + 2) t) ^ 2) := by
          field_simp; ring
        rw [heq]
        exact neg_nonpos.mpr (by positivity)

private lemma kingmanG_inv_sub_tendsto {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun t : ℝ => 2 / kingmanG j t - t) atTop (𝓝 (2 + 2 * kingmanL j)) := by
  have hY : Tendsto (kingmanY j) atTop (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-s) * kingmanW j s) atTop (𝓝 (0 * kingmanL j)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).mul (kingmanW_tendsto_L hj)
    rw [zero_mul] at h1
    have h2 : Tendsto (fun s : ℝ => 1 - Real.exp (-s) * kingmanW j s) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h1
    rw [sub_zero] at h2
    refine h2.congr' (Eventually.of_forall fun s => ?_)
    simp only [kingmanW, Real.exp_neg]
    have hexp : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    field_simp
    ring
  have hS : Tendsto (fun s : ℝ => 2 + 2 * kingmanW j s / kingmanY j s) atTop
      (𝓝 (2 + 2 * kingmanL j / 1)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.mul (kingmanW_tendsto_L hj)).div hY one_ne_zero)
  rw [div_one] at hS
  have hlog : Tendsto (fun t : ℝ => Real.log ((t + 2) / 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  refine (hS.comp hlog).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hpos : 0 < (t + 2) / 2 := by linarith
  have hexp : Real.exp (Real.log ((t + 2) / 2)) = (t + 2) / 2 := Real.exp_log hpos
  simp only [Function.comp_apply, kingmanW, kingmanY, hexp]
  have h2t : 2 * ((t + 2) / 2) - 2 = t := by ring
  rw [h2t]
  have hgne : kingmanG j t ≠ 0 := (kingmanG_pos hj ht).ne'
  have ht2 : t + 2 ≠ 0 := by linarith
  field_simp
  ring

private lemma kingmanG_le_rescaled_one {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    kingmanG j t ≤ kingmanLam j * kingmanG 1 (kingmanLam j * t) := by
  have hlam : 0 < kingmanLam j := kingmanLam_pos hj
  have harg : 0 ≤ kingmanLam j * t := mul_nonneg hlam.le ht
  rw [kingmanG_one_eq harg]
  have hle_rhs : kingmanLam j * (2 / (kingmanLam j * t + 2)) =
      2 / (t + (2 + 2 * kingmanL j)) := by
    unfold kingmanLam
    have h1 : 1 + kingmanL j ≠ 0 := by linarith [kingmanL_nonneg hj]
    have h2 : t + (2 + 2 * kingmanL j) ≠ 0 := by linarith [kingmanL_nonneg hj]
    field_simp
  rw [hle_rhs]
  rcases eq_or_lt_of_le ht with rfl | htpos
  · cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero => rw [kingmanG_one_eq le_rfl, kingmanL_one]; norm_num
      | succ j =>
        rw [kingmanG_zero (by omega)]
        have := kingmanL_nonneg (by omega : 1 ≤ j + 2)
        positivity
  · have hge : 2 + 2 * kingmanL j ≤ 2 / kingmanG j t - t := by
      refine le_of_tendsto (kingmanG_inv_sub_tendsto hj) ?_
      filter_upwards [eventually_ge_atTop t] with u hu
      exact kingmanG_inv_sub_antitone hj htpos (htpos.trans_le hu) hu
    have hgpos : 0 < kingmanG j t := kingmanG_pos hj htpos
    have hden : 0 < t + (2 + 2 * kingmanL j) := by linarith [kingmanL_nonneg hj]
    rw [le_div_iff₀ hden]
    have hge' : t + (2 + 2 * kingmanL j) ≤ 2 / kingmanG j t := by linarith
    calc kingmanG j t * (t + (2 + 2 * kingmanL j))
        ≤ kingmanG j t * (2 / kingmanG j t) := mul_le_mul_of_nonneg_left hge' hgpos.le
      _ = 2 := by field_simp

private lemma psiStep_mono {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hfh : ∀ t ∈ Set.Ici (0 : ℝ), f t ≤ h t)
    (hpf : ∀ t ∈ Set.Ici (0 : ℝ), psiStep f t ≤ f t) {t : ℝ} (ht : 0 ≤ t) :
    psiStep f t ≤ psiStep h t := by
  suffices 0 ≤ (fun x => psiStep h x - psiStep f x) t by linarith
  refine nonneg_of_gronwall_lower (u := fun x => psiStep h x - psiStep f x) hh ?_ ?_ ht
  · intro x hx
    refine ⟨((h x) ^ 2 / 2 - h x * psiStep h x) - ((f x) ^ 2 / 2 - f x * psiStep f x), ?_, ?_⟩
    · exact (hasDerivAt_psiStep hh x).hasDerivWithinAt.sub
        (hasDerivAt_psiStep hf x).hasDerivWithinAt
    · have h1 : 0 ≤ h x - f x := sub_nonneg.mpr (hfh x hx)
      have h2 : 0 ≤ (h x + f x) / 2 - psiStep f x := by
        have := hfh x hx
        have := hpf x hx
        linarith
      have heq : ((h x) ^ 2 / 2 - h x * psiStep h x) - ((f x) ^ 2 / 2 - f x * psiStep f x) +
          h x * (psiStep h x - psiStep f x) =
          (h x - f x) * ((h x + f x) / 2 - psiStep f x) := by ring
      rw [heq]
      exact mul_nonneg h1 h2
  · rw [psiStep_zero, psiStep_zero, sub_self]

private lemma psiStep_scale {f : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    psiStep (fun x => lam * f (lam * x)) t = lam * psiStep f (lam * t) := by
  unfold psiStep
  have hsub1 : ∀ x : ℝ, ∫ u in (0 : ℝ)..x, lam * f (lam * u) = ∫ v in (0 : ℝ)..(lam * x), f v := by
    intro x
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := x) f hlam.ne'
    rw [mul_zero, smul_eq_mul] at h
    rw [intervalIntegral.integral_const_mul, h]
    field_simp [hlam.ne']
  simp_rw [hsub1]
  have hsub2 : ∫ u in (0 : ℝ)..t,
      Real.exp (∫ v in (0 : ℝ)..(lam * u), f v) * ((lam * f (lam * u)) ^ 2 / 2) =
      lam * ∫ w in (0 : ℝ)..(lam * t),
        Real.exp (∫ v in (0 : ℝ)..w, f v) * ((f w) ^ 2 / 2) := by
    let g : ℝ → ℝ := fun w => Real.exp (∫ v in (0 : ℝ)..w, f v) * ((f w) ^ 2 / 2)
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := t) g hlam.ne'
    rw [mul_zero, smul_eq_mul] at h
    have hrewrite : (fun u => Real.exp (∫ v in (0 : ℝ)..(lam * u), f v) *
        ((lam * f (lam * u)) ^ 2 / 2)) = fun u => lam ^ 2 * g (lam * u) := by
      ext u; simp only [g]; ring
    rw [hrewrite, intervalIntegral.integral_const_mul, h]
    have hmul : lam ^ 2 * (lam⁻¹ * ∫ x in (0 : ℝ)..(lam * t), g x) =
        lam * ∫ x in (0 : ℝ)..(lam * t), g x := by field_simp [hlam.ne']
    exact hmul
  rw [hsub2]
  ring

private lemma kingmanG_le_rescaled {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    kingmanG (i + j - 1) t ≤ kingmanLam i * kingmanG j (kingmanLam i * t) := by
  induction j, hj using Nat.le_induction generalizing t with
  | base =>
    simpa [Nat.add_sub_cancel] using kingmanG_le_rescaled_one hi ht
  | succ j hj ih =>
    have hlam := kingmanLam_pos hi
    have h1 : i + (j + 1) - 1 = (i + j - 1) + 1 := by omega
    rw [h1]
    have hge1 : 1 ≤ i + j - 1 := by omega
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hge1
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' hj
    have hstepL : ∀ x, kingmanG ((i + j - 1) + 1) x = psiStep (kingmanG (i + j - 1)) x := by
      intro x; rw [ha]; rfl
    have hstepR : kingmanG (j + 1) (kingmanLam i * t) =
        psiStep (kingmanG j) (kingmanLam i * t) := by
      rw [hb]; rfl
    rw [hstepL t, hstepR, ← psiStep_scale hlam t]
    refine psiStep_mono (continuous_kingmanG (i + j - 1))
      (continuous_const.mul ((continuous_kingmanG j).comp (continuous_const.mul continuous_id)))
      (fun x hx => ih hx) ?_ ht
    intro x hx
    rw [← hstepL x]
    exact kingmanG_antitone_j hge1 hx

private lemma kingmanLam_submultiplicative : Submultiplicative (fun k => kingmanLam (k + 1)) := by
  intro m n
  have h1 : ∀ t : ℝ, 0 < t →
      kingmanG (m + n + 1) t ≤
        (kingmanLam (m + 1) * kingmanLam (n + 1)) *
          kingmanG 1 ((kingmanLam (m + 1) * kingmanLam (n + 1)) * t) := by
    intro t ht
    have hlam_m := kingmanLam_pos (by omega : 1 ≤ m + 1)
    have hstep1 := kingmanG_le_rescaled (i := m + 1) (j := n + 1) (by omega) (by omega) ht.le
    have hidx : m + 1 + (n + 1) - 1 = m + n + 1 := by omega
    rw [hidx] at hstep1
    have hstep2 := kingmanG_le_rescaled_one (j := n + 1) (by omega)
      (mul_nonneg hlam_m.le ht.le)
    calc kingmanG (m + n + 1) t
        ≤ kingmanLam (m + 1) * kingmanG (n + 1) (kingmanLam (m + 1) * t) := hstep1
      _ ≤ kingmanLam (m + 1) *
            (kingmanLam (n + 1) * kingmanG 1 (kingmanLam (n + 1) * (kingmanLam (m + 1) * t))) :=
          mul_le_mul_of_nonneg_left hstep2 hlam_m.le
      _ = (kingmanLam (m + 1) * kingmanLam (n + 1)) *
            kingmanG 1 ((kingmanLam (m + 1) * kingmanLam (n + 1)) * t) := by ring_nf
  have hprod_pos : 0 < kingmanLam (m + 1) * kingmanLam (n + 1) :=
    mul_pos (kingmanLam_pos (by omega)) (kingmanLam_pos (by omega))
  have h2 : ∀ t : ℝ, 0 < t →
      2 / (kingmanLam (m + 1) * kingmanLam (n + 1)) ≤ 2 / kingmanG (m + n + 1) t - t := by
    intro t ht
    have hle := h1 t ht
    have harg : 0 ≤ (kingmanLam (m + 1) * kingmanLam (n + 1)) * t :=
      mul_nonneg hprod_pos.le ht.le
    rw [kingmanG_one_eq harg] at hle
    have hden_eq : (kingmanLam (m + 1) * kingmanLam (n + 1)) *
        (2 / (kingmanLam (m + 1) * kingmanLam (n + 1) * t + 2)) =
        2 / (t + 2 / (kingmanLam (m + 1) * kingmanLam (n + 1))) := by
      have hne : kingmanLam (m + 1) * kingmanLam (n + 1) ≠ 0 := hprod_pos.ne'
      have hne2 : t + 2 / (kingmanLam (m + 1) * kingmanLam (n + 1)) ≠ 0 := by positivity
      have hmul_eq : kingmanLam (m + 1) * kingmanLam (n + 1) *
          (t + 2 / (kingmanLam (m + 1) * kingmanLam (n + 1))) =
          kingmanLam (m + 1) * kingmanLam (n + 1) * t + 2 := by
        rw [mul_add, mul_div_cancel₀ _ hne]
      rw [mul_div_assoc', div_eq_div_iff (by positivity) hne2]
      linear_combination 2 * hmul_eq
    rw [hden_eq] at hle
    have hgpos : 0 < kingmanG (m + n + 1) t := kingmanG_pos (by omega) ht
    have hden : 0 < t + 2 / (kingmanLam (m + 1) * kingmanLam (n + 1)) := by positivity
    have hinv : t + 2 / (kingmanLam (m + 1) * kingmanLam (n + 1)) ≤
        2 / kingmanG (m + n + 1) t := by
      rw [le_div_iff₀ hgpos]
      have := (le_div_iff₀ hden).mp hle
      linarith
    linarith
  have hlim : 2 / (kingmanLam (m + 1) * kingmanLam (n + 1)) ≤ 2 + 2 * kingmanL (m + n + 1) :=
    ge_of_tendsto (kingmanG_inv_sub_tendsto (by omega : 1 ≤ m + n + 1))
      (eventually_gt_atTop 0 |>.mono h2)
  have h2eq : 2 + 2 * kingmanL (m + n + 1) = 2 / kingmanLam (m + n + 1) := by
    unfold kingmanLam
    have : 1 + kingmanL (m + n + 1) ≠ 0 := by linarith [kingmanL_nonneg (by omega : 1 ≤ m + n + 1)]
    field_simp
  rw [h2eq] at hlim
  have hlam_mn := kingmanLam_pos (by omega : 1 ≤ m + n + 1)
  have hmul := (div_le_div_iff₀ hprod_pos hlam_mn).mp hlim
  linarith

private lemma kingmanC_le_lam {j : ℕ} (hj : 1 ≤ j) : kingmanC j ≤ kingmanLam j := by
  have hlam := kingmanLam_pos hj
  let b : ℝ := 2 / kingmanLam j
  have hb : 0 < b := by positivity
  have hle : ∫ t in Set.Ioi (0 : ℝ), (kingmanG j t) ^ 2 ≤
      4 * ∫ t in Set.Ioi (0 : ℝ), (1 / (t + b)) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on
      ((kingmanG_sq_integrableOn hj).mono_set Set.Ioi_subset_Ici_self)
      (((integrableOn_inv_add_sq hb).mono_set Set.Ioi_subset_Ici_self).const_mul 4)
      measurableSet_Ioi fun t ht => ?_
    have h1 := kingmanG_le_rescaled_one hj (le_of_lt ht)
    rw [kingmanG_one_eq (mul_nonneg hlam.le (le_of_lt ht))] at h1
    have h2 : kingmanLam j * (2 / (kingmanLam j * t + 2)) = 2 / (t + b) := by
      dsimp only [b]
      have hne1 : kingmanLam j ≠ 0 := hlam.ne'
      have hne2 : t + 2 / kingmanLam j ≠ 0 := by
        have ht0 : 0 < t := ht
        positivity
      have hmul_eq : kingmanLam j * (t + 2 / kingmanLam j) = kingmanLam j * t + 2 := by
        rw [mul_add, mul_div_cancel₀ _ hne1]
      rw [mul_div_assoc', div_eq_div_iff (by have ht0 : 0 < t := ht; positivity) hne2]
      linear_combination 2 * hmul_eq
    rw [h2] at h1
    have hsq := pow_le_pow_left₀ (kingmanG_nonneg j (le_of_lt ht)) h1 2
    have h4 : 4 * (1 / (t + b)) ^ 2 = (2 / (t + b)) ^ 2 := by ring
    linarith
  unfold kingmanC
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have heval : ∫ t in Set.Ioi (0 : ℝ), (1 / (t + b)) ^ 2 = 1 / b := by
    simpa using integral_Ioi_inv_add_sq (a := 0) (b := b) (by linarith)
  rw [heval] at hle
  have hcalc : (1 / 2) * (4 * (1 / b)) = kingmanLam j := by
    dsimp only [b]; field_simp [hlam.ne']; ring
  linarith

private lemma eighth_lam_le_kingmanC {j : ℕ} (hj : 1 ≤ j) :
    (1 / 8) * kingmanLam j ≤ kingmanC j := by
  by_cases hj1 : j = 1
  · subst hj1; rw [kingmanLam_one, kingmanC_one]; norm_num
  have hj2 : 2 ≤ j := by omega
  have hL1 : 1 ≤ kingmanL j := one_le_kingmanL hj2
  have hLpos : 0 < kingmanL j := by linarith
  -- For t ≥ t₀ := 4 * L_j - 2, we have y_j(s) ≥ 1/2, hence g_j(t) ≥ 1 / (t + 2).
  let t₀ : ℝ := 4 * kingmanL j - 2
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; linarith
  have hlow : ∀ t ∈ Set.Ioi t₀, (1 / (t + 2)) ^ 2 ≤ (kingmanG j t) ^ 2 := by
    intro t ht
    have ht_gt : t₀ < t := Set.mem_Ioi.mp ht
    have ht_pos : 0 < t := ht₀_pos.trans ht_gt
    let s : ℝ := Real.log ((t + 2) / 2)
    have harg : 0 < (t + 2) / 2 := by linarith
    have hs0 : 0 ≤ s := Real.log_nonneg (by linarith)
    have hexp : Real.exp s = (t + 2) / 2 := Real.exp_log harg
    have h2e : 2 * Real.exp s - 2 = t := by rw [hexp]; ring
    have hw : kingmanW j s ≤ kingmanL j := kingmanW_le_L hj hs0
    have hy : 1 / 2 ≤ kingmanY j s := by
      unfold kingmanW at hw
      have hexp_ge : 2 * kingmanL j ≤ Real.exp s := by
        rw [hexp]; dsimp only [t₀] at ht_gt; linarith
      have hexp_pos : 0 < Real.exp s := Real.exp_pos s
      have : 1 - kingmanY j s ≤ 1 / 2 := by
        calc 1 - kingmanY j s = (Real.exp s * (1 - kingmanY j s)) / Real.exp s := by
              field_simp [hexp_pos.ne']
          _ ≤ kingmanL j / Real.exp s := div_le_div_of_nonneg_right hw hexp_pos.le
          _ ≤ kingmanL j / (2 * kingmanL j) :=
              div_le_div_of_nonneg_left hLpos.le (by positivity) hexp_ge
          _ = 1 / 2 := by field_simp [hLpos.ne']
      linarith
    have hg : 1 / (t + 2) ≤ kingmanG j t := by
      unfold kingmanY at hy
      rw [h2e, hexp] at hy
      have ht2 : 0 < t + 2 := by linarith
      have : (1 / 2) / ((t + 2) / 2) ≤ kingmanG j t := by
        rw [div_le_iff₀ harg]
        linarith
      convert this using 1
      field_simp
    exact pow_le_pow_left₀ (by positivity) hg 2
  have hint_low : IntegrableOn (fun t : ℝ => (1 / (t + 2)) ^ 2) (Set.Ioi t₀) :=
    (integrableOn_inv_add_sq (by norm_num : (0 : ℝ) < 2)).mono_set
      (fun t ht => (ht₀_pos.trans ht).le)
  have heval : ∫ t in Set.Ioi t₀, (1 / (t + 2)) ^ 2 = 1 / (t₀ + 2) :=
    integral_Ioi_inv_add_sq (by linarith)
  have hmono : ∫ t in Set.Ioi t₀, (1 / (t + 2)) ^ 2 ≤
      ∫ t in Set.Ici (0 : ℝ), (kingmanG j t) ^ 2 := by
    calc ∫ t in Set.Ioi t₀, (1 / (t + 2)) ^ 2
        ≤ ∫ t in Set.Ioi t₀, (kingmanG j t) ^ 2 :=
          MeasureTheory.setIntegral_mono_on hint_low
            ((kingmanG_sq_integrableOn hj).mono_set fun t ht => (ht₀_pos.trans ht).le)
            measurableSet_Ioi hlow
      _ ≤ ∫ t in Set.Ici (0 : ℝ), (kingmanG j t) ^ 2 :=
          MeasureTheory.setIntegral_mono_set (kingmanG_sq_integrableOn hj)
            (ae_of_all _ fun t => sq_nonneg _)
            (Eventually.of_forall fun t ht => (ht₀_pos.trans ht).le)
  rw [heval] at hmono
  have ht₀_eq : t₀ + 2 = 4 * kingmanL j := by dsimp only [t₀]; ring
  rw [ht₀_eq] at hmono
  unfold kingmanC kingmanLam
  have h1 : 1 / (8 * (1 + kingmanL j)) ≤ 1 / (8 * kingmanL j) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h2 : (1 / 8) * (1 / (1 + kingmanL j)) = 1 / (8 * (1 + kingmanL j)) := by
    rw [one_div_mul_one_div]
  have h3 : (1 / 2) * (1 / (4 * kingmanL j)) = 1 / (8 * kingmanL j) := by
    rw [one_div_mul_one_div]; ring_nf
  linarith

private lemma kingmanC_bounds_pow {j : ℕ} (hj : 1 ≤ j) :
    (4 : ℝ) ^ (-((j - 1 : ℕ) : ℝ)) ≤ kingmanC j ∧
      kingmanC j ≤ (2 : ℝ) ^ (-((j - 1 : ℕ) : ℝ)) := by
  induction j, hj using Nat.le_induction with
  | base => simp [kingmanC_one]
  | succ j hj ih =>
    have hr := kingmanC_ratio_mem_Icc hj
    have hc2 := kingmanC_pos (by omega : 1 ≤ j + 1)
    have hlow : kingmanC j / 4 ≤ kingmanC (j + 1) := by
      have := (div_le_iff₀ hc2).mp hr.2; linarith
    have hhigh : kingmanC (j + 1) ≤ kingmanC j / 2 := by
      have := (le_div_iff₀ hc2).mp hr.1; linarith
    have hexp : ((j + 1 - 1 : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
      have : j + 1 - 1 = (j - 1) + 1 := by omega
      rw [this]; push_cast; ring
    constructor
    · rw [hexp, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_neg_one]
      linarith [ih.1]
    · rw [hexp, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
      linarith [ih.2]

private lemma exists_kingman_rootLaw :
    ∃ R : ℝ, R ∈ Set.Icc (2 : ℝ) 4 ∧ RootLaw kingmanC R := by
  let u : ℕ → ℝ := fun k => kingmanLam (k + 1)
  have hu_sub : Submultiplicative u := kingmanLam_submultiplicative
  have hu_nn : ∀ k, 0 ≤ u k := fun k => (kingmanLam_pos (by omega)).le
  have hu_lim : Tendsto (fun k : ℕ => u k ^ (k : ℝ)⁻¹) atTop (𝓝 hu_sub.lim) :=
    hu_sub.tendsto_lim hu_nn
  -- First show `kingmanC (k + 1) ^ (k : ℝ)⁻¹ → hu_sub.lim`.
  have hc_lim : Tendsto (fun k : ℕ => kingmanC (k + 1) ^ (k : ℝ)⁻¹) atTop (𝓝 hu_sub.lim) := by
    have hlow_lim : Tendsto (fun k : ℕ => ((1 / 8 : ℝ) ^ (k : ℝ)⁻¹) * (u k ^ (k : ℝ)⁻¹))
        atTop (𝓝 hu_sub.lim) := by
      have h8 : Tendsto (fun k : ℕ => ((1 / 8 : ℝ) ^ (k : ℝ)⁻¹) * (u k ^ (k : ℝ)⁻¹))
          atTop (𝓝 (1 * hu_sub.lim)) := by
        refine Tendsto.mul ?_ hu_lim
        have h := (Real.continuous_const_rpow (by norm_num : (1 / 8 : ℝ) ≠ 0)).tendsto 0
        rw [Real.rpow_zero] at h
        exact h.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using h8
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hu_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k _
      rw [← Real.mul_rpow (by norm_num) (hu_nn k)]
      exact Real.rpow_le_rpow (mul_nonneg (by norm_num) (hu_nn k))
        (eighth_lam_le_kingmanC (by omega)) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with k _
      exact Real.rpow_le_rpow (kingmanC_pos (by omega)).le (kingmanC_le_lam (by omega))
        (by positivity)
  -- Show `hu_sub.lim ∈ [1/4, 1/2]`.
  have hlim_bounds : (1 / 4 : ℝ) ≤ hu_sub.lim ∧ hu_sub.lim ≤ 1 / 2 := by
    constructor
    · refine ge_of_tendsto hc_lim ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hlo := (kingmanC_bounds_pow (j := k + 1) (by omega)).1
      have h1 : (4 : ℝ) ^ (-((k : ℕ) : ℝ)) ≤ kingmanC (k + 1) := by simpa using hlo
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at h2
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have h3 : -((k : ℕ) : ℝ) * (k : ℝ)⁻¹ = -1 := by field_simp
      rw [h3, Real.rpow_neg_one] at h2
      simpa [one_div] using h2
    · refine le_of_tendsto hc_lim ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hhi := (kingmanC_bounds_pow (j := k + 1) (by omega)).2
      have h1 : kingmanC (k + 1) ≤ (2 : ℝ) ^ (-((k : ℕ) : ℝ)) := by simpa using hhi
      have h2 := Real.rpow_le_rpow (kingmanC_pos (by omega)).le h1
        (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h2
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have h3 : -((k : ℕ) : ℝ) * (k : ℝ)⁻¹ = -1 := by field_simp
      rw [h3, Real.rpow_neg_one] at h2
      simpa [one_div] using h2
  have hlim_pos : 0 < hu_sub.lim := by linarith
  let R : ℝ := hu_sub.lim⁻¹
  refine ⟨R, ⟨?_, ?_⟩, ?_, ?_⟩
  · change 2 ≤ hu_sub.lim⁻¹
    rw [le_inv_comm₀ (by norm_num) hlim_pos]; linarith
  · change hu_sub.lim⁻¹ ≤ 4
    rw [inv_le_comm₀ hlim_pos (by norm_num)]; linarith
  · exact inv_pos.mpr hlim_pos
  · -- Shift from `k ↦ c (k + 1) ^ (1 / k)` to `j ↦ c j ^ (-1 / j)`.
    have hinv : Tendsto (fun k : ℕ => (kingmanC (k + 1) ^ (k : ℝ)⁻¹)⁻¹) atTop (𝓝 R) :=
      hc_lim.inv₀ hlim_pos.ne'
    have hpow : Tendsto (fun k : ℕ => ((kingmanC (k + 1) ^ (k : ℝ)⁻¹)⁻¹) ^
        ((k : ℝ) / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 (R ^ (1 : ℝ))) := by
      refine hinv.rpow ?_ (Or.inl (inv_pos.mpr hlim_pos).ne')
      have hdiv : Tendsto (fun k : ℕ => (1 : ℝ) / (1 + 1 / (k : ℝ))) atTop (𝓝 (1 / (1 + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat)
          (by norm_num)
      rw [add_zero, div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      push_cast; field_simp
    rw [Real.rpow_one] at hpow
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hcpos := kingmanC_pos (by omega : 1 ≤ k + 1)
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [← Real.rpow_neg hcpos.le, ← Real.rpow_mul hcpos.le]
    congr 1
    field_simp

end ODESystem

section FiniteShapeLaw

open MathlibExt.Combinatorics.Horton MathlibExt.Biology.Phylogenetics.TreeCount
open Cslib.Algorithms.Lean

/-- Multiset of shapes obtained by replacing each leaf of a planar drawing by a cherry. -/
private def splitLeafDrawing : PlaneTree Unit → Multiset Shape
  | .leaf _ => {fork leaf leaf}
  | .node l r =>
      (splitLeafDrawing l).map (fun s => fork s (shape r)) +
      (splitLeafDrawing r).map (fun s => fork (shape l) s)

private lemma splitLeafDrawing_swap {s t : PlaneTree Unit} (h : PlaneTree.Swap s t) :
    splitLeafDrawing s = splitLeafDrawing t := by
  induction h with
  | root l r =>
    simp only [splitLeafDrawing]
    rw [add_comm]
    congr 1 <;> exact Multiset.map_congr rfl fun u _ => fork_comm _ _
  | left r h ih =>
    simp only [splitLeafDrawing, ih, shape, Quot.sound h]
  | right l h ih =>
    simp only [splitLeafDrawing, ih, shape, Quot.sound h]

/-- Multiset of shapes obtained by splitting each leaf of an unordered shape into a cherry. -/
private def shapeSplits : Shape → Multiset Shape :=
  Quot.lift splitLeafDrawing (fun _ _ => splitLeafDrawing_swap)

@[simp] private lemma shapeSplits_leaf : shapeSplits leaf = {fork leaf leaf} := rfl

private lemma shapeSplits_fork (s t : Shape) :
    shapeSplits (fork s t) =
      (shapeSplits s).map (fun u => fork u t) + (shapeSplits t).map (fun u => fork s u) := by
  induction s using Quot.ind with | _ l =>
    induction t using Quot.ind with | _ r => rfl

/-- Equivalence between `Fin m` and `{x : Fin (m + 1) // x ≠ b}` via `b.succAbove`. -/
private noncomputable def succAboveEquiv {m : ℕ} (b : Fin (m + 1)) :
    Fin m ≃ {x : Fin (m + 1) // x ≠ b} :=
  Equiv.ofBijective (fun i : Fin m => ⟨b.succAbove i, Fin.succAbove_ne b i⟩)
    ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨_, hx⟩ => let ⟨i, hi⟩ := Fin.exists_succAbove_eq hx; ⟨i, Subtype.ext hi⟩⟩

private lemma succAboveEquiv_apply {m : ℕ} (b : Fin (m + 1)) (i : Fin m) :
    (succAboveEquiv b i).val = b.succAbove i := rfl

private lemma succAboveEquiv_symm_val {m : ℕ} (b : Fin (m + 1)) (x : {x : Fin (m + 1) // x ≠ b}) :
    b.succAbove ((succAboveEquiv b).symm x) = x.val :=
  congrArg Subtype.val ((succAboveEquiv b).apply_symm_apply x)

/-- Action of a permutation of lineages on a single lineage pair. -/
private def permPair {k : ℕ} (σ : Equiv.Perm (Fin k)) (p : LineagePair k) : LineagePair k :=
  ⟨p.val.map σ.toEmbedding, by rw [Finset.card_map, p.property]⟩

private lemma permPair_bijective {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Function.Bijective (permPair σ) := by
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · ext x
    have hval : p.val.map σ.toEmbedding = q.val.map σ.toEmbedding := congrArg Subtype.val h
    have hx : σ x ∈ p.val.map σ.toEmbedding ↔ σ x ∈ q.val.map σ.toEmbedding := by rw [hval]
    simpa using hx
  · refine ⟨permPair σ⁻¹ q, ?_⟩
    ext x
    simp [permPair, Equiv.Perm.inv_def]

private lemma pair_eq_min'_max' {k : ℕ} (p : LineagePair k) :
    let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
    p.val = {p.val.min' ne, p.val.max' ne} := by
  intro ne
  obtain ⟨x, y, _, hxy_eq⟩ := Finset.card_eq_two.mp p.property
  have hmin : p.val.min' ne = min x y := by simp [hxy_eq]
  have hmax : p.val.max' ne = max x y := by simp [hxy_eq]
  rcases le_total x y with hle | hle
  · rw [hmin, min_eq_left hle, hmax, max_eq_right hle]; exact hxy_eq
  · rw [hmin, min_eq_right hle, hmax, max_eq_left hle, Finset.pair_comm]; exact hxy_eq

/-- Permutation `τ` agreeing with `σ` off `{a, b}` and sending `b ↦ b'`, `a ↦ a'`. -/
private def alignPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (p : LineagePair (m + 1)) :
    Equiv.Perm (Fin (m + 1)) :=
  let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
  let b := p.val.max' ne
  let q := permPair σ p
  let ne' := Finset.card_pos.mp (show 0 < q.val.card by simp [q.property])
  let a' := q.val.min' ne'
  let b' := q.val.max' ne'
  if σ b = b' then σ else Equiv.swap a' b' * σ

private lemma alignPerm_max' {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (p : LineagePair (m + 1)) :
    let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
    let q := permPair σ p
    let ne' := Finset.card_pos.mp (show 0 < q.val.card by simp [q.property])
    alignPerm σ p (p.val.max' ne) = q.val.max' ne' := by
  intro ne q ne'
  unfold alignPerm
  dsimp only
  split_ifs with h
  · exact h
  · have hb_mem : σ (p.val.max' ne) ∈ q.val :=
      Finset.mem_map.mpr ⟨p.val.max' ne, Finset.max'_mem _ _, rfl⟩
    rw [pair_eq_min'_max' q, Finset.mem_insert, Finset.mem_singleton] at hb_mem
    rcases hb_mem with hba' | hbb'
    · rw [Equiv.Perm.mul_apply, hba']
      exact Equiv.swap_apply_left _ _
    · exact (h hbb').elim

/-- Induced permutation on `Fin m` after removing `b` on the domain and `b'` on the codomain. -/
private noncomputable def descendPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (p : LineagePair (m + 1)) : Equiv.Perm (Fin m) :=
  let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
  let b := p.val.max' ne
  let q := permPair σ p
  let ne' := Finset.card_pos.mp (show 0 < q.val.card by simp [q.property])
  let b' := q.val.max' ne'
  let τ := alignPerm σ p
  let hτb : τ b = b' := alignPerm_max' σ p
  let eτ : {x : Fin (m + 1) // x ≠ b} ≃ {x : Fin (m + 1) // x ≠ b'} :=
    { toFun := fun ⟨x, hx⟩ => ⟨τ x, fun h => hx (τ.injective (h.trans hτb.symm))⟩
      invFun := fun ⟨y, hy⟩ => ⟨τ⁻¹ y, fun h => hy (by
        have h1 : τ (τ⁻¹ y) = τ b := congrArg τ h
        simpa [hτb] using h1)⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨y, _⟩ => by ext; simp }
  (succAboveEquiv b).trans (eτ.trans (succAboveEquiv b').symm)

private lemma mergePair_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (p : LineagePair (m + 1)) (f : Fin (m + 1) → Shape) :
    mergePair (permPair σ p) f ∘ descendPerm σ p = mergePair p (f ∘ σ) := by
  let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
  let a := p.val.min' ne
  let b := p.val.max' ne
  let q := permPair σ p
  let ne' := Finset.card_pos.mp (show 0 < q.val.card by simp [q.property])
  let a' := q.val.min' ne'
  let b' := q.val.max' ne'
  have hp2 : p.val = {a, b} := pair_eq_min'_max' p
  have hq2 : q.val = {a', b'} := pair_eq_min'_max' q
  have hab : a ≠ b := (p.val.min'_lt_max'_of_card (by simp [p.property])).ne
  have hσ_pair : ({σ a, σ b} : Finset (Fin (m + 1))) = {a', b'} := by
    have h1 : q.val = p.val.map σ.toEmbedding := rfl
    rw [hp2, Finset.map_insert, Finset.map_singleton] at h1
    exact h1.symm.trans hq2
  have hσa_mem : σ a ∈ ({a', b'} : Finset (Fin (m + 1))) := by rw [← hσ_pair]; simp
  have hσb_mem : σ b ∈ ({a', b'} : Finset (Fin (m + 1))) := by rw [← hσ_pair]; simp
  let τ := alignPerm σ p
  have hτ_succ : ∀ i : Fin m, b'.succAbove (descendPerm σ p i) = τ (b.succAbove i) := fun i =>
    succAboveEquiv_symm_val b' _
  have hτa : τ a = a' := by
    dsimp only [τ, alignPerm]
    split_ifs with hsb
    · rw [Finset.mem_insert, Finset.mem_singleton] at hσa_mem
      rcases hσa_mem with h1 | h2
      · exact h1
      · exact (hab (σ.injective (h2.trans hsb.symm))).elim
    · rw [Finset.mem_insert, Finset.mem_singleton] at hσb_mem hσa_mem
      have hba' : σ b = a' := hσb_mem.resolve_right hsb
      have hab' : σ a = b' := hσa_mem.resolve_left (fun h => hab (σ.injective (h.trans hba'.symm)))
      rw [Equiv.Perm.mul_apply, hab']
      exact Equiv.swap_apply_right _ _
  ext i
  simp only [Function.comp_apply, mergePair]
  change (if b'.succAbove (descendPerm σ p i) = a' then fork (f a') (f b')
      else f (b'.succAbove (descendPerm σ p i))) =
    (if b.succAbove i = a then fork (f (σ a)) (f (σ b)) else f (σ (b.succAbove i)))
  rw [hτ_succ i]
  by_cases hi : b.succAbove i = a
  · rw [hi, hτa, ite_eq_left_iff.mpr (fun h => (h rfl).elim),
      ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    rw [Finset.mem_insert, Finset.mem_singleton] at hσa_mem hσb_mem
    rcases hσa_mem with h1 | h1 <;> rcases hσb_mem with h2 | h2
    · exact (hab (σ.injective (h1.trans h2.symm))).elim
    · rw [h1, h2]
    · rw [h1, h2]; exact fork_comm _ _
    · exact (hab (σ.injective (h1.trans h2.symm))).elim
  · have hne : τ (b.succAbove i) ≠ a' := fun h => hi (τ.injective (h.trans hτa.symm))
    rw [ite_eq_right_iff.mpr (fun h => (hne h).elim),
      ite_eq_right_iff.mpr (fun h => (hi h).elim)]
    dsimp only [τ, alignPerm]
    split_ifs with hsb
    · rfl
    · rw [Finset.mem_insert, Finset.mem_singleton] at hσb_mem hσa_mem
      have hba' : σ b = a' := hσb_mem.resolve_right hsb
      have hab' : σ a = b' := hσa_mem.resolve_left (fun h => hab (σ.injective (h.trans hba'.symm)))
      have hne1 : σ (b.succAbove i) ≠ a' := fun h =>
        Fin.succAbove_ne b i (σ.injective (h.trans hba'.symm))
      have hne2 : σ (b.succAbove i) ≠ b' := fun h =>
        hi (σ.injective (h.trans hab'.symm))
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Split a ranked history on `m + 2` leaves into its first pair and tail history on `m + 1`. -/
private def rankedHistoryEquiv (m : ℕ) :
    RankedHistory (m + 2) ≃ LineagePair (m + 2) × RankedHistory (m + 1) where
  toFun h :=
    (h (0 : Fin (m + 1)), fun i => cast (congrArg LineagePair (by simp [Fin.val_succ])) (h i.succ))
  invFun ph i :=
    Fin.cases (motive := fun i : Fin (m + 1) => LineagePair (m + 2 - i.val))
      ph.1
      (fun j => cast (congrArg LineagePair (by simp [Fin.val_succ])) (ph.2 j))
      i
  left_inv h := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    dsimp only
    rw [Fin.cases_succ, cast_cast, cast_eq]
  right_inv ph := by
    rcases ph with ⟨p, h'⟩
    refine Prod.ext rfl ?_
    funext j
    have h1 : Fin.cases (motive := fun i : Fin (m + 1) => LineagePair (m + 2 - i.val))
        p (fun k => cast (congrArg LineagePair (by simp [Fin.val_succ])) (h' k)) j.succ =
        cast (congrArg LineagePair (by simp [Fin.val_succ])) (h' j) :=
      Fin.cases_succ _
    change cast (congrArg LineagePair (by simp [Fin.val_succ]))
      (Fin.cases (motive := fun i : Fin (m + 1) => LineagePair (m + 2 - i.val))
        p (fun k => cast (congrArg LineagePair (by simp [Fin.val_succ])) (h' k)) j.succ) = h' j
    rw [h1, cast_cast, cast_eq]

private lemma joinHistory_rankedHistoryEquiv_symm (m : ℕ) (p : LineagePair (m + 2))
    (h' : RankedHistory (m + 1)) (f : Fin (m + 2) → Shape) :
    joinHistory (m + 1) ((rankedHistoryEquiv m).symm (p, h')) f =
      joinHistory m h' (mergePair p f) := by
  conv_lhs => unfold joinHistory
  congr 1
  funext j
  have h1 : ((rankedHistoryEquiv m).symm (p, h')) j.succ =
      cast (congrArg LineagePair (by simp [Fin.val_succ])) (h' j) := by
    change Fin.cases (motive := fun i : Fin (m + 1) => LineagePair (m + 2 - i.val))
      p (fun k => cast (congrArg LineagePair (by simp [Fin.val_succ])) (h' k)) j.succ = _
    exact Fin.cases_succ _
  rw [h1]
  exact (cast_cast _ _ _).trans (cast_eq _ _)

/-- Permutation invariance of `joinHistory` summed over all `RankedHistory (m + 1)`. -/
private lemma sum_joinHistory_comp_perm (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (f : Fin (m + 1) → Shape) (g : Shape → ENNReal) :
    ∑ h : RankedHistory (m + 1), g (joinHistory m h (f ∘ σ)) =
      ∑ h : RankedHistory (m + 1), g (joinHistory m h f) := by
  induction m with
  | zero =>
    have hσ0 : σ 0 = 0 := Fin.eq_zero _
    simp [joinHistory, hσ0]
  | succ m ih =>
    have hsplit : ∀ f' : Fin (m + 2) → Shape,
        ∑ h : RankedHistory (m + 2), g (joinHistory (m + 1) h f') =
          ∑ p : LineagePair (m + 2), ∑ h' : RankedHistory (m + 1),
            g (joinHistory m h' (mergePair p f')) := by
      intro f'
      rw [← Equiv.sum_comp (rankedHistoryEquiv m).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun h' _ => ?_
      rw [joinHistory_rankedHistoryEquiv_symm]
    rw [hsplit (f ∘ σ), hsplit f]
    have hrew : ∀ p : LineagePair (m + 2),
        ∑ h' : RankedHistory (m + 1), g (joinHistory m h' (mergePair p (f ∘ σ))) =
          ∑ h' : RankedHistory (m + 1), g (joinHistory m h' (mergePair (permPair σ p) f)) := by
      intro p
      rw [← mergePair_comp_perm σ p f]
      exact ih (descendPerm σ p) (mergePair (permPair σ p) f)
    simp_rw [hrew]
    exact Equiv.sum_comp (Equiv.ofBijective (permPair σ) (permPair_bijective σ))
      (fun q => ∑ h' : RankedHistory (m + 1), g (joinHistory m h' (mergePair q f)))

/-- Splitting a leaf of the initial forest commutes with `joinHistory` on multisets. -/
private lemma shapeSplits_joinHistory (m : ℕ) (h : RankedHistory (m + 1))
    (f : Fin (m + 1) → Shape) :
    shapeSplits (joinHistory m h f) =
      ∑ i : Fin (m + 1), (shapeSplits (f i)).map
        (fun s => joinHistory m h (Function.update f i s)) := by
  induction m with
  | zero =>
    simp [joinHistory, Function.update_self]
  | succ m ih =>
    let p := h ⟨0, by omega⟩
    let h' : RankedHistory (m + 1) :=
      fun i => by simpa only [Fin.val_succ, Nat.add_sub_add_right] using h i.succ
    change shapeSplits (joinHistory m h' (mergePair p f)) = _
    rw [ih h' (mergePair p f)]
    let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
    let a := p.val.min' ne
    let b := p.val.max' ne
    have hab : a < b := p.val.min'_lt_max'_of_card (by simp [p.property])
    obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hab.ne
    rw [Fin.sum_univ_succAbove _ b]
    have hmerge_u : mergePair p f u = fork (f a) (f b) := by
      simp [mergePair, a, b, hu]
    have hupd_a : ∀ s : Shape,
        mergePair p (Function.update f a s) =
          Function.update (mergePair p f) u (fork s (f b)) := by
      intro s; funext i
      by_cases hi : i = u
      · subst hi; simp [mergePair, a, b, hu, hab.ne.symm]
      · have hia : b.succAbove i ≠ a := fun h =>
          hi (Fin.succAbove_right_injective (h.trans hu.symm))
        simp [mergePair, a, b, hi, hia]
    have hupd_b : ∀ s : Shape,
        mergePair p (Function.update f b s) =
          Function.update (mergePair p f) u (fork (f a) s) := by
      intro s; funext i
      by_cases hi : i = u
      · subst hi; simp [mergePair, a, b, hu, hab.ne]
      · have hia : b.succAbove i ≠ a := fun h =>
          hi (Fin.succAbove_right_injective (h.trans hu.symm))
        simp [mergePair, a, b, hi, hia, Fin.succAbove_ne]
    have hupd_other : ∀ (i : Fin (m + 1)), i ≠ u → ∀ s : Shape,
        mergePair p (Function.update f (b.succAbove i) s) =
          Function.update (mergePair p f) i s := by
      intro i hi s; funext j
      have hia : b.succAbove i ≠ a := fun h =>
        hi (Fin.succAbove_right_injective (h.trans hu.symm))
      by_cases hj : j = i
      · subst hj; simp [mergePair, a, b, hia]
      · have hne : b.succAbove j ≠ b.succAbove i := fun h =>
          hj (Fin.succAbove_right_injective h)
        by_cases hja : b.succAbove j = a
        · simp [mergePair, a, b, hj, hja, hia.symm]
        · simp [mergePair, a, b, hj, hja, hne]
    have hLHS_split :
        ∑ i : Fin (m + 1), (shapeSplits (mergePair p f i)).map
            (fun s => joinHistory m h' (Function.update (mergePair p f) i s)) =
          (shapeSplits (mergePair p f u)).map
            (fun s => joinHistory m h' (Function.update (mergePair p f) u s)) +
          ∑ i ∈ Finset.univ.erase u, (shapeSplits (mergePair p f i)).map
            (fun s => joinHistory m h' (Function.update (mergePair p f) i s)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
    have hRHS_split :
        ∑ i : Fin (m + 1), (shapeSplits (f (b.succAbove i))).map
            (fun s => joinHistory (m + 1) h (Function.update f (b.succAbove i) s)) =
          (shapeSplits (f (b.succAbove u))).map
            (fun s => joinHistory (m + 1) h (Function.update f (b.succAbove u) s)) +
          ∑ i ∈ Finset.univ.erase u, (shapeSplits (f (b.succAbove i))).map
            (fun s => joinHistory (m + 1) h (Function.update f (b.succAbove i) s)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
    rw [hLHS_split, hRHS_split, hmerge_u, shapeSplits_fork, Multiset.map_add,
      Multiset.map_map, Multiset.map_map, hu]
    have hterm_a : (shapeSplits (f a)).map
        ((fun s => joinHistory m h' (Function.update (mergePair p f) u s)) ∘
          fun u_1 => fork u_1 (f b)) =
        (shapeSplits (f a)).map (fun s => joinHistory (m + 1) h (Function.update f a s)) := by
      refine Multiset.map_congr rfl fun s _ => ?_
      change joinHistory m h' (Function.update (mergePair p f) u (fork s (f b))) =
        joinHistory m h' (mergePair p (Function.update f a s))
      rw [hupd_a s]
    have hterm_b : (shapeSplits (f b)).map
        ((fun s => joinHistory m h' (Function.update (mergePair p f) u s)) ∘
          fun u_1 => fork (f a) u_1) =
        (shapeSplits (f b)).map (fun s => joinHistory (m + 1) h (Function.update f b s)) := by
      refine Multiset.map_congr rfl fun s _ => ?_
      change joinHistory m h' (Function.update (mergePair p f) u (fork (f a) s)) =
        joinHistory m h' (mergePair p (Function.update f b s))
      rw [hupd_b s]
    have hrest : ∑ i ∈ Finset.univ.erase u, (shapeSplits (mergePair p f i)).map
        (fun s => joinHistory m h' (Function.update (mergePair p f) i s)) =
        ∑ i ∈ Finset.univ.erase u, (shapeSplits (f (b.succAbove i))).map
          (fun s => joinHistory (m + 1) h (Function.update f (b.succAbove i) s)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiu : i ≠ u := (Finset.mem_erase.mp hi).1
      have hia : b.succAbove i ≠ a := fun h =>
        hiu (Fin.succAbove_right_injective (h.trans hu.symm))
      have hmi : mergePair p f i = f (b.succAbove i) := by simp [mergePair, a, b, hia]
      rw [hmi]
      refine Multiset.map_congr rfl fun s _ => ?_
      change joinHistory m h' (Function.update (mergePair p f) i s) =
        joinHistory m h' (mergePair p (Function.update f (b.succAbove i) s))
      rw [hupd_other i hiu s]
    rw [hterm_a, hterm_b, hrest]
    abel

/-- One-step Markov recursion for `kingmanShape` under `randomJoining`. -/
private lemma randomJoining_kingmanShape_succ (n : ℕ) (A : Set Shape) [DecidablePred (· ∈ A)] :
    randomJoining (n + 2) {h | kingmanShape h ∈ A} =
      ((n + 1 : ℕ) : ENNReal)⁻¹ *
        ∑ h' : RankedHistory (n + 1),
          randomJoining (n + 1) {h'} *
            (((shapeSplits (kingmanShape h')).filter (· ∈ A)).card : ENNReal) := by
  classical
  have hLHS : randomJoining (n + 2) {h | kingmanShape h ∈ A} =
      ∑ h : RankedHistory (n + 2),
        if kingmanShape h ∈ A then randomJoining (n + 2) {h} else 0 := by
    have hunion : {h : RankedHistory (n + 2) | kingmanShape h ∈ A} =
        ⋃ h ∈ Finset.univ.filter (fun h : RankedHistory (n + 2) => kingmanShape h ∈ A), {h} := by
      ext h; simp
    rw [hunion, measure_biUnion_finset (fun x _ y _ h => Set.disjoint_singleton.mpr h)
      (fun _ _ => measurableSet_singleton _), Finset.sum_filter]
  rw [hLHS]
  let w2 : ENNReal := ((∏ k ∈ Finset.Icc 2 (n + 2), k.choose 2 : ℕ) : ENNReal)⁻¹
  let w1 : ENNReal := ((∏ k ∈ Finset.Icc 2 (n + 1), k.choose 2 : ℕ) : ENNReal)⁻¹
  have hw2 : ∀ h : RankedHistory (n + 2), randomJoining (n + 2) {h} = w2 :=
    fun h => randomJoining_singleton_eq_inv (n + 2) h
  have hw1 : ∀ h' : RankedHistory (n + 1), randomJoining (n + 1) {h'} = w1 :=
    fun h' => randomJoining_singleton_eq_inv (n + 1) h'
  simp_rw [hw2, hw1]
  have hprod : ∏ k ∈ Finset.Icc 2 (n + 2), k.choose 2 =
      (∏ k ∈ Finset.Icc 2 (n + 1), k.choose 2) * (n + 2).choose 2 := by
    have : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.prod_insert (by simp), mul_comm]
  have hprod1_pos : (0 : ℕ) < ∏ k ∈ Finset.Icc 2 (n + 1), k.choose 2 :=
    Finset.prod_pos fun k hk => Nat.choose_pos (Finset.mem_Icc.mp hk).1
  have hw2_eq : w2 = w1 * (((n + 2).choose 2 : ℕ) : ENNReal)⁻¹ := by
    dsimp only [w2, w1]
    rw [hprod, Nat.cast_mul, ENNReal.mul_inv
      (Or.inl (by exact_mod_cast hprod1_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
  let g : Shape → ENNReal := fun s => if s ∈ A then 1 else 0
  have hsum_eq : (∑ h : RankedHistory (n + 2), if kingmanShape h ∈ A then w2 else 0) =
      w2 * ∑ h : RankedHistory (n + 2), g (kingmanShape h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : kingmanShape h ∈ A <;> simp [g, hh]
  rw [hsum_eq]
  have hdecomp : ∑ h : RankedHistory (n + 2), g (kingmanShape h) =
      ∑ p : LineagePair (n + 2), ∑ h' : RankedHistory (n + 1),
        g (joinHistory n h' (mergePair p (fun _ => leaf))) := by
    rw [← Equiv.sum_comp (rankedHistoryEquiv n).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun h' _ => ?_
    simp only [kingmanShape, joinHistory_rankedHistoryEquiv_symm]
  rw [hdecomp]
  have hconst_i : ∀ i : Fin (n + 1),
      ∑ h' : RankedHistory (n + 1),
        g (joinHistory n h' (Function.update (fun _ => leaf) i (fork leaf leaf))) =
      ∑ h' : RankedHistory (n + 1),
        g (joinHistory n h' (Function.update (fun _ => leaf) ⟨0, by omega⟩ (fork leaf leaf))) := by
    intro i
    have hcomp : Function.update (fun _ : Fin (n + 1) => leaf) i (fork leaf leaf) =
        Function.update (fun _ : Fin (n + 1) => leaf) ⟨0, by omega⟩ (fork leaf leaf) ∘
          Equiv.swap i ⟨0, by omega⟩ := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · by_cases hj0 : j = ⟨0, by omega⟩
        · subst hj0
          have h0i : (0 : Fin (n + 1)) ≠ i := hj
          simp [Function.update_of_ne h0i, Function.update_of_ne h0i.symm]
        · have hsw : Equiv.swap i ⟨0, by omega⟩ j = j := Equiv.swap_apply_of_ne_of_ne hj hj0
          simp only [Function.comp_apply, hsw]
          rw [Function.update_of_ne hj, Function.update_of_ne hj0]
    rw [hcomp]
    exact sum_joinHistory_comp_perm n (Equiv.swap i ⟨0, by omega⟩) _ g
  have hpair_eq : ∀ p : LineagePair (n + 2),
      ∑ h' : RankedHistory (n + 1), g (joinHistory n h' (mergePair p (fun _ => leaf))) =
      ∑ h' : RankedHistory (n + 1),
        g (joinHistory n h' (Function.update (fun _ => leaf) ⟨0, by omega⟩ (fork leaf leaf))) := by
    intro p
    let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
    let a := p.val.min' ne
    let b := p.val.max' ne
    have hab : a < b := p.val.min'_lt_max'_of_card (by simp [p.property])
    obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hab.ne
    have hmp : mergePair p (fun _ => leaf) =
        Function.update (fun _ => leaf) u (fork leaf leaf) := by
      funext i
      by_cases hi : i = u
      · subst hi; simp [mergePair, a, b, hu]
      · have hia : b.succAbove i ≠ a := fun h =>
          hi (Fin.succAbove_right_injective (h.trans hu.symm))
        simp [mergePair, a, b, hi, hia]
    rw [hmp]
    exact hconst_i u
  have hconst_sum : (∑ _p : LineagePair (n + 2), ∑ h' : RankedHistory (n + 1),
        g (joinHistory n h' (Function.update (fun _ => leaf) ⟨0, by omega⟩ (fork leaf leaf)))) =
      (((n + 2).choose 2 : ℕ) : ENNReal) * ∑ h' : RankedHistory (n + 1),
        g (joinHistory n h' (Function.update (fun _ => leaf) ⟨0, by omega⟩ (fork leaf leaf))) := by
    simp
  rw [Finset.sum_congr rfl (fun p _ => hpair_eq p), hconst_sum]
  rw [hw2_eq]
  have hchoose_pos : (((n + 2).choose 2 : ℕ) : ENNReal) ≠ 0 := by
    have : 0 < (n + 2).choose 2 := Nat.choose_pos (by omega)
    exact_mod_cast this.ne'
  have hcancel : w1 * (((n + 2).choose 2 : ℕ) : ENNReal)⁻¹ *
      (((n + 2).choose 2 : ℕ) : ENNReal) = w1 := by
    rw [mul_assoc, ENNReal.inv_mul_cancel hchoose_pos (ENNReal.natCast_ne_top _), mul_one]
  rw [← mul_assoc, hcancel]
  have havg : ((n + 1 : ℕ) : ENNReal) *
      (∑ h' : RankedHistory (n + 1),
        g (joinHistory n h' (Function.update (fun _ => leaf) ⟨0, by omega⟩ (fork leaf leaf)))) =
      ∑ h' : RankedHistory (n + 1),
        (((shapeSplits (kingmanShape h')).filter (· ∈ A)).card : ENNReal) := by
    calc ((n + 1 : ℕ) : ENNReal) * _
        = ∑ i : Fin (n + 1), ∑ h' : RankedHistory (n + 1),
            g (joinHistory n h' (Function.update (fun _ => leaf) i (fork leaf leaf))) := by
          simp_rw [hconst_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ h' : RankedHistory (n + 1), ∑ i : Fin (n + 1),
            g (joinHistory n h' (Function.update (fun _ => leaf) i (fork leaf leaf))) :=
          Finset.sum_comm
      _ = ∑ h' : RankedHistory (n + 1),
            (((shapeSplits (kingmanShape h')).filter (· ∈ A)).card : ENNReal) := by
          refine Finset.sum_congr rfl fun h' _ => ?_
          have hsp := shapeSplits_joinHistory n h' (fun _ => leaf)
          simp only [shapeSplits_leaf, Multiset.map_singleton] at hsp
          change ∑ i : Fin (n + 1),
            g (joinHistory n h' (Function.update (fun _ => leaf) i (fork leaf leaf))) =
            (((shapeSplits (joinHistory n h' (fun _ => leaf))).filter (· ∈ A)).card : ENNReal)
          rw [hsp]
          have hcard : ∀ (s : Finset (Fin (n + 1))) (F : Fin (n + 1) → Shape),
              ((∑ i ∈ s, ({F i} : Multiset Shape)).filter (· ∈ A)).card =
                ∑ i ∈ s, if F i ∈ A then 1 else 0 := by
            intro s F
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.sum_cons, Multiset.filter_add, Multiset.card_add, ih, Finset.sum_cons]
              by_cases hFa : F a ∈ A
              · rw [Multiset.filter_singleton, ite_eq_left_iff.mpr (fun h => (h hFa).elim),
                  ite_eq_left_iff.mpr (fun h => (h hFa).elim), Multiset.card_singleton]
              · rw [Multiset.filter_singleton, ite_eq_right_iff.mpr (fun h => (hFa h).elim),
                  ite_eq_right_iff.mpr (fun h => (hFa h).elim)]
                simp
          rw [hcard Finset.univ _, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hmem :
              joinHistory n h' (Function.update (fun _ => leaf) i (fork leaf leaf)) ∈ A <;>
            simp [g, hmem]
  have hn1_ne : ((n + 1 : ℕ) : ENNReal) ≠ 0 := by positivity
  rw [← Finset.mul_sum, mul_left_comm, ← havg, ← mul_assoc (((n + 1 : ℕ) : ENNReal)⁻¹),
    ENNReal.inv_mul_cancel hn1_ne (ENNReal.natCast_ne_top _), one_mul]

/-! ### Extended white-noise shape law via uniform permutations -/

/-- `extendedShape` is invariant under strictly increasing maps on the list elements. -/
private lemma completeValleys_buildFuel_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) :
    ∀ (fuel : ℕ) (xs : List α),
      completeValleys (CartesianTree.buildFuel fuel (xs.map f)) =
        completeValleys (CartesianTree.buildFuel fuel xs) := by
  intro fuel
  induction fuel with
  | zero => intro xs; rfl
  | succ fuel ih =>
    intro xs
    cases xs with
    | nil => rfl
    | cons a as =>
      have hmin : ∀ (x : α) (ys : List α),
          CartesianTree.listMin (f x) (ys.map f) = f (CartesianTree.listMin x ys) := by
        intro x ys
        induction ys generalizing x with
        | nil => rfl
        | cons y ys ihy =>
          simp only [List.map_cons, CartesianTree.listMin]
          rw [← hf.monotone.map_min, ihy]
      have hsplit : ∀ (m : α) (ys : List α),
          CartesianTree.splitAtFirst (f m) (ys.map f) =
            ((CartesianTree.splitAtFirst m ys).1.map f,
             (CartesianTree.splitAtFirst m ys).2.map f) := by
        intro m ys
        induction ys with
        | nil => rfl
        | cons y ys ihy =>
          simp only [List.map_cons, CartesianTree.splitAtFirst]
          by_cases h : y = m
          · subst h; simp
          · have hne : f y ≠ f m := fun heq => h (hf.injective heq)
            simp [h, hne, ihy]
      simp only [List.map_cons, CartesianTree.buildFuel_cons, completeValleys]
      rw [hmin]
      have hsp := hsplit (CartesianTree.listMin a as) (a :: as)
      rw [List.map_cons] at hsp
      rw [hsp]
      exact congrArg₂ fork (ih _) (ih _)

private lemma extendedShape_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (xs : List α) :
    extendedShape (xs.map f) = extendedShape xs := by
  unfold extendedShape CartesianTree.build
  rw [List.length_map]
  exact completeValleys_buildFuel_map hf xs.length xs

private lemma insertIdx_append_le {α : Type*} (L R : List α) (v : α) {k : ℕ}
    (hk : k ≤ L.length) :
    (L ++ R).insertIdx k v = L.insertIdx k v ++ R := by
  induction L generalizing k with
  | nil =>
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst this; rfl
  | cons x L ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, List.insertIdx_succ_cons]
      rw [ih (Nat.le_of_succ_le_succ hk)]

private lemma insertIdx_append_ge {α : Type*} (L R : List α) (v : α) (j : ℕ) :
    (L ++ R).insertIdx (L.length + j) v = L ++ R.insertIdx j v := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.cons_append, List.length_cons, Nat.succ_add, List.insertIdx_succ_cons, ih]

private lemma map_finRange_val (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  refine List.ext_getElem (by simp) fun i h1 h2 => by simp

/-- Inserting a fresh strict maximum `v` into `xs` at all `xs.length + 1` positions
produces the multiset `shapeSplits (extendedShape xs)`. -/
private lemma shapeSplits_extendedShape_insertIdx {xs : List ℕ} {v : ℕ}
    (hv : ∀ x ∈ xs, x < v) :
    ((List.finRange (xs.length + 1)).map fun k =>
      extendedShape (xs.insertIdx k.val v) : Multiset Shape) =
      shapeSplits (extendedShape xs) := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    cases xs with
    | nil =>
      subst hlen
      have h1 : extendedShape [v] = fork leaf leaf := by
        simp [extendedShape, CartesianTree.build, CartesianTree.buildFuel,
          CartesianTree.listMin, completeValleys]
      have h0 : extendedShape ([] : List ℕ) = leaf := rfl
      simp [List.finRange, h1, h0]
    | cons a as =>
      subst hlen
      set m := CartesianTree.listMin a as
      set parts := CartesianTree.splitAtFirst m (a :: as)
      have hm_mem : m ∈ a :: as := CartesianTree.listMin_mem a as
      obtain ⟨hEq, hLenL, hLenR⟩ := CartesianTree.splitAtFirst_spec m (a :: as) hm_mem
      have hm_lt : m < v := hv m hm_mem
      have hL_lt : ∀ x ∈ parts.1, x < v := fun x hx =>
        hv x (by rw [← hEq]; exact List.mem_append_left _ hx)
      have hR_lt : ∀ x ∈ parts.2, x < v := fun x hx =>
        hv x (by rw [← hEq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      have hlen_sum : (a :: as).length = parts.1.length + 1 + parts.2.length := by
        have h1 := congrArg List.length hEq
        simp only [List.length_append, List.length_cons] at h1
        change as.length + 1 = parts.1.length + 1 + parts.2.length
        change parts.1.length + (parts.2.length + 1) = as.length + 1 at h1
        omega
      have listMin_le_mem : ∀ (x : ℕ) (ys : List ℕ) (y : ℕ), y ∈ x :: ys →
          CartesianTree.listMin x ys ≤ y := by
        intro x ys y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact (CartesianTree.listMin_le _ ys).1
        · exact (CartesianTree.listMin_le _ ys).2 y hy'
      have hmin_ins : ∀ k : Fin ((a :: as).length + 1),
          ∃ b bs, (a :: as).insertIdx k.val v = b :: bs ∧
            CartesianTree.listMin b bs = m := by
        intro k
        have hne : (a :: as).insertIdx k.val v ≠ [] := by
          cases hk : k.val <;> simp [List.insertIdx]
        obtain ⟨b, bs, hbbs⟩ := List.exists_cons_of_ne_nil hne
        refine ⟨b, bs, hbbs, ?_⟩
        apply le_antisymm
        · have hm_in : m ∈ b :: bs := by
            rw [← hbbs, List.mem_insertIdx (Nat.le_of_lt_succ k.isLt)]
            exact Or.inr hm_mem
          exact listMin_le_mem b bs m hm_in
        · have hbm : CartesianTree.listMin b bs ∈ (a :: as).insertIdx k.val v := by
            rw [hbbs]; exact CartesianTree.listMin_mem b bs
          rw [List.mem_insertIdx (Nat.le_of_lt_succ k.isLt)] at hbm
          rcases hbm with rfl | hmem
          · exact hm_lt.le
          · exact listMin_le_mem a as _ hmem
      have haux : ∀ (L R : List ℕ), m ∉ L →
          CartesianTree.splitAtFirst m (L ++ m :: R) = (L, R) := by
        intro L R hL
        induction L with
        | nil => simp [CartesianTree.splitAtFirst]
        | cons x L ihL =>
          have hxm : x ≠ m := fun h => hL (by simp [h])
          have hL' : m ∉ L := fun h => hL (List.mem_cons_of_mem _ h)
          simp [CartesianTree.splitAtFirst, hxm, ihL hL']
      have hsplit_left : ∀ k : ℕ, k ≤ parts.1.length →
          CartesianTree.splitAtFirst m ((a :: as).insertIdx k v) =
            (parts.1.insertIdx k v, parts.2) := by
        intro k hk
        have hins : (a :: as).insertIdx k v = parts.1.insertIdx k v ++ m :: parts.2 := by
          conv_lhs => rw [← hEq]
          exact insertIdx_append_le parts.1 (m :: parts.2) v hk
        rw [hins]
        have hnotm : m ∉ parts.1.insertIdx k v := by
          intro hmem
          rw [List.mem_insertIdx hk] at hmem
          rcases hmem with rfl | hmem
          · exact hm_lt.ne' rfl
          · exact CartesianTree.splitAtFirst_not_mem_fst m (a :: as) hm_mem hmem
        exact haux _ _ hnotm
      have hsplit_right : ∀ j : ℕ, j ≤ parts.2.length →
          CartesianTree.splitAtFirst m ((a :: as).insertIdx (parts.1.length + 1 + j) v) =
            (parts.1, parts.2.insertIdx j v) := by
        intro j _
        have hins : (a :: as).insertIdx (parts.1.length + 1 + j) v =
            parts.1 ++ m :: parts.2.insertIdx j v := by
          conv_lhs => rw [← hEq]
          have hidx : parts.1.length + 1 + j = parts.1.length + (j + 1) := by omega
          rw [hidx, insertIdx_append_ge parts.1 (m :: parts.2) v (j + 1), List.insertIdx_succ_cons]
        rw [hins]
        exact haux _ _ (CartesianTree.splitAtFirst_not_mem_fst m (a :: as) hm_mem)
      have hfuel_eq : ∀ (f1 f2 : ℕ) (ys : List ℕ), ys.length ≤ f1 → ys.length ≤ f2 →
          CartesianTree.buildFuel f1 ys = CartesianTree.buildFuel f2 ys := by
        intro f1
        induction f1 with
        | zero =>
          intro f2 ys h1 _
          have : ys = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h1)
          subst this; cases f2 <;> rfl
        | succ f1 ihf =>
          intro f2 ys h1 h2
          cases f2 with
          | zero =>
            have : ys = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h2)
            subst this; rfl
          | succ f2 =>
            cases ys with
            | nil => rfl
            | cons x xs =>
              simp only [CartesianTree.buildFuel_cons]
              obtain ⟨_, hL', hR'⟩ :=
                CartesianTree.splitAtFirst_spec (CartesianTree.listMin x xs) (x :: xs)
                  (CartesianTree.listMin_mem x xs)
              simp only [List.length_cons] at h1 h2 hL' hR'
              congr 1
              · exact ihf f2 _ (by omega) (by omega)
              · exact ihf f2 _ (by omega) (by omega)
      have has_len : (a :: as).length = as.length + 1 := List.length_cons
      have hext_cons : extendedShape (a :: as) =
          fork (extendedShape parts.1) (extendedShape parts.2) := by
        unfold extendedShape CartesianTree.build
        simp only [List.length_cons, CartesianTree.buildFuel_cons, completeValleys]
        congr 1
        · rw [hfuel_eq as.length parts.1.length parts.1 (by omega) le_rfl]
        · rw [hfuel_eq as.length parts.2.length parts.2 (by omega) le_rfl]
      have hext_ins_L : ∀ k : ℕ, k ≤ parts.1.length →
          extendedShape ((a :: as).insertIdx k v) =
            fork (extendedShape (parts.1.insertIdx k v)) (extendedShape parts.2) := by
        intro k hk
        obtain ⟨b, bs, hbbs, hbm⟩ := hmin_ins ⟨k, by omega⟩
        unfold extendedShape CartesianTree.build
        rw [hbbs, List.length_cons, CartesianTree.buildFuel_cons, completeValleys, hbm, ← hbbs,
          hsplit_left k hk]
        have hlen_ins : (parts.1.insertIdx k v).length = parts.1.length + 1 :=
          List.length_insertIdx_of_le_length hk v
        have hbs_len : bs.length = (a :: as).length := by
          have h1 := congrArg List.length hbbs
          rw [List.length_insertIdx_of_le_length (by omega) v] at h1
          have h2 : (b :: bs).length = bs.length + 1 := List.length_cons
          omega
        congr 1
        · rw [hfuel_eq bs.length (parts.1.insertIdx k v).length _ (by omega) le_rfl]
        · rw [hfuel_eq bs.length parts.2.length _ (by omega) le_rfl]
      have hext_ins_R : ∀ j : ℕ, j ≤ parts.2.length →
          extendedShape ((a :: as).insertIdx (parts.1.length + 1 + j) v) =
            fork (extendedShape parts.1) (extendedShape (parts.2.insertIdx j v)) := by
        intro j hj
        obtain ⟨b, bs, hbbs, hbm⟩ := hmin_ins ⟨parts.1.length + 1 + j, by omega⟩
        unfold extendedShape CartesianTree.build
        rw [hbbs, List.length_cons, CartesianTree.buildFuel_cons, completeValleys, hbm, ← hbbs,
          hsplit_right j hj]
        have hlen_ins : (parts.2.insertIdx j v).length = parts.2.length + 1 :=
          List.length_insertIdx_of_le_length hj v
        have hbs_len : bs.length = (a :: as).length := by
          have h1 := congrArg List.length hbbs
          rw [List.length_insertIdx_of_le_length (by omega) v] at h1
          have h2 : (b :: bs).length = bs.length + 1 := List.length_cons
          omega
        congr 1
        · rw [hfuel_eq bs.length parts.1.length _ (by omega) le_rfl]
        · rw [hfuel_eq bs.length (parts.2.insertIdx j v).length _ (by omega) le_rfl]
      have hrange : (List.finRange ((a :: as).length + 1)).map Fin.val =
          (List.range (parts.1.length + 1)) ++
            (List.range (parts.2.length + 1)).map (fun j => parts.1.length + 1 + j) := by
        rw [map_finRange_val, show (a :: as).length + 1 =
          (parts.1.length + 1) + (parts.2.length + 1) by omega, List.range_add]
      have hmap_eq : ((List.finRange ((a :: as).length + 1)).map fun k =>
            extendedShape ((a :: as).insertIdx k.val v)) =
          ((List.range (parts.1.length + 1)).map fun k =>
            fork (extendedShape (parts.1.insertIdx k v)) (extendedShape parts.2)) ++
          ((List.range (parts.2.length + 1)).map fun j =>
            fork (extendedShape parts.1) (extendedShape (parts.2.insertIdx j v))) := by
        have h1 : ((List.finRange ((a :: as).length + 1)).map fun k =>
            extendedShape ((a :: as).insertIdx k.val v)) =
            ((List.finRange ((a :: as).length + 1)).map Fin.val).map
              (fun k => extendedShape ((a :: as).insertIdx k v)) := by
          rw [List.map_map]; rfl
        rw [h1, hrange, List.map_append, List.map_map]
        congr 1
        · refine List.map_congr_left fun k hk => ?_
          exact hext_ins_L k (Nat.lt_succ_iff.mp (List.mem_range.mp hk))
        · refine List.map_congr_left fun j hj => ?_
          exact hext_ins_R j (Nat.lt_succ_iff.mp (List.mem_range.mp hj))
      change ↑((List.finRange ((a :: as).length + 1)).map fun k =>
          extendedShape ((a :: as).insertIdx k.val v)) = shapeSplits (extendedShape (a :: as))
      rw [hmap_eq, ← Multiset.coe_add, hext_cons, shapeSplits_fork]
      have ihL := ih parts.1.length (by omega) hL_lt rfl
      have ihR := ih parts.2.length (by omega) hR_lt rfl
      rw [← ihL, ← ihR]
      congr 1
      · rw [Multiset.map_coe, List.map_map, ← map_finRange_val, List.map_map]; rfl
      · rw [Multiset.map_coe, List.map_map, ← map_finRange_val, List.map_map]; rfl

/-- Shape of a permutation `π : Equiv.Perm (Fin n)` via `extendedShape`. -/
private def permShape {n : ℕ} (π : Equiv.Perm (Fin n)) : Shape :=
  extendedShape (List.ofFn fun i => (π i).val)

/-- Insert `Fin.last n` at position `k` into a permutation `π'` of `Fin n`. -/
private def permInsert (n : ℕ) (p : Fin (n + 1) × Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' p.1).trans ((Equiv.optionCongr p.2).trans (finSuccEquiv' (Fin.last n)).symm)

private lemma permInsert_self (n : ℕ) (k : Fin (n + 1)) (π' : Equiv.Perm (Fin n)) :
    permInsert n (k, π') k = Fin.last n := by
  simp [permInsert]

private lemma permInsert_succAbove (n : ℕ) (k : Fin (n + 1)) (π' : Equiv.Perm (Fin n))
    (j : Fin n) : permInsert n (k, π') (k.succAbove j) = (π' j).castSucc := by
  simp [permInsert]

private lemma permInsert_bijective (n : ℕ) : Function.Bijective (permInsert n) := by
  refine (Fintype.bijective_iff_injective_and_card (permInsert n)).mpr ⟨?_, ?_⟩
  · rintro ⟨k₁, π₁⟩ ⟨k₂, π₂⟩ h
    have hk : k₁ = k₂ := by
      have h1 : permInsert n (k₁, π₁) k₁ = Fin.last n := permInsert_self n k₁ π₁
      have h2 : permInsert n (k₂, π₂) k₂ = Fin.last n := permInsert_self n k₂ π₂
      rw [h] at h1
      exact (permInsert n (k₂, π₂)).injective (h1.trans h2.symm)
    subst hk
    refine Prod.ext rfl ?_
    ext j
    have h1 := permInsert_succAbove n k₁ π₁ j
    have h2 := permInsert_succAbove n k₁ π₂ j
    rw [h] at h1
    exact congrArg Fin.val (Fin.castSucc_injective n (h1.symm.trans h2))
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- Bijection inserting `Fin.last n` at position `k` into a permutation of `Fin n`. -/
private noncomputable def permInsertEquiv (n : ℕ) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (permInsert n) (permInsert_bijective n)

private lemma permInsertEquiv_list (n : ℕ) (k : Fin (n + 1)) (π' : Equiv.Perm (Fin n)) :
    (List.ofFn fun i => (permInsertEquiv n (k, π') i).val) =
      (List.ofFn fun j => (π' j).val).insertIdx k.val n := by
  have hlen_ins : ((List.ofFn fun j => (π' j).val).insertIdx k.val n).length = n + 1 := by
    rw [List.length_insertIdx_of_le_length
      (by rw [List.length_ofFn]; exact Nat.le_of_lt_succ k.isLt) n, List.length_ofFn]
  refine List.ext_getElem (by rw [List.length_ofFn, hlen_ins]) fun i hi1 hi2 => ?_
  have hi_lt : i < n + 1 := by rwa [List.length_ofFn] at hi1
  simp only [List.getElem_ofFn]
  rcases lt_trichotomy i k.val with hlt | heq | hgt
  · rw [List.getElem_insertIdx_of_lt hlt, List.getElem_ofFn]
    have hsucc : k.succAbove ⟨i, by omega⟩ = ⟨i, hi_lt⟩ := by
      ext; simp [Fin.succAbove, Fin.lt_def, hlt]
    change (permInsert n (k, π') ⟨i, hi_lt⟩).val = (π' ⟨i, by omega⟩).val
    rw [← hsucc, permInsert_succAbove]
    rfl
  · subst heq
    rw [List.getElem_insertIdx_self]
    have heq_fin : (⟨k.val, hi_lt⟩ : Fin (n + 1)) = k := Fin.eta k _
    change (permInsert n (k, π') ⟨k.val, hi_lt⟩).val = n
    rw [heq_fin, permInsert_self]
    rfl
  · rw [List.getElem_insertIdx_of_gt hgt, List.getElem_ofFn]
    have hsucc : k.succAbove ⟨i - 1, by omega⟩ = ⟨i, hi_lt⟩ := by
      ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs with h
      · omega
      · change i - 1 + 1 = i; omega
    change (permInsert n (k, π') ⟨i, hi_lt⟩).val = (π' ⟨i - 1, by omega⟩).val
    rw [← hsucc, permInsert_succAbove]
    rfl

private lemma card_permShape_succ (n : ℕ) (A : Set Shape) [DecidablePred (· ∈ A)] :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) => permShape π ∈ A).card : ENNReal) =
      ∑ π' : Equiv.Perm (Fin n),
        (((shapeSplits (permShape π')).filter (· ∈ A)).card : ENNReal) := by
  classical
  let e := permInsertEquiv n
  have hcard_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) => permShape π ∈ A).card =
      ∑ π' : Equiv.Perm (Fin n),
        (Finset.univ.filter fun k : Fin (n + 1) => permShape (e (k, π')) ∈ A).card := by
    have h1 : (Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) => permShape π ∈ A).card =
        (Finset.univ.filter fun p : Fin (n + 1) × Equiv.Perm (Fin n) =>
          permShape (e p) ∈ A).card := by
      refine Finset.card_bij (fun π _ => e.symm π) (fun π hπ => ?_)
        (fun π₁ _ π₂ _ h => e.symm.injective h) (fun p hp => ⟨e p, ?_, e.symm_apply_apply p⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        simpa [e.apply_symm_apply] using hπ
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun π' _ => ?_
    rw [Finset.card_filter]
  rw [hcard_eq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun π' _ => ?_
  congr 1
  have hv : ∀ x ∈ List.ofFn (fun j => (π' j).val), x < n := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact (π' j).isLt
  have hsp := shapeSplits_extendedShape_insertIdx hv
  have hlen : (List.ofFn fun j => (π' j).val).length = n := List.length_ofFn
  rw [show shapeSplits (permShape π') =
      shapeSplits (extendedShape (List.ofFn fun j => (π' j).val)) from rfl, ← hsp]
  have hfilt : (((List.finRange ((List.ofFn fun j => (π' j).val).length + 1)).map fun k =>
      extendedShape ((List.ofFn fun j => (π' j).val).insertIdx k.val n) : Multiset Shape).filter
      (· ∈ A)).card =
      ((List.finRange (n + 1)).map fun k =>
        extendedShape ((List.ofFn fun j => (π' j).val).insertIdx k.val n)).countP
        (fun s => decide (s ∈ A)) := by
    rw [hlen, Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  rw [hfilt, List.countP_map, List.countP_eq_length_filter]
  have hnodup : (List.finRange (n + 1)).Nodup := List.nodup_finRange (n + 1)
  rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
    List.mem_finRange, Function.comp_apply, decide_eq_true_eq, permShape, e, permInsertEquiv_list]

/-- The Kingman shape law equals the uniform-permutation extended-shape law for every `n`. -/
private lemma randomJoining_eq_permShape (n : ℕ) (A : Set Shape) [DecidablePred (· ∈ A)] :
    randomJoining (n + 1) {h | kingmanShape h ∈ A} =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => permShape π ∈ A).card : ENNReal) /
        (n.factorial : ENNReal) := by
  classical
  induction n generalizing A with
  | zero =>
    have h1 : ∀ h : RankedHistory 1, kingmanShape h = leaf := fun _ => rfl
    have h2 : ∀ π : Equiv.Perm (Fin 0), permShape π = leaf := fun _ => rfl
    by_cases hleaf : leaf ∈ A
    · have hset : {h : RankedHistory 1 | kingmanShape h ∈ A} = Set.univ := by
        ext h; simp [h1, hleaf]
      rw [hset, measure_univ]
      have hfilt : Finset.univ.filter (fun π : Equiv.Perm (Fin 0) => permShape π ∈ A) =
          Finset.univ := by
        ext π; simp [h2, hleaf]
      rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      simp
    · have hset : {h : RankedHistory 1 | kingmanShape h ∈ A} = ∅ := by
        ext h; simp [h1, hleaf]
      rw [hset, measure_empty]
      have hfilt : Finset.univ.filter (fun π : Equiv.Perm (Fin 0) => permShape π ∈ A) = ∅ := by
        ext π; simp [h2, hleaf]
      rw [hfilt]; simp
  | succ n ih =>
    rw [randomJoining_kingmanShape_succ n A]
    let S : Finset Shape :=
      (Finset.univ : Finset (RankedHistory (n + 1))).image kingmanShape ∪
      (Finset.univ : Finset (Equiv.Perm (Fin n))).image permShape
    have hsum_kingman :
        ∑ h' : RankedHistory (n + 1),
          randomJoining (n + 1) {h'} *
            (((shapeSplits (kingmanShape h')).filter (· ∈ A)).card : ENNReal) =
        ∑ t ∈ S, randomJoining (n + 1) {h' | kingmanShape h' = t} *
            (((shapeSplits t).filter (· ∈ A)).card : ENNReal) := by
      have hpart : ∀ t ∈ S,
          randomJoining (n + 1) {h' | kingmanShape h' = t} =
            ∑ h' ∈ Finset.univ.filter (fun h' => kingmanShape h' = t),
              randomJoining (n + 1) {h'} := by
        intro t _
        have hunion : {h' : RankedHistory (n + 1) | kingmanShape h' = t} =
            ⋃ h' ∈ Finset.univ.filter (fun h' : RankedHistory (n + 1) => kingmanShape h' = t),
              {h'} := by ext h'; simp
        rw [hunion, measure_biUnion_finset (fun x _ y _ h => Set.disjoint_singleton.mpr h)
          (fun _ _ => measurableSet_singleton _)]
      have hpart_sum : ∑ t ∈ S, randomJoining (n + 1) {h' | kingmanShape h' = t} *
            (((shapeSplits t).filter (· ∈ A)).card : ENNReal) =
          ∑ t ∈ S, ∑ h' ∈ Finset.univ.filter (fun h' => kingmanShape h' = t),
            randomJoining (n + 1) {h'} *
              (((shapeSplits t).filter (· ∈ A)).card : ENNReal) :=
        Finset.sum_congr rfl fun t ht => by rw [hpart t ht, Finset.sum_mul]
      rw [hpart_sum, Finset.sum_sigma']
      refine Finset.sum_bij (fun h' _ => ⟨kingmanShape h', h'⟩)
        (fun h' _ => by simp [S])
        (fun h₁ _ h₂ _ h => eq_of_heq (Sigma.mk.inj h).2)
        (fun ⟨t, h'⟩ hth' => by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hth'
          exact ⟨h', Finset.mem_univ _, Sigma.ext hth'.2 (heq_of_eq rfl)⟩)
        (fun h' _ => rfl)
    rw [hsum_kingman]
    have hih_sum : ∑ t ∈ S, randomJoining (n + 1) {h' | kingmanShape h' = t} *
          (((shapeSplits t).filter (· ∈ A)).card : ENNReal) =
        ∑ t ∈ S,
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => permShape π = t).card : ENNReal) /
          (n.factorial : ENNReal) *
          (((shapeSplits t).filter (· ∈ A)).card : ENNReal) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 := ih ({t} : Set Shape)
      simpa only [Set.mem_singleton_iff] using congrArg (· * _) h1
    rw [hih_sum]
    rw [card_permShape_succ n A]
    have hsum_perm :
        ∑ π' : Equiv.Perm (Fin n),
          (((shapeSplits (permShape π')).filter (· ∈ A)).card : ENNReal) =
        ∑ t ∈ S,
          ((Finset.univ.filter fun π' : Equiv.Perm (Fin n) => permShape π' = t).card : ENNReal) *
          (((shapeSplits t).filter (· ∈ A)).card : ENNReal) := by
      have hcard_sum : ∀ t ∈ S,
          ((Finset.univ.filter fun π' : Equiv.Perm (Fin n) => permShape π' = t).card : ENNReal) *
            (((shapeSplits t).filter (· ∈ A)).card : ENNReal) =
          ∑ π' ∈ Finset.univ.filter (fun π' : Equiv.Perm (Fin n) => permShape π' = t),
            (((shapeSplits t).filter (· ∈ A)).card : ENNReal) := by
        intro t _; rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_all : ∑ t ∈ S,
            ((Finset.univ.filter fun π' : Equiv.Perm (Fin n) => permShape π' = t).card : ENNReal) *
              (((shapeSplits t).filter (· ∈ A)).card : ENNReal) =
          ∑ t ∈ S, ∑ π' ∈ Finset.univ.filter (fun π' : Equiv.Perm (Fin n) => permShape π' = t),
            (((shapeSplits t).filter (· ∈ A)).card : ENNReal) :=
        Finset.sum_congr rfl fun t ht => hcard_sum t ht
      rw [hcard_all]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun π' _ => ⟨permShape π', π'⟩)
        (fun π' _ => by simp [S])
        (fun π₁ _ π₂ _ h => eq_of_heq (Sigma.mk.inj h).2)
        (fun ⟨t, π'⟩ htπ => by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at htπ
          exact ⟨π', Finset.mem_univ _, Sigma.ext htπ.2 (heq_of_eq rfl)⟩)
        (fun π' _ => rfl)
    rw [hsum_perm, Nat.factorial_succ, Nat.cast_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [ENNReal.div_eq_inv_mul]
    ring

/-- The Weyl chamber of vectors `w : Fin n → ℝ` strictly ordered by `σ`. -/
private def chamber {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {w | StrictMono (w ∘ σ)}

private lemma measurableSet_chamber {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (chamber σ) := by
  have heq : chamber σ = ⋂ (i : Fin n), ⋂ (j : Fin n), ⋂ (_ : i < j), {w | w (σ i) < w (σ j)} := by
    ext w
    simp [chamber, StrictMono]
  rw [heq]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))

private lemma chamber_pairwiseDisjoint (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Equiv.Perm (Fin n))) chamber := by
  intro σ₁ _ σ₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro w hw1 hw2
  apply hne
  have hsm : StrictMono (σ₂⁻¹ * σ₁) := fun a b hab => by
    have hlt : w (σ₁ a) < w (σ₁ b) := hw1 hab
    have hlt' : (w ∘ σ₂) ((σ₂⁻¹ * σ₁) a) < (w ∘ σ₂) ((σ₂⁻¹ * σ₁) b) := by
      simpa [Equiv.Perm.mul_apply] using hlt
    exact hw2.lt_iff_lt.mp hlt'
  have hge : ∀ j : Fin n, j.val ≤ ((σ₂⁻¹ * σ₁) j).val := by
    cases n with
    | zero => intro j; exact j.elim0
    | succ m =>
      intro j
      induction j using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hlt : ((σ₂⁻¹ * σ₁) j.castSucc).val < ((σ₂⁻¹ * σ₁) j.succ).val :=
          hsm (Fin.castSucc_lt_succ)
        simp only [Fin.val_castSucc, Fin.val_succ] at ih hlt ⊢
        omega
  have hsum : ∑ j : Fin n, ((σ₂⁻¹ * σ₁) j).val = ∑ j : Fin n, j.val :=
    Equiv.sum_comp (σ₂⁻¹ * σ₁) Fin.val
  have hid : ∀ j : Fin n, (σ₂⁻¹ * σ₁) j = j := fun j =>
    Fin.ext ((Finset.sum_eq_sum_iff_of_le (fun k _ => hge k)).mp hsum.symm j
      (Finset.mem_univ j)).symm
  ext i
  have h := congrArg σ₂ (hid i)
  have h' : σ₁ i = σ₂ i := by simpa [Equiv.Perm.mul_apply] using h
  exact congrArg Fin.val h'

private lemma iUnion_chamber_eq_injective (n : ℕ) :
    (⋃ σ : Equiv.Perm (Fin n), chamber σ) = {w : Fin n → ℝ | Function.Injective w} := by
  ext w
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, chamber]
  constructor
  · rintro ⟨σ, hσ⟩ x y hxy
    have := hσ.injective (show (w ∘ σ) (σ⁻¹ x) = (w ∘ σ) (σ⁻¹ y) by simpa using hxy)
    exact σ.symm.injective this
  · intro hinj
    refine ⟨Tuple.sort w, fun i j hij => ?_⟩
    exact lt_of_le_of_ne (Tuple.monotone_sort w hij.le)
      (fun h => hij.ne ((Tuple.sort w).injective (hinj h)))

private lemma pi_measure_eq_zero_of_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n => μ) {w : Fin n → ℝ | w i = w j} = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let S : Set (ℝ × (Fin n → ℝ)) := {p | p.1 = p.2 j'}
    have hS_meas : MeasurableSet S :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
    have hpre : {w : Fin (n + 1) → ℝ | w i = w (i.succAbove j')} = e ⁻¹' S := by
      ext w
      simp [e, S, Fin.removeNth]
    rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet]
    rw [Measure.prod_apply_symm hS_meas]
    have hsec : ∀ y : Fin n → ℝ, μ ((fun x => (x, y)) ⁻¹' S) = 0 := by
      intro y
      have hpre_y : (fun x => (x, y)) ⁻¹' S = {y j'} := by ext x; simp [S]
      rw [hpre_y]
      by_contra hne
      obtain ⟨t, ht_sub, _, ht_pos, ht_lt⟩ :=
        NoAtoms.exists_measurable_subset_lt (measurableSet_singleton (y j'))
          (pos_iff_ne_zero.mpr hne)
      rcases Set.subset_singleton_iff_eq.mp ht_sub with rfl | rfl
      · simp at ht_pos
      · exact ht_lt.ne rfl
    simp_rw [hsec]
    simp

private lemma pi_measure_chamber (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Measure.pi fun _ : Fin n => μ) (chamber σ) = (n.factorial : ENNReal)⁻¹ := by
  let P := Measure.pi fun _ : Fin n => μ
  have hsame : ∀ τ : Equiv.Perm (Fin n), P (chamber τ) = P (chamber 1) := by
    intro τ
    have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => μ) τ⁻¹
    have hpre : chamber τ =
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) τ⁻¹) ⁻¹' chamber 1 := by
      ext w
      have heq : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) τ⁻¹) w = w ∘ τ := by
        funext i
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.Perm.inv_def]
      simp only [Set.mem_preimage, heq, chamber, Equiv.Perm.coe_one, Function.comp_id,
        Set.mem_ofPred_eq]
    rw [hpre, hmp.measure_preimage (measurableSet_chamber 1).nullMeasurableSet]
  have hcompl : P ({w : Fin n → ℝ | Function.Injective w}ᶜ) = 0 := by
    have hsub : {w : Fin n → ℝ | Function.Injective w}ᶜ ⊆
        ⋃ (i : Fin n), ⋃ (j : Fin n), ⋃ (_ : i ≠ j), {w | w i = w j} := by
      intro w hw
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Function.Injective, not_forall] at hw
      obtain ⟨i, j, hwi, hne⟩ := hw
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hne, hwi⟩⟩⟩
    refine measure_mono_null hsub ?_
    exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun hij => pi_measure_eq_zero_of_eq μ hij
  have hunion : P (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), chamber τ) = 1 := by
    have heq : (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), chamber τ) =
        {w : Fin n → ℝ | Function.Injective w} := by
      rw [← iUnion_chamber_eq_injective]; simp
    rw [heq]
    have hmeas : MeasurableSet {w : Fin n → ℝ | Function.Injective w} := by
      rw [← iUnion_chamber_eq_injective]
      exact MeasurableSet.iUnion measurableSet_chamber
    have h1 := measure_add_measure_compl (μ := P) hmeas
    rw [hcompl, add_zero, measure_univ] at h1
    exact h1
  have hsum : ∑ τ : Equiv.Perm (Fin n), P (chamber τ) = 1 := by
    rw [← measure_biUnion_finset
      (fun τ₁ _ τ₂ _ h => chamber_pairwiseDisjoint n (Set.mem_univ _) (Set.mem_univ _) h)
      (fun τ _ => measurableSet_chamber τ), hunion]
  simp_rw [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [hsame σ]
  have hfac_ne : (n.factorial : ENNReal) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  calc P (chamber 1) = (n.factorial : ENNReal)⁻¹ * ((n.factorial : ENNReal) * P (chamber 1)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfac_ne (ENNReal.natCast_ne_top _), one_mul]
    _ = (n.factorial : ENNReal)⁻¹ := by rw [hsum, mul_one]

/-- **Finite shape law** (Kovchegov and Zaliapin, Theorem 21). For Kingman's tree on
`n + 1` leaves and an extended white noise with `n` independent, identically distributed,
atomless valley heights, every event of unordered, unlabelled shapes has the same probability.
For `n = 0` both shapes are a single leaf. At positive `n` extend the sample by peaks above
adjacent minima as in Example 15; only the order of the minima matters. In particular (183),
pruning the Kingman shape once has the law of the ordinary sample's level-set tree. -/
theorem kingman_whiteNoise_shape_law (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (n : ℕ) : SameShapeLaw μ n := by
  classical
  intro A
  rw [randomJoining_eq_permShape n A]
  let P := Measure.pi fun _ : Fin n => μ
  have hconst : ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ), w ∈ chamber σ →
      extendedShape (List.ofFn w) = permShape σ⁻¹ := by
    intro σ w hw
    have hlist : List.ofFn w = (List.ofFn fun i : Fin n => σ⁻¹ i).map (w ∘ σ) := by
      rw [List.map_ofFn]
      congr 1; funext i; simp [Function.comp_def]
    rw [hlist, extendedShape_map hw]
    have hval : (List.ofFn fun i : Fin n => (σ⁻¹ i).val) =
        (List.ofFn fun i : Fin n => σ⁻¹ i).map Fin.val := by
      rw [List.map_ofFn]; rfl
    unfold permShape
    rw [hval, extendedShape_map Fin.val_strictMono]
  have hcompl : P ({w : Fin n → ℝ | Function.Injective w}ᶜ) = 0 := by
    have hsub : {w : Fin n → ℝ | Function.Injective w}ᶜ ⊆
        ⋃ (i : Fin n), ⋃ (j : Fin n), ⋃ (_ : i ≠ j), {w | w i = w j} := by
      intro w hw
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Function.Injective, not_forall] at hw
      obtain ⟨i, j, hwi, hne⟩ := hw
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hne, hwi⟩⟩⟩
    refine measure_mono_null hsub ?_
    exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun hij => pi_measure_eq_zero_of_eq μ hij
  have heq_ae : P {w | extendedShape (List.ofFn w) ∈ A} =
      P ({w | extendedShape (List.ofFn w) ∈ A} ∩ ⋃ σ : Equiv.Perm (Fin n), chamber σ) := by
    let E := {w : Fin n → ℝ | extendedShape (List.ofFn w) ∈ A}
    let U := ⋃ σ : Equiv.Perm (Fin n), chamber σ
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion measurableSet_chamber
    have h1 := measure_inter_add_sdiff (μ := P) E hU_meas
    have hdiff0 : P (E \ U) = 0 := by
      refine measure_mono_null (t := Uᶜ) (fun w hw => hw.2) ?_
      simpa [U, iUnion_chamber_eq_injective] using hcompl
    rw [hdiff0, add_zero] at h1
    exact h1.symm
  rw [heq_ae]
  have hinter_eq : ({w : Fin n → ℝ | extendedShape (List.ofFn w) ∈ A} ∩
      ⋃ σ : Equiv.Perm (Fin n), chamber σ) =
      ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        ({w : Fin n → ℝ | extendedShape (List.ofFn w) ∈ A} ∩ chamber σ) := by
    ext w; simp
  rw [hinter_eq]
  have hpiece : ∀ σ : Equiv.Perm (Fin n),
      {w | extendedShape (List.ofFn w) ∈ A} ∩ chamber σ =
        if permShape σ⁻¹ ∈ A then chamber σ else ∅ := by
    intro σ
    ext w
    by_cases hmem : permShape σ⁻¹ ∈ A
    · rw [ite_eq_left_iff.mpr (fun h => (h hmem).elim)]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro hw; rw [hconst σ w hw]; exact hmem
    · rw [ite_eq_right_iff.mpr (fun h => (hmem h).elim)]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h1 hw; rw [hconst σ w hw] at h1; exact hmem h1
  have hmeas_piece : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      MeasurableSet ({w | extendedShape (List.ofFn w) ∈ A} ∩ chamber σ) := by
    intro σ _; rw [hpiece σ]; split_ifs
    · exact measurableSet_chamber σ
    · exact MeasurableSet.empty
  rw [measure_biUnion_finset
    (fun σ₁ _ σ₂ _ h =>
      (chamber_pairwiseDisjoint n (Set.mem_univ _) (Set.mem_univ _) h).mono
        Set.inter_subset_right Set.inter_subset_right)
    hmeas_piece]
  simp_rw [hpiece]
  have hsum : ∑ σ : Equiv.Perm (Fin n), P (if permShape σ⁻¹ ∈ A then chamber σ else ∅) =
      ∑ σ : Equiv.Perm (Fin n), if permShape σ⁻¹ ∈ A then (n.factorial : ENNReal)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp [P, pi_measure_chamber]
  rw [hsum]
  have hinv : ∑ σ : Equiv.Perm (Fin n),
        (if permShape σ⁻¹ ∈ A then (n.factorial : ENNReal)⁻¹ else 0) =
      ∑ π : Equiv.Perm (Fin n),
        (if permShape π ∈ A then (n.factorial : ENNReal)⁻¹ else 0) :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
      (fun π => if permShape π ∈ A then (n.factorial : ENNReal)⁻¹ else 0)
  rw [hinv, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.div_eq_inv_mul, mul_comm]

end FiniteShapeLaw

section HydrodynamicConcentration

open MathlibExt.Combinatorics.Horton MathlibExt.Biology.Phylogenetics.TreeCount

/-! ### Part 3A: Horton-Strahler order and exact branch-count identity -/

/-- Horton-Strahler order of a planar binary tree drawing. -/
private def hortonOrderDrawing : PlaneTree Unit → ℕ
  | .leaf _ => 1
  | .node l r =>
      let a := hortonOrderDrawing l
      let b := hortonOrderDrawing r
      if a = b then a + 1 else max a b

private lemma hortonOrderDrawing_swap {s t : PlaneTree Unit} (h : PlaneTree.Swap s t) :
    hortonOrderDrawing s = hortonOrderDrawing t := by
  induction h with
  | root l r =>
    simp only [hortonOrderDrawing]
    by_cases heq : hortonOrderDrawing l = hortonOrderDrawing r
    · rw [heq]
    · have hne : hortonOrderDrawing r ≠ hortonOrderDrawing l := Ne.symm heq
      simp [heq, hne, max_comm]
  | left r h ih => simp only [hortonOrderDrawing, ih]
  | right l h ih => simp only [hortonOrderDrawing, ih]

/-- Horton-Strahler order of an unordered binary tree shape. -/
private def hortonOrder : Shape → ℕ :=
  Quot.lift hortonOrderDrawing (fun _ _ => hortonOrderDrawing_swap)

@[simp] private lemma hortonOrder_leaf : hortonOrder leaf = 1 := rfl

private lemma hortonOrder_fork (s t : Shape) :
    hortonOrder (fork s t) =
      if hortonOrder s = hortonOrder t then hortonOrder s + 1
      else max (hortonOrder s) (hortonOrder t) := by
  induction s using Quot.ind with | _ l =>
    induction t using Quot.ind with | _ r => rfl

private lemma one_le_hortonOrder (s : Shape) : 1 ≤ hortonOrder s := by
  induction s using Quot.ind with | _ t =>
    induction t with
    | leaf _ => exact le_rfl
    | node l r ihl ihr =>
      change 1 ≤ if hortonOrderDrawing l = hortonOrderDrawing r
        then hortonOrderDrawing l + 1 else max (hortonOrderDrawing l) (hortonOrderDrawing r)
      split_ifs <;> omega

private lemma prune_hortonOrder (s : Shape) :
    (prune (some s) = none ↔ hortonOrder s = 1) ∧
    (∀ s', prune (some s) = some s' → hortonOrder s' = hortonOrder s - 1) := by
  induction s using Quot.ind with | _ t =>
    induction t with
    | leaf _ =>
      change (prune (some leaf) = none ↔ hortonOrder leaf = 1) ∧
        (∀ s', prune (some leaf) = some s' → hortonOrder s' = hortonOrder leaf - 1)
      exact ⟨by simp [prune_leaf, hortonOrder_leaf], fun _ h => by simp [prune_leaf] at h⟩
    | node l r ihl ihr =>
      change (prune (some (fork (shape l) (shape r))) = none ↔
          hortonOrder (fork (shape l) (shape r)) = 1) ∧
        (∀ s', prune (some (fork (shape l) (shape r))) = some s' →
          hortonOrder s' = hortonOrder (fork (shape l) (shape r)) - 1)
      have hl1 : 1 ≤ hortonOrder (shape l) := one_le_hortonOrder (shape l)
      have hr1 : 1 ≤ hortonOrder (shape r) := one_le_hortonOrder (shape r)
      have hge2 : 2 ≤ hortonOrder (fork (shape l) (shape r)) := by
        rw [hortonOrder_fork]; split_ifs <;> omega
      rw [prune_fork]
      refine ⟨⟨fun h => by simp at h, fun h => by omega⟩, fun s' hs' => ?_⟩
      injection hs' with hs'
      subst hs'
      cases hpl : prune (some (shape l)) with
      | none =>
        have hol : hortonOrder (shape l) = 1 := ihl.1.mp hpl
        cases hpr : prune (some (shape r)) with
        | none =>
          have hor : hortonOrder (shape r) = 1 := ihr.1.mp hpr
          simp [suppress, hortonOrder_fork, hol, hor]
        | some r' =>
          have hor' : hortonOrder r' = hortonOrder (shape r) - 1 := ihr.2 r' hpr
          have hor_ne : hortonOrder (shape r) ≠ 1 := fun h => by
            have hnone : prune (some (shape r)) = none := ihr.1.mpr h
            rw [hnone] at hpr; cases hpr
          simp only [suppress, hortonOrder_fork, hol, hor']
          split_ifs <;> omega
      | some l' =>
        have hol' : hortonOrder l' = hortonOrder (shape l) - 1 := ihl.2 l' hpl
        have hol_ne : hortonOrder (shape l) ≠ 1 := fun h => by
          have hnone : prune (some (shape l)) = none := ihl.1.mpr h
          rw [hnone] at hpl; cases hpl
        cases hpr : prune (some (shape r)) with
        | none =>
          have hor : hortonOrder (shape r) = 1 := ihr.1.mp hpr
          simp only [suppress, hortonOrder_fork, hor, hol']
          split_ifs <;> omega
        | some r' =>
          have hor' : hortonOrder r' = hortonOrder (shape r) - 1 := ihr.2 r' hpr
          have hor_ne : hortonOrder (shape r) ≠ 1 := fun h => by
            have hnone : prune (some (shape r)) = none := ihr.1.mpr h
            rw [hnone] at hpr; cases hpr
          simp only [suppress, hortonOrder_fork, hol', hor']
          split_ifs <;> omega

/-- Number of internal forks in a drawing whose two children both have Horton order $\ge j$. -/
private def geOrderMergesDrawing (j : ℕ) : PlaneTree Unit → ℕ
  | .leaf _ => 0
  | .node l r =>
      geOrderMergesDrawing j l + geOrderMergesDrawing j r +
        if j ≤ hortonOrderDrawing l ∧ j ≤ hortonOrderDrawing r then 1 else 0

private lemma geOrderMergesDrawing_swap (j : ℕ) {s t : PlaneTree Unit} (h : PlaneTree.Swap s t) :
    geOrderMergesDrawing j s = geOrderMergesDrawing j t := by
  induction h with
  | root l r =>
    simp only [geOrderMergesDrawing, add_comm (geOrderMergesDrawing j l), and_comm]
  | left r h ih =>
    simp only [geOrderMergesDrawing, ih, hortonOrderDrawing_swap h]
  | right l h ih =>
    simp only [geOrderMergesDrawing, ih, hortonOrderDrawing_swap h]

/-- Number of internal forks in an unordered shape whose two children both have order $\ge j$. -/
private def geOrderMerges (j : ℕ) : Shape → ℕ :=
  Quot.lift (geOrderMergesDrawing j) (fun _ _ => geOrderMergesDrawing_swap j)

@[simp] private lemma geOrderMerges_leaf (j : ℕ) : geOrderMerges j leaf = 0 := rfl

private lemma geOrderMerges_fork (j : ℕ) (s t : Shape) :
    geOrderMerges j (fork s t) =
      geOrderMerges j s + geOrderMerges j t +
        if j ≤ hortonOrder s ∧ j ≤ hortonOrder t then 1 else 0 := by
  induction s using Quot.ind with | _ l =>
    induction t using Quot.ind with | _ r => rfl

private lemma geOrderMerges_one (s : Shape) : leafCount s = geOrderMerges 1 s + 1 := by
  induction s using Quot.ind with | _ t =>
    induction t with
    | leaf _ => rfl
    | node l r ihl ihr =>
      change leafCount (fork (shape l) (shape r)) = geOrderMerges 1 (fork (shape l) (shape r)) + 1
      rw [leafCount_fork, geOrderMerges_fork]
      have hl := one_le_hortonOrder (shape l)
      have hr := one_le_hortonOrder (shape r)
      have ihl' : leafCount (shape l) = geOrderMerges 1 (shape l) + 1 := ihl
      have ihr' : leafCount (shape r) = geOrderMerges 1 (shape r) + 1 := ihr
      simp [hl, hr]
      omega

private lemma geOrderMerges_prune (j : ℕ) (hj : 1 ≤ j) (s : Shape) :
    (prune (some s)).elim 0 (geOrderMerges j) = geOrderMerges (j + 1) s := by
  induction s using Quot.ind with | _ t =>
    induction t with
    | leaf _ => rfl
    | node l r ihl ihr =>
      change (prune (some (fork (shape l) (shape r)))).elim 0 (geOrderMerges j) =
        geOrderMerges (j + 1) (fork (shape l) (shape r))
      rw [prune_fork, geOrderMerges_fork]
      have ihl' : (prune (some (shape l))).elim 0 (geOrderMerges j) =
          geOrderMerges (j + 1) (shape l) := ihl
      have ihr' : (prune (some (shape r))).elim 0 (geOrderMerges j) =
          geOrderMerges (j + 1) (shape r) := ihr
      cases hpl : prune (some (shape l)) with
      | none =>
        have hol : hortonOrder (shape l) = 1 := (prune_hortonOrder (shape l)).1.mp hpl
        rw [hpl] at ihl'
        simp only [Option.elim_none] at ihl'
        cases hpr : prune (some (shape r)) with
        | none =>
          rw [hpr] at ihr'
          simp only [Option.elim_none] at ihr'
          simp only [Option.elim_some, suppress, geOrderMerges_leaf, ← ihl', ← ihr']
          split_ifs <;> omega
        | some r' =>
          rw [hpr] at ihr'
          simp only [Option.elim_some] at ihr'
          simp only [Option.elim_some, suppress, ← ihl', ← ihr']
          split_ifs <;> omega
      | some l' =>
        have hol' : hortonOrder l' = hortonOrder (shape l) - 1 :=
          (prune_hortonOrder (shape l)).2 l' hpl
        rw [hpl] at ihl'
        simp only [Option.elim_some] at ihl'
        cases hpr : prune (some (shape r)) with
        | none =>
          have hor : hortonOrder (shape r) = 1 := (prune_hortonOrder (shape r)).1.mp hpr
          rw [hpr] at ihr'
          simp only [Option.elim_none] at ihr'
          simp only [Option.elim_some, suppress, ← ihl', ← ihr']
          split_ifs <;> omega
        | some r' =>
          have hor' : hortonOrder r' = hortonOrder (shape r) - 1 :=
            (prune_hortonOrder (shape r)).2 r' hpr
          rw [hpr] at ihr'
          simp only [Option.elim_some] at ihr'
          simp only [Option.elim_some, suppress, geOrderMerges_fork, ihl', ihr']
          have hiff : (j ≤ hortonOrder l' ∧ j ≤ hortonOrder r') ↔
              (j + 1 ≤ hortonOrder (shape l) ∧ j + 1 ≤ hortonOrder (shape r)) := by omega
          simp [hiff]

/-- Exact deterministic identity: for every $j \ge 1$ and every shape $s$, the number of
order-$j$ branches equals the number of merges of two order-$\ge j$ subtrees plus the indicator
that the root has order $\ge j$. -/
private lemma branchCount_eq_geOrderMerges (j : ℕ) (hj : 1 ≤ j) (s : Shape) :
    branchCount (some s) j = geOrderMerges j s + if j ≤ hortonOrder s then 1 else 0 := by
  induction j, hj using Nat.le_induction generalizing s with
  | base =>
    simp only [branchCount_one, one_le_hortonOrder, ite_true]
    exact geOrderMerges_one s
  | succ j hj ih =>
    have hshift : branchCount (some s) (j + 1) = branchCount (prune (some s)) j := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
      have := (branchCount_prune (some s) k).symm
      rwa [show k + 2 = k + 1 + 1 from rfl] at this
    rw [hshift]
    cases hps : prune (some s) with
    | none =>
      have hos : hortonOrder s = 1 := (prune_hortonOrder s).1.mp hps
      have hmg : geOrderMerges (j + 1) s = 0 := by
        rw [← geOrderMerges_prune j hj s, hps]; rfl
      have hbc : branchCount none j = 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
        have hiter : prune^[k] none = none := by
          clear hj hshift hps hos hmg ih
          induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply', ihk]; rfl
        simp [branchCount, hiter]
      rw [hbc, hmg]
      have hnot : ¬j + 1 ≤ hortonOrder s := by omega
      simp [hnot]
    | some s' =>
      have hos' : hortonOrder s' = hortonOrder s - 1 := (prune_hortonOrder s).2 s' hps
      have hmg : geOrderMerges (j + 1) s = geOrderMerges j s' := by
        rw [← geOrderMerges_prune j hj s, hps]; rfl
      rw [ih s', hmg]
      have hiff : j ≤ hortonOrder s' ↔ j + 1 ≤ hortonOrder s := by omega
      simp [hiff]

/-! ### Part 3B: Step-by-step coalescent forest state -/

/-- The forest of `n - t + 1` live lineages after `t` merges of `h : RankedHistory (n + 1)`. -/
private def forestAt {n : ℕ} (h : RankedHistory (n + 1)) :
    (t : ℕ) → (ht : t ≤ n) → (Fin (n - t + 1) → Shape)
  | 0, _ => fun _ => leaf
  | t + 1, ht =>
      have h1 : n - t + 1 = (n - (t + 1) + 1) + 1 := by omega
      have h2 : n + 1 - t = (n - (t + 1) + 1) + 1 := by omega
      mergePair (cast (congrArg LineagePair h2) (h ⟨t, by omega⟩))
        (cast (congrArg (fun m => Fin m → Shape) h1) (forestAt h t (by omega)))

private lemma forestAt_depends_only_prefix {n : ℕ} (t : ℕ) (ht : t ≤ n)
    {h₁ h₂ : RankedHistory (n + 1)}
    (hpre : ∀ s : Fin n, s.val < t → h₁ s = h₂ s) :
    forestAt h₁ t ht = forestAt h₂ t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold forestAt
    have hstep : h₁ ⟨t, by omega⟩ = h₂ ⟨t, by omega⟩ := hpre ⟨t, by omega⟩ (by simp)
    have hprev := ih (by omega) (fun s hs => hpre s (by omega))
    rw [hstep, hprev]

/-- Step-by-step forest from an arbitrary initial forest `f : Fin (n + 1) → Shape`. -/
private def forestFrom {n : ℕ} (h : RankedHistory (n + 1)) (f : Fin (n + 1) → Shape) :
    (t : ℕ) → (ht : t ≤ n) → (Fin (n - t + 1) → Shape)
  | 0, _ => f
  | t + 1, ht =>
      have h1 : n - t + 1 = (n - (t + 1) + 1) + 1 := by omega
      have h2 : n + 1 - t = (n - (t + 1) + 1) + 1 := by omega
      mergePair (cast (congrArg LineagePair h2) (h ⟨t, by omega⟩))
        (cast (congrArg (fun m => Fin m → Shape) h1) (forestFrom h f t (by omega)))

private lemma forestAt_eq_forestFrom {n : ℕ} (h : RankedHistory (n + 1)) (t : ℕ) (ht : t ≤ n) :
    forestAt h t ht = forestFrom h (fun _ => leaf) t ht := by
  induction t with
  | zero => rfl
  | succ t ih => unfold forestAt forestFrom; rw [ih (by omega)]

private lemma joinHistory_eq_forestFrom :
    ∀ (m : ℕ) (h : RankedHistory (m + 1)) (f : Fin (m + 1) → Shape),
      joinHistory m h f = forestFrom h f m le_rfl ⟨0, by omega⟩ := by
  intro m
  induction m with
  | zero => intro h f; rfl
  | succ m ih =>
    intro h f
    let p := h ⟨0, by omega⟩
    let h' : RankedHistory (m + 1) :=
      fun i => cast (congrArg LineagePair (by simp [Fin.val_succ])) (h i.succ)
    have hjoin : joinHistory (m + 1) h f = joinHistory m h' (mergePair p f) := by
      conv_lhs => unfold joinHistory
      congr 1
    rw [hjoin, ih h' (mergePair p f)]
    have hshift : ∀ (t : ℕ) (ht : t ≤ m),
        forestFrom h' (mergePair p f) t ht =
          cast (congrArg (fun k => Fin k → Shape) (by omega))
            (forestFrom h f (t + 1) (by omega)) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [forestFrom, cast_eq]
        rfl
      | succ t iht =>
        intro ht
        unfold forestFrom
        have hprev := iht (by omega)
        have hpair :
            cast (congrArg LineagePair (by omega : m + 1 - t = (m - (t + 1) + 1) + 1))
              (h' ⟨t, by omega⟩) =
            cast (congrArg LineagePair (by omega : m + 1 + 1 - (t + 1) = (m - (t + 1) + 1) + 1))
              (h ⟨t + 1, by omega⟩) := by
          dsimp only [h']
          rw [cast_cast]
          rfl
        have hcast :
            cast (congrArg (fun k => Fin k → Shape) (by omega : m - t + 1 = (m - (t + 1) + 1) + 1))
              (forestFrom h' (mergePair p f) t (by omega)) =
            cast (congrArg (fun k => Fin k → Shape)
              (by omega : m + 1 - (t + 1) + 1 = (m - (t + 1) + 1) + 1))
              (forestFrom h f (t + 1) (by omega)) := by
          rw [hprev, cast_cast]
        change mergePair (cast (congrArg LineagePair (by omega : m + 1 - t = (m - (t + 1) + 1) + 1))
              (h' ⟨t, by omega⟩))
            (cast (congrArg (fun k => Fin k → Shape) (by omega : m - t + 1 = (m - (t + 1) + 1) + 1))
              (forestFrom h' (mergePair p f) t (by omega))) = _
        rw [hpair, hcast]
        have hcast_id : ∀ (a b : ℕ) (hab : a = b) (g : Fin a → Shape),
            g = cast (congrArg (fun k => Fin k → Shape) hab.symm)
              (cast (congrArg (fun k => Fin k → Shape) hab) g) := by
          intro a b hab g; subst hab; rfl
        have hmerge_cast : ∀ (a b : ℕ) (hab : a = b) (p1 : LineagePair (a + 1))
            (g1 : Fin (a + 1) → Shape),
            mergePair p1 g1 = cast (congrArg (fun k => Fin k → Shape) hab.symm)
              (mergePair (cast (congrArg LineagePair (congrArg (· + 1) hab)) p1)
                (cast (congrArg (fun k => Fin k → Shape) (congrArg (· + 1) hab)) g1)) := by
          intro a b hab p1 g1; subst hab; rfl
        have := hmerge_cast (m - (t + 1) + 1) (m + 1 - (t + 1 + 1) + 1) (by omega)
          (cast (congrArg LineagePair (by omega : m + 1 + 1 - (t + 1) = (m - (t + 1) + 1) + 1))
            (h ⟨t + 1, by omega⟩))
          (cast (congrArg (fun k => Fin k → Shape)
            (by omega : m + 1 - (t + 1) + 1 = (m - (t + 1) + 1) + 1))
            (forestFrom h f (t + 1) (by omega)))
        simpa only [cast_cast] using this
    have hcast0 : ∀ (a b : ℕ) (hab : a = b) (g : Fin a → Shape) (ha : 0 < a) (hb : 0 < b),
        cast (congrArg (fun k => Fin k → Shape) hab) g ⟨0, hb⟩ = g ⟨0, ha⟩ := by
      intro a b hab g ha hb; subst hab; rfl
    rw [hshift m le_rfl]
    exact hcast0 _ _ (by omega) _ (by omega) (by omega)

private lemma kingmanShape_eq_forestAt {n : ℕ} (h : RankedHistory (n + 1)) :
    kingmanShape h = forestAt h n le_rfl ⟨0, by omega⟩ := by
  rw [kingmanShape, joinHistory_eq_forestFrom, forestAt_eq_forestFrom]

/-- Indicator (as `ℕ`) that both merged lineages at step `t` have Horton order `≥ j`. -/
private def mergeBothGe {n : ℕ} (j : ℕ) (h : RankedHistory (n + 1)) (t : Fin n) : ℕ :=
  let p : LineagePair (n - t.val + 1) := cast (congrArg LineagePair (by omega)) (h t)
  let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
  let a := p.val.min' ne
  let b := p.val.max' ne
  let f := forestAt h t.val (Nat.le_of_lt t.isLt)
  if j ≤ hortonOrder (f a) ∧ j ≤ hortonOrder (f b) then 1 else 0

/-- Number of live lineages with Horton order `≥ j` after `t` merges. -/
private def countGe {n : ℕ} (j : ℕ) (h : RankedHistory (n + 1)) (t : ℕ) (ht : t ≤ n) : ℕ :=
  (Finset.univ.filter fun i : Fin (n - t + 1) => j ≤ hortonOrder (forestAt h t ht i)).card

private lemma sum_geOrderMerges_mergePair {m : ℕ} (j : ℕ) (p : LineagePair (m + 1))
    (f : Fin (m + 1) → Shape) :
    ∑ i : Fin m, geOrderMerges j (mergePair p f i) =
      (∑ i : Fin (m + 1), geOrderMerges j (f i)) +
        let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
        if j ≤ hortonOrder (f (p.val.min' ne)) ∧ j ≤ hortonOrder (f (p.val.max' ne))
        then 1 else 0 := by
  let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
  let a := p.val.min' ne
  let b := p.val.max' ne
  have hab : a < b := p.val.min'_lt_max'_of_card (by simp [p.property])
  obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hab.ne
  rw [Fin.sum_univ_succAbove (fun i => geOrderMerges j (f i)) b]
  have hsplit : ∑ i : Fin m, geOrderMerges j (mergePair p f i) =
      geOrderMerges j (mergePair p f u) +
        ∑ i ∈ Finset.univ.erase u, geOrderMerges j (mergePair p f i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
  have hsplit2 : ∑ i : Fin m, geOrderMerges j (f (b.succAbove i)) =
      geOrderMerges j (f (b.succAbove u)) +
        ∑ i ∈ Finset.univ.erase u, geOrderMerges j (f (b.succAbove i)) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
  rw [hsplit, hsplit2, hu]
  have hmu : mergePair p f u = fork (f a) (f b) := by simp [mergePair, a, b, hu]
  have hrest : ∑ i ∈ Finset.univ.erase u, geOrderMerges j (mergePair p f i) =
      ∑ i ∈ Finset.univ.erase u, geOrderMerges j (f (b.succAbove i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiu : i ≠ u := (Finset.mem_erase.mp hi).1
    have hia : b.succAbove i ≠ a := fun h =>
      hiu (Fin.succAbove_right_injective (h.trans hu.symm))
    simp [mergePair, a, b, hia]
  rw [hmu, geOrderMerges_fork, hrest]
  dsimp only [a, b, ne]
  omega

private lemma geOrderMerges_kingmanShape {n : ℕ} (j : ℕ) (h : RankedHistory (n + 1)) :
    geOrderMerges j (kingmanShape h) = ∑ t : Fin n, mergeBothGe j h t := by
  have hstep : ∀ (t : ℕ) (ht : t ≤ n),
      ∑ i : Fin (n - t + 1), geOrderMerges j (forestAt h t ht i) =
        ∑ s ∈ Finset.univ.filter (fun s : Fin n => s.val < t), mergeBothGe j h s := by
    intro t
    induction t with
    | zero => intro _; simp [forestAt]
    | succ t ih =>
      intro ht
      have hsum_cast : ∀ (a b : ℕ) (hab : a = b) (g : Fin a → Shape),
          ∑ i : Fin b, geOrderMerges j (cast (congrArg (fun k => Fin k → Shape) hab) g i) =
            ∑ i : Fin a, geOrderMerges j (g i) := by
        intro a b hab g; subst hab; rfl
      have h1 : ∑ i : Fin (n - (t + 1) + 1), geOrderMerges j (forestAt h (t + 1) ht i) =
          (∑ i : Fin (n - t + 1), geOrderMerges j (forestAt h t (by omega) i)) +
            mergeBothGe j h ⟨t, by omega⟩ := by
        conv_lhs => unfold forestAt
        rw [sum_geOrderMerges_mergePair]
        congr 1
        · exact hsum_cast _ _ (by omega) _
        · dsimp only [mergeBothGe]
          have hdim : n - t + 1 = (n - (t + 1) + 1) + 1 := by omega
          have hcast_eq : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (p : LineagePair k₁)
              (f : Fin k₁ → Shape),
              (let ne := Finset.card_pos.mp (show 0 < (cast (congrArg LineagePair hk) p).val.card
                by simp [(cast (congrArg LineagePair hk) p).property])
              if j ≤ hortonOrder (cast (congrArg (fun m => Fin m → Shape) hk) f
                  ((cast (congrArg LineagePair hk) p).val.min' ne)) ∧
                j ≤ hortonOrder (cast (congrArg (fun m => Fin m → Shape) hk) f
                  ((cast (congrArg LineagePair hk) p).val.max' ne))
              then 1 else 0) =
              (let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
              if j ≤ hortonOrder (f (p.val.min' ne)) ∧ j ≤ hortonOrder (f (p.val.max' ne))
              then 1 else 0) := by
            intro k₁ k₂ hk p f; subst hk; rfl
          have hcast_p : cast (congrArg LineagePair (by omega : n + 1 - t = (n - (t + 1) + 1) + 1))
              (h ⟨t, by omega⟩) =
            cast (congrArg LineagePair hdim)
              (cast (congrArg LineagePair (by omega : n + 1 - t = n - t + 1))
                (h ⟨t, by omega⟩)) := by
            rw [cast_cast]
          rw [hcast_p]
          exact hcast_eq (n - t + 1) ((n - (t + 1) + 1) + 1) hdim _ _
      rw [h1, ih (by omega)]
      have hfilt : Finset.univ.filter (fun s : Fin n => s.val < t + 1) =
          insert ⟨t, by omega⟩ (Finset.univ.filter (fun s : Fin n => s.val < t)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hn := hstep n le_rfl
  have hfin1 : ∑ i : Fin (n - n + 1), geOrderMerges j (forestAt h n le_rfl i) =
      geOrderMerges j (kingmanShape h) := by
    rw [kingmanShape_eq_forestAt]
    have hcard : (Finset.univ : Finset (Fin (n - n + 1))) = {⟨0, by omega⟩} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, Fin.ext_iff, true_iff]
      omega
    rw [hcard, Finset.sum_singleton]
  have hall : Finset.univ.filter (fun s : Fin n => s.val < n) = Finset.univ := by
    ext s; simp
  rw [hfin1, hall] at hn
  exact hn

/-- One-step evolution of `countGe (j + 1)` under `mergePair`. -/
private lemma countGe_mergePair {m : ℕ} (j : ℕ) (p : LineagePair (m + 1))
    (f : Fin (m + 1) → Shape) :
    let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
    let a := p.val.min' ne
    let b := p.val.max' ne
    ((Finset.univ.filter fun i : Fin m => j + 1 ≤ hortonOrder (mergePair p f i)).card : ℝ) =
      ((Finset.univ.filter fun i : Fin (m + 1) => j + 1 ≤ hortonOrder (f i)).card : ℝ) +
        (if hortonOrder (f a) = j ∧ hortonOrder (f b) = j then (1 : ℝ) else 0) -
        (if j + 1 ≤ hortonOrder (f a) ∧ j + 1 ≤ hortonOrder (f b) then (1 : ℝ) else 0) := by
  intro ne a b
  have hab : a < b := p.val.min'_lt_max'_of_card (by simp [p.property])
  obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hab.ne
  -- Count as sums of `0/1` indicators.
  have hcard_sum : ∀ {k : ℕ} (P : Fin k → Prop) [DecidablePred P],
      ((Finset.univ.filter P).card : ℝ) = ∑ i : Fin k, if P i then (1 : ℝ) else 0 := by
    intro k P _; rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [hcard_sum, hcard_sum, Fin.sum_univ_succAbove _ b]
  have hsplit1 : ∑ i : Fin m, (if j + 1 ≤ hortonOrder (mergePair p f i) then (1 : ℝ) else 0) =
      (if j + 1 ≤ hortonOrder (mergePair p f u) then (1 : ℝ) else 0) +
        ∑ i ∈ Finset.univ.erase u,
          if j + 1 ≤ hortonOrder (mergePair p f i) then (1 : ℝ) else 0 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
  have hsplit2 : ∑ i : Fin m, (if j + 1 ≤ hortonOrder (f (b.succAbove i)) then (1 : ℝ) else 0) =
      (if j + 1 ≤ hortonOrder (f (b.succAbove u)) then (1 : ℝ) else 0) +
        ∑ i ∈ Finset.univ.erase u,
          if j + 1 ≤ hortonOrder (f (b.succAbove i)) then (1 : ℝ) else 0 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
  rw [hsplit1, hsplit2, hu]
  have hmu : mergePair p f u = fork (f a) (f b) := by simp [mergePair, a, b, hu]
  have hrest : ∑ i ∈ Finset.univ.erase u,
        (if j + 1 ≤ hortonOrder (mergePair p f i) then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.univ.erase u,
        (if j + 1 ≤ hortonOrder (f (b.succAbove i)) then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiu : i ≠ u := (Finset.mem_erase.mp hi).1
    have hia : b.succAbove i ≠ a := fun h =>
      hiu (Fin.succAbove_right_injective (h.trans hu.symm))
    simp [mergePair, a, b, hia]
  rw [hmu, hrest, hortonOrder_fork]
  set oa := hortonOrder (f a)
  set ob := hortonOrder (f b)
  by_cases ha1 : j + 1 ≤ oa <;> by_cases hb1 : j + 1 ≤ ob
  · have hge : j + 1 ≤ if oa = ob then oa + 1 else max oa ob := by split_ifs <;> omega
    have hna : oa ≠ j := by omega
    simp [ha1, hb1, hge, hna]
  · have hge : j + 1 ≤ if oa = ob then oa + 1 else max oa ob := by split_ifs <;> omega
    have hna : oa ≠ j := by omega
    simp [ha1, hb1, hge, hna]
  · have hge : j + 1 ≤ if oa = ob then oa + 1 else max oa ob := by split_ifs <;> omega
    have hnb : ob ≠ j := by omega
    simp [ha1, hb1, hge, hnb]
  · by_cases heq : oa = j ∧ ob = j
    · simp [heq]; ring
    · have hlt : ¬j + 1 ≤ if oa = ob then oa + 1 else max oa ob := by split_ifs <;> omega
      simp [ha1, hb1, heq, hlt]

/-! ### Part 3C: Finite-sum expectation, conditional expectation, and pair counts -/

/-- Uniform expectation over `RankedHistory (n + 1)`. -/
private noncomputable def kingmanExp (n : ℕ) (X : RankedHistory (n + 1) → ℝ) : ℝ :=
  (∑ h : RankedHistory (n + 1), X h) / (Fintype.card (RankedHistory (n + 1)) : ℝ)

private lemma card_rankedHistory_pos (n : ℕ) : 0 < Fintype.card (RankedHistory (n + 1)) := by
  rw [card_rankedHistory]
  exact Finset.prod_pos fun k hk => Nat.choose_pos (Finset.mem_Icc.mp hk).1

private lemma kingmanExp_add (n : ℕ) (X Y : RankedHistory (n + 1) → ℝ) :
    kingmanExp n (fun h => X h + Y h) = kingmanExp n X + kingmanExp n Y := by
  simp only [kingmanExp, Finset.sum_add_distrib, add_div]

private lemma kingmanExp_sub (n : ℕ) (X Y : RankedHistory (n + 1) → ℝ) :
    kingmanExp n (fun h => X h - Y h) = kingmanExp n X - kingmanExp n Y := by
  simp only [kingmanExp, Finset.sum_sub_distrib, sub_div]

private lemma kingmanExp_const_mul (n : ℕ) (c : ℝ) (X : RankedHistory (n + 1) → ℝ) :
    kingmanExp n (fun h => c * X h) = c * kingmanExp n X := by
  simp only [kingmanExp, ← Finset.mul_sum, mul_div_assoc]

private lemma kingmanExp_const (n : ℕ) (c : ℝ) : kingmanExp n (fun _ => c) = c := by
  unfold kingmanExp
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card (RankedHistory (n + 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_rankedHistory_pos n).ne'
  field_simp

private lemma kingmanExp_nonneg (n : ℕ) {X : RankedHistory (n + 1) → ℝ}
    (hX : ∀ h, 0 ≤ X h) : 0 ≤ kingmanExp n X :=
  div_nonneg (Finset.sum_nonneg fun h _ => hX h) (Nat.cast_nonneg _)

private lemma kingmanExp_mono (n : ℕ) {X Y : RankedHistory (n + 1) → ℝ}
    (hXY : ∀ h, X h ≤ Y h) : kingmanExp n X ≤ kingmanExp n Y :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => hXY h) (Nat.cast_nonneg _)

private lemma kingmanExp_sum {ι : Type*} (n : ℕ) (s : Finset ι)
    (X : ι → RankedHistory (n + 1) → ℝ) :
    kingmanExp n (fun h => ∑ i ∈ s, X i h) = ∑ i ∈ s, kingmanExp n (X i) := by
  simp only [kingmanExp, Finset.sum_comm (s := Finset.univ) (t := s), Finset.sum_div]

/-- Markov's inequality for `randomJoining (n + 1)`. -/
private lemma randomJoining_markov (n : ℕ) (X : RankedHistory (n + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    randomJoining (n + 1) {h | ε ≤ |X h|} ≤
      ENNReal.ofReal (kingmanExp n (fun h => |X h|) / ε) := by
  classical
  let A : Finset (RankedHistory (n + 1)) := Finset.univ.filter fun h => ε ≤ |X h|
  have hmeas : randomJoining (n + 1) {h | ε ≤ |X h|} =
      (A.card : ENNReal) / (Fintype.card (RankedHistory (n + 1)) : ENNReal) := by
    have hunion : {h : RankedHistory (n + 1) | ε ≤ |X h|} = ⋃ h ∈ A, {h} := by
      ext h; simp [A]
    rw [hunion, measure_biUnion_finset (fun x _ y _ h => Set.disjoint_singleton.mpr h)
      (fun _ _ => measurableSet_singleton _)]
    have hsing : ∀ h : RankedHistory (n + 1),
        randomJoining (n + 1) {h} = (Fintype.card (RankedHistory (n + 1)) : ENNReal)⁻¹ := by
      intro h; rw [randomJoining_singleton_eq_inv, card_rankedHistory]
    simp_rw [hsing, Finset.sum_const, nsmul_eq_mul, ENNReal.div_eq_inv_mul, mul_comm]
  rw [hmeas]
  have hcard_le : (A.card : ℝ) / (Fintype.card (RankedHistory (n + 1)) : ℝ) ≤
      kingmanExp n (fun h => |X h|) / ε := by
    have hN : (0 : ℝ) < Fintype.card (RankedHistory (n + 1)) :=
      Nat.cast_pos.mpr (card_rankedHistory_pos n)
    rw [kingmanExp, div_div, div_le_div_iff₀ hN (mul_pos hN hε)]
    have hsum : (A.card : ℝ) * ε ≤ ∑ h : RankedHistory (n + 1), |X h| := by
      calc (A.card : ℝ) * ε = ∑ _h ∈ A, ε := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ h ∈ A, |X h| := Finset.sum_le_sum fun h hh => (Finset.mem_filter.mp hh).2
        _ ≤ ∑ h : RankedHistory (n + 1), |X h| :=
            Finset.sum_le_univ_sum_of_nonneg fun h => abs_nonneg _
    nlinarith
  have hcast : (A.card : ENNReal) / (Fintype.card (RankedHistory (n + 1)) : ENNReal) =
      ENNReal.ofReal ((A.card : ℝ) / (Fintype.card (RankedHistory (n + 1)) : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (card_rankedHistory_pos n)),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hcast]
  exact ENNReal.ofReal_le_ofReal hcard_le

/-- Conditional expectation at step `t`: averaging out the independent coordinate `h t`. -/
private lemma kingmanExp_cond_step (n : ℕ) (t : Fin n)
    (Y : RankedHistory (n + 1) → ℝ)
    (hY : ∀ h₁ h₂ : RankedHistory (n + 1),
      (∀ s : Fin n, s ≠ t → h₁ s = h₂ s) → Y h₁ = Y h₂)
    (Z : RankedHistory (n + 1) → LineagePair (n + 1 - t.val) → ℝ)
    (hZ : ∀ h₁ h₂ : RankedHistory (n + 1),
      (∀ s : Fin n, s ≠ t → h₁ s = h₂ s) → ∀ p, Z h₁ p = Z h₂ p) :
    kingmanExp n (fun h => Y h * Z h (h t)) =
      kingmanExp n (fun h => Y h *
        ((∑ p : LineagePair (n + 1 - t.val), Z h p) /
          ((n + 1 - t.val).choose 2 : ℝ))) := by
  classical
  -- Split `RankedHistory (n + 1)` at coordinate `t` via `Equiv.piSplitAt`.
  let e := Equiv.piSplitAt t (fun i : Fin n => LineagePair (n + 1 - i.val))
  have hsum : ∀ F : RankedHistory (n + 1) → ℝ,
      ∑ h : RankedHistory (n + 1), F h =
        ∑ r : (i : {i : Fin n // i ≠ t}) → LineagePair (n + 1 - i.val),
          ∑ p : LineagePair (n + 1 - t.val), F (e.symm (p, r)) := by
    intro F
    exact (Equiv.sum_comp e.symm F).symm.trans (Fintype.sum_prod_type_right _)
  unfold kingmanExp
  congr 1
  rw [hsum, hsum]
  refine Finset.sum_congr rfl fun r _ => ?_
  -- For fixed `r`, `Y (e.symm (p, r))` and `Z (e.symm (p, r)) q` are independent of `p`.
  have hne_eq : ∀ (p₁ p₂ : LineagePair (n + 1 - t.val)) (s : Fin n), s ≠ t →
      e.symm (p₁, r) s = e.symm (p₂, r) s := by
    intro p₁ p₂ s hs
    simp [e, hs]
  have hcard_p : (Fintype.card (LineagePair (n + 1 - t.val)) : ℝ) =
      ((n + 1 - t.val).choose 2 : ℝ) := by exact_mod_cast card_lineagePair (n + 1 - t.val)
  have hpos_p : ((n + 1 - t.val).choose 2 : ℝ) ≠ 0 := by
    have : 0 < (n + 1 - t.val).choose 2 := Nat.choose_pos (by omega)
    exact_mod_cast this.ne'
  obtain ⟨p₀⟩ : Nonempty (LineagePair (n + 1 - t.val)) :=
    Fintype.card_pos_iff.mp (by rw [card_lineagePair]; exact Nat.choose_pos (by omega))
  have hL : ∑ p : LineagePair (n + 1 - t.val),
        Y (e.symm (p, r)) * Z (e.symm (p, r)) (e.symm (p, r) t) =
      Y (e.symm (p₀, r)) * ∑ p : LineagePair (n + 1 - t.val), Z (e.symm (p₀, r)) p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ht_eq : e.symm (p, r) t = p := by simp [e]
    rw [ht_eq, hY _ _ (hne_eq p p₀), hZ _ _ (hne_eq p p₀)]
  have hR : ∑ p : LineagePair (n + 1 - t.val),
        Y (e.symm (p, r)) *
          ((∑ q : LineagePair (n + 1 - t.val), Z (e.symm (p, r)) q) /
            ((n + 1 - t.val).choose 2 : ℝ)) =
      Y (e.symm (p₀, r)) * ∑ q : LineagePair (n + 1 - t.val), Z (e.symm (p₀, r)) q := by
    have hconst : ∀ p : LineagePair (n + 1 - t.val),
        Y (e.symm (p, r)) *
          ((∑ q : LineagePair (n + 1 - t.val), Z (e.symm (p, r)) q) /
            ((n + 1 - t.val).choose 2 : ℝ)) =
        Y (e.symm (p₀, r)) *
          ((∑ q : LineagePair (n + 1 - t.val), Z (e.symm (p₀, r)) q) /
            ((n + 1 - t.val).choose 2 : ℝ)) := by
      intro p
      rw [hY _ _ (hne_eq p p₀)]
      congr 2
      refine Finset.sum_congr rfl fun q _ => hZ _ _ (hne_eq p p₀) q
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p]
    field_simp
  rw [hL, hR]

/-- Number of pairs in `LineagePair m` whose two elements both belong to `S`. -/
private lemma card_lineagePair_subset {m : ℕ} (S : Finset (Fin m)) :
    (Finset.univ.filter fun p : LineagePair m => p.val ⊆ S).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 S]
  refine Finset.card_bij (fun p _ => p.val) (fun p hp => ?_)
    (fun p₁ _ p₂ _ h => Subtype.ext h) (fun s hs => ?_)
  · rw [Finset.mem_powersetCard]
    exact ⟨(Finset.mem_filter.mp hp).2, p.property⟩
  · rw [Finset.mem_powersetCard] at hs
    exact ⟨⟨s, hs.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩, rfl⟩

/-- For a predicate `P` on `Fin m`, the number of pairs `{a, b}` with `P a ∧ P b` is `C(|S|, 2)`. -/
private lemma sum_pair_both_pred {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    (∑ p : LineagePair m,
      let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
      if P (p.val.min' ne) ∧ P (p.val.max' ne) then (1 : ℝ) else 0) =
      (((Finset.univ.filter P).card).choose 2 : ℝ) := by
  rw [← card_lineagePair_subset (Finset.univ.filter P), Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hiff : (let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
      P (p.val.min' ne) ∧ P (p.val.max' ne)) ↔ p.val ⊆ Finset.univ.filter P := by
    dsimp only
    conv_rhs => rw [pair_eq_min'_max' p]
    simp [Finset.insert_subset_iff]
  dsimp only
  by_cases hp : p.val ⊆ Finset.univ.filter P
  · have h1 : P (p.val.min' _) ∧ P (p.val.max' _) := hiff.mpr hp
    simp [hp, h1]
  · have h1 : ¬(P (p.val.min' _) ∧ P (p.val.max' _)) := fun h => hp (hiff.mp h)
    simp [hp, h1]

/-! ### Part 3D: Rescaled ODE `u_j(x) = g_j(2/x - 2)` and discrete $L^2$ Gronwall -/

/-- Tail density in the lineage-fraction variable $x = 2/(t+2) \in (0, 1]$:
$u_j(x) = g_j(2/x - 2)$. -/
private noncomputable def kingmanU (j : ℕ) (x : ℝ) : ℝ :=
  kingmanG j (2 / x - 2)

private lemma kingmanU_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : kingmanU 1 x = x := by
  have harg : 0 ≤ 2 / x - 2 := by
    have : 2 ≤ 2 / x := by rw [le_div_iff₀ hx0]; linarith
    linarith
  unfold kingmanU
  rw [kingmanG_one_eq harg]
  have hxne : x ≠ 0 := hx0.ne'
  field_simp
  ring

private lemma kingmanU_at_one {j : ℕ} (hj : 2 ≤ j) : kingmanU j 1 = 0 := by
  simp [kingmanU, kingmanG_zero hj]

private lemma kingmanU_nonneg (j : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ kingmanU j x := by
  have harg : 0 ≤ 2 / x - 2 := by
    have : 2 ≤ 2 / x := by rw [le_div_iff₀ hx0]; linarith
    linarith
  exact kingmanG_nonneg j harg

private lemma kingmanU_le_self {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    kingmanU j x ≤ x := by
  have harg : 0 ≤ 2 / x - 2 := by
    have : 2 ≤ 2 / x := by rw [le_div_iff₀ hx0]; linarith
    linarith
  have hle := kingmanG_le_one hj harg
  have h2 : 2 / (2 / x - 2 + 2) = x := by
    have hxne : x ≠ 0 := hx0.ne'
    field_simp
    ring
  unfold kingmanU
  linarith

private lemma kingmanU_continuousOn (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (kingmanU j) (Set.Icc δ 1) := by
  refine (continuous_kingmanG j).comp_continuousOn ?_
  refine ContinuousOn.sub (continuousOn_const.div continuousOn_id ?_) continuousOn_const
  intro x hx
  linarith [(Set.mem_Icc.mp hx).1]

private lemma hasDerivAt_kingmanU {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kingmanU (j + 1))
      (-((kingmanU j x) ^ 2 - 2 * kingmanU j x * kingmanU (j + 1) x) / x ^ 2) x := by
  have harg : HasDerivAt (fun y : ℝ => 2 / y - 2) (-2 / x ^ 2) x := by
    have hd : HasDerivAt (fun y : ℝ => y⁻¹) (-1 / x ^ 2) x :=
      (hasDerivAt_id x).inv hx.ne'
    convert (hd.const_mul (2 : ℝ)).sub_const (2 : ℝ) using 1
    · ext y; simp [div_eq_mul_inv]
    · ring
  have hcomp := (hasDerivAt_kingmanG hj (2 / x - 2)).comp x harg
  change HasDerivAt (kingmanG (j + 1) ∘ fun y : ℝ => 2 / y - 2) _ x
  convert hcomp using 1
  simp only [kingmanU]
  ring

/-- Integral identity:
$\int_\delta^1 (u_j(x)/x)^2\,dx = \frac{1}{2}\int_0^{2/\delta - 2} g_j(t)^2\,dt$. -/
private lemma integral_kingmanU_div_sq {j : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ x in δ..1, (kingmanU j x / x) ^ 2 =
      (1 / 2) * ∫ t in (0 : ℝ)..(2 / δ - 2), (kingmanG j t) ^ 2 := by
  let F : ℝ → ℝ := fun y =>
    (∫ x in y..1, (kingmanU j x / x) ^ 2) -
      (1 / 2) * ∫ t in (0 : ℝ)..(2 / y - 2), (kingmanG j t) ^ 2
  have hF1 : F 1 = 0 := by simp [F]
  have hF_deriv : ∀ y ∈ Set.Icc δ 1, HasDerivAt F 0 y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hδ0 hy.1
    have hf_cont : ContinuousAt (fun x => (kingmanU j x / x) ^ 2) y := by
      have h1 : ContinuousAt (kingmanU j) y :=
        (continuous_kingmanG j).continuousAt.comp
          ((continuousAt_const.div continuousAt_id hy0.ne').sub continuousAt_const)
      exact (h1.div continuousAt_id hy0.ne').pow 2
    have hI1 : HasDerivAt (fun z => ∫ x in z..1, (kingmanU j x / x) ^ 2)
        (-((kingmanU j y / y) ^ 2)) y := by
      have hint : IntervalIntegrable (fun x => (kingmanU j x / x) ^ 2) volume y 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        have hsub : Set.uIcc y 1 ⊆ Set.Icc δ 1 := by
          rw [Set.uIcc_of_le hy.2]
          exact fun x hx => ⟨hy.1.trans hx.1, hx.2⟩
        exact (((kingmanU_continuousOn j hδ0).div continuousOn_id
          (fun x hx => by have := (Set.mem_Icc.mp hx).1; change x ≠ 0; linarith)).pow 2).mono hsub
      have hsm : StronglyMeasurableAtFilter (fun x => (kingmanU j x / x) ^ 2) (𝓝 y) volume := by
        have hmeas : Measurable (fun x : ℝ => (kingmanU j x / x) ^ 2) :=
          (((continuous_kingmanG j).measurable.comp
            ((measurable_const.div measurable_id).sub measurable_const)).div
            measurable_id).pow_const 2
        exact hmeas.stronglyMeasurable.stronglyMeasurableAtFilter
      exact intervalIntegral.integral_hasDerivAt_left hint hsm hf_cont
    have hI2 : HasDerivAt (fun z => ∫ t in (0 : ℝ)..(2 / z - 2), (kingmanG j t) ^ 2)
        ((kingmanG j (2 / y - 2)) ^ 2 * (-2 / y ^ 2)) y := by
      have harg : HasDerivAt (fun z : ℝ => 2 / z - 2) (-2 / y ^ 2) y := by
        have hd : HasDerivAt (fun z : ℝ => z⁻¹) (-1 / y ^ 2) y :=
          (hasDerivAt_id y).inv hy0.ne'
        convert (hd.const_mul (2 : ℝ)).sub_const (2 : ℝ) using 1
        · ext z; simp [div_eq_mul_inv]
        · ring
      have hbase : HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, (kingmanG j t) ^ 2)
          ((kingmanG j (2 / y - 2)) ^ 2) (2 / y - 2) :=
        intervalIntegral.integral_hasDerivAt_right
          (((continuous_kingmanG j).pow 2).intervalIntegrable 0 (2 / y - 2))
          (((continuous_kingmanG j).pow 2).stronglyMeasurableAtFilter _ _)
          (((continuous_kingmanG j).pow 2).continuousAt)
      exact hbase.comp y harg
    have hsub := hI1.sub (hI2.const_mul (1 / 2))
    convert hsub using 1
    simp only [kingmanU]
    ring
  have hconst : F δ = F 1 := by
    rcases eq_or_lt_of_le hδ1 with rfl | hδlt
    · rfl
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hδlt
        (fun x hx => (hF_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx => hF_deriv x ⟨hx.1.le, hx.2.le⟩)
      have hne : (1 : ℝ) - δ ≠ 0 := (sub_pos.mpr hδlt).ne'
      have hzero : F 1 - F δ = 0 := (div_eq_zero_iff.mp hξ.symm).resolve_right hne
      linarith
  rw [hF1] at hconst
  exact sub_eq_zero.mp hconst

/-- Tail bound: $|\frac{1}{2} \int_0^{2/\delta - 2} g_j(t)^2\,dt - c_j| \le \delta$. -/
private lemma abs_integral_kingmanG_sub_kingmanC_le {j : ℕ} (hj : 1 ≤ j) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    |(1 / 2) * (∫ t in (0 : ℝ)..(2 / δ - 2), (kingmanG j t) ^ 2) - kingmanC j| ≤ δ := by
  let T : ℝ := 2 / δ - 2
  have hT0 : 0 ≤ T := by
    dsimp only [T]
    have : 2 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    linarith
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), (kingmanG j t) ^ 2 =
      (∫ t in (0 : ℝ)..T, (kingmanG j t) ^ 2) + ∫ t in Set.Ioi T, (kingmanG j t) ^ 2 := by
    rw [intervalIntegral.integral_of_le hT0]
    have hIoi : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT0).symm
    rw [hIoi, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      ((kingmanG_sq_integrableOn hj).mono_set (fun t ht => ht.1.le))
      ((kingmanG_sq_integrableOn hj).mono_set (fun t ht => hT0.trans ht.le))]
  have hdiff : kingmanC j - (1 / 2) * ∫ t in (0 : ℝ)..T, (kingmanG j t) ^ 2 =
      (1 / 2) * ∫ t in Set.Ioi T, (kingmanG j t) ^ 2 := by
    unfold kingmanC
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, hsplit]
    ring
  have hnn : 0 ≤ ∫ t in Set.Ioi T, (kingmanG j t) ^ 2 :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t _ => sq_nonneg _
  have hle : ∫ t in Set.Ioi T, (kingmanG j t) ^ 2 ≤ 2 * δ := by
    have h1 : ∫ t in Set.Ioi T, (kingmanG j t) ^ 2 ≤
        4 * ∫ t in Set.Ioi T, (1 / (t + 2)) ^ 2 := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on
        ((kingmanG_sq_integrableOn hj).mono_set fun t ht => hT0.trans ht.le)
        ((integrableOn_Ioi_inv_add_sq (a := T) (b := 2) (by linarith)).const_mul 4)
        measurableSet_Ioi fun t ht => ?_
      have hgt := kingmanG_le_one hj (hT0.trans ht.le)
      have hsq := pow_le_pow_left₀ (kingmanG_nonneg j (hT0.trans ht.le)) hgt 2
      have h4 : 4 * (1 / (t + 2)) ^ 2 = (2 / (t + 2)) ^ 2 := by ring
      linarith
    rw [integral_Ioi_inv_add_sq (a := T) (b := 2) (by linarith)] at h1
    have hT2 : T + 2 = 2 / δ := by dsimp only [T]; ring
    rw [hT2] at h1
    have h4eq : 4 * (1 / (2 / δ)) = 2 * δ := by field_simp [hδ0.ne']; ring
    linarith
  change |(1 / 2) * (∫ t in (0 : ℝ)..T, (kingmanG j t) ^ 2) - kingmanC j| ≤ δ
  rw [abs_sub_comm, hdiff, abs_of_nonneg (mul_nonneg (by norm_num) hnn)]
  linarith

/-- Discrete Gronwall inequality: if $a_0 = 0$ and $a_{t+1} \le (1 + \alpha) a_t + \beta$ for
all $t < T$ with $\alpha, \beta \ge 0$, then $a_t \le e^{\alpha T} (T \beta)$ for all $t \le T$. -/
private lemma discrete_gronwall {a : ℕ → ℝ} {α β : ℝ} {T : ℕ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h0 : a 0 = 0) (hstep : ∀ t < T, a (t + 1) ≤ (1 + α) * a t + β) :
    ∀ t ≤ T, a t ≤ Real.exp (α * T) * (T * β) := by
  have hpow : ∀ t ≤ T, a t ≤ (1 + α) ^ t * (t * β) := by
    intro t
    induction t with
    | zero => intro _; simp [h0]
    | succ t ih =>
      intro ht
      have h1 := hstep t (by omega)
      have h2 := ih (by omega)
      have h1α : 1 ≤ 1 + α := by linarith
      have hpow_ge : 1 ≤ (1 + α) ^ t := one_le_pow₀ h1α
      calc a (t + 1) ≤ (1 + α) * a t + β := h1
        _ ≤ (1 + α) * ((1 + α) ^ t * (t * β)) + β := by
            linarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + α)]
        _ ≤ (1 + α) ^ (t + 1) * (t * β) + (1 + α) ^ (t + 1) * β := by
            have hpow1 : 1 ≤ (1 + α) ^ (t + 1) := one_le_pow₀ h1α
            have h1b : β ≤ (1 + α) ^ (t + 1) * β := by nlinarith
            rw [pow_succ'] at h1b ⊢
            linarith
        _ = (1 + α) ^ (t + 1) * (((t + 1 : ℕ) : ℝ) * β) := by push_cast; ring
  intro t ht
  have h1 := hpow t ht
  have hle_exp : (1 + α) ^ t ≤ Real.exp (α * T) := by
    calc (1 + α) ^ t ≤ (Real.exp α) ^ t :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp α]) t
      _ = Real.exp (t * α) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (α * T) := by
          apply Real.exp_le_exp.mpr
          have htT : (t : ℝ) ≤ T := Nat.cast_le.mpr ht
          nlinarith
  have htb : (t : ℝ) * β ≤ T * β :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hβ
  calc a t ≤ (1 + α) ^ t * (t * β) := h1
    _ ≤ Real.exp (α * T) * (T * β) :=
        mul_le_mul hle_exp htb (mul_nonneg (Nat.cast_nonneg t) hβ) (Real.exp_nonneg _)

/-- Algebraic helper for discrete Gronwall:
$(a + b)^2 \le (1 + 1/m) a^2 + (m + 1) b^2$ for $m > 0$. -/
private lemma sq_add_le_weighted {a b m : ℝ} (hm : 0 < m) :
    (a + b) ^ 2 ≤ (1 + 1 / m) * a ^ 2 + (m + 1) * b ^ 2 := by
  have hsq : 0 ≤ (a - m * b) ^ 2 / m := by positivity
  have heq : (1 + 1 / m) * a ^ 2 + (m + 1) * b ^ 2 - (a + b) ^ 2 = (a - m * b) ^ 2 / m := by
    field_simp [hm.ne']; ring
  linarith

private lemma sq_add3_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

private lemma sq_add2_le (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

private lemma abs_le_sq_div_add (x c : ℝ) (hc : 0 < c) : |x| ≤ x ^ 2 / c + c := by
  have h1 : 0 ≤ (|x| - c / 2) ^ 2 / c + 3 * c / 4 := by positivity
  have h2 : |x| ^ 2 / c + c - |x| = (|x| - c / 2) ^ 2 / c + 3 * c / 4 := by
    field_simp [hc.ne']; ring
  rw [sq_abs] at h2
  linarith

private lemma choose_two_cast_real (m : ℕ) :
    ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have h2 := Nat.choose_two_right m
  have : (2 : ℕ) * m.choose 2 = m * (m - 1) := by
    rw [h2]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  have hcast : (2 : ℝ) * ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast this
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel] at hcast
    push_cast at hcast ⊢
    linarith

private lemma choose2_drift_approx {Sj Sj1 k : ℕ} {δ n1 : ℝ}
    (hSj1 : Sj1 ≤ Sj) (hSj : Sj ≤ k) (hk2 : 2 ≤ k) (hδ0 : 0 < δ) (hn1 : 0 < n1)
    (hδk : δ * n1 ≤ (k : ℝ)) :
    |((((Sj - Sj1).choose 2 : ℕ) : ℝ) - ((Sj1.choose 2 : ℕ) : ℝ)) /
        (((k.choose 2 : ℕ) : ℝ) * n1) -
      ((((Sj : ℝ) / n1) ^ 2 - 2 * ((Sj : ℝ) / n1) * ((Sj1 : ℝ) / n1)) /
        ((k : ℝ) / n1) ^ 2) / n1| ≤ (6 / δ) / n1 ^ 2 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hμ_alg :
      ((((Sj - Sj1).choose 2 : ℕ) : ℝ) - ((Sj1.choose 2 : ℕ) : ℝ)) /
        (((k.choose 2 : ℕ) : ℝ) * n1) =
      (((Sj : ℝ) ^ 2 - 2 * (Sj : ℝ) * (Sj1 : ℝ) - (Sj : ℝ) + 2 * (Sj1 : ℝ)) /
        ((k : ℝ) * ((k : ℝ) - 1))) / n1 := by
    rw [choose_two_cast_real (Sj - Sj1), choose_two_cast_real Sj1, choose_two_cast_real k,
      Nat.cast_sub hSj1]
    field_simp [hk0.ne', hk1.ne', hn1.ne']
    ring
  have hX_alg :
      (((Sj : ℝ) / n1) ^ 2 - 2 * ((Sj : ℝ) / n1) * ((Sj1 : ℝ) / n1)) / ((k : ℝ) / n1) ^ 2 =
      ((Sj : ℝ) ^ 2 - 2 * (Sj : ℝ) * (Sj1 : ℝ)) / (k : ℝ) ^ 2 := by
    field_simp [hn1.ne', hk0.ne']
  rw [hμ_alg, hX_alg, ← sub_div, abs_div, abs_of_pos hn1]
  have hdiff_eq :
      ((Sj : ℝ) ^ 2 - 2 * (Sj : ℝ) * (Sj1 : ℝ) - (Sj : ℝ) + 2 * (Sj1 : ℝ)) /
        ((k : ℝ) * ((k : ℝ) - 1)) -
      ((Sj : ℝ) ^ 2 - 2 * (Sj : ℝ) * (Sj1 : ℝ)) / (k : ℝ) ^ 2 =
      (((Sj : ℝ) ^ 2 - 2 * (Sj : ℝ) * (Sj1 : ℝ)) / (k : ℝ) ^ 2 +
        (2 * (Sj1 : ℝ) - (Sj : ℝ)) / (k : ℝ)) / ((k : ℝ) - 1) := by
    field_simp [hk0.ne', hk1.ne']
    ring
  rw [hdiff_eq, abs_div, abs_of_pos hk1]
  have hSj_r : (Sj : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hSj
  have hSj1_r : (Sj1 : ℝ) ≤ (Sj : ℝ) := Nat.cast_le.mpr hSj1
  have hnum1 : |(Sj : ℝ) ^ 2 - 2 * (Sj : ℝ) * (Sj1 : ℝ)| ≤ (k : ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hnum2 : |2 * (Sj1 : ℝ) - (Sj : ℝ)| ≤ (k : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  have htop : |((Sj : ℝ) ^ 2 - 2 * (Sj : ℝ) * (Sj1 : ℝ)) / (k : ℝ) ^ 2 +
      (2 * (Sj1 : ℝ) - (Sj : ℝ)) / (k : ℝ)| ≤ 2 := by
    calc _ ≤ |((Sj : ℝ) ^ 2 - 2 * (Sj : ℝ) * (Sj1 : ℝ)) / (k : ℝ) ^ 2| +
            |(2 * (Sj1 : ℝ) - (Sj : ℝ)) / (k : ℝ)| := abs_add_le _ _
      _ = |(Sj : ℝ) ^ 2 - 2 * (Sj : ℝ) * (Sj1 : ℝ)| / (k : ℝ) ^ 2 +
            |2 * (Sj1 : ℝ) - (Sj : ℝ)| / (k : ℝ) := by
          rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hk0), abs_of_pos hk0]
      _ ≤ (k : ℝ) ^ 2 / (k : ℝ) ^ 2 + (k : ℝ) / (k : ℝ) :=
          add_le_add (div_le_div_of_nonneg_right hnum1 (sq_nonneg _))
            (div_le_div_of_nonneg_right hnum2 hk0.le)
      _ = 2 := by field_simp [hk0.ne']; norm_num
  have hk1_ge : (δ / 2) * n1 ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have h1 : 2 / ((k : ℝ) - 1) ≤ 2 / ((δ / 2) * n1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hk1_ge
  have h2 : 2 / ((δ / 2) * n1) / n1 = (4 / δ) / n1 ^ 2 := by
    field_simp [hδ0.ne', hn1.ne']; ring
  calc (|((Sj : ℝ) ^ 2 - 2 * (Sj : ℝ) * (Sj1 : ℝ)) / (k : ℝ) ^ 2 +
        (2 * (Sj1 : ℝ) - (Sj : ℝ)) / (k : ℝ)| / ((k : ℝ) - 1)) / n1
      ≤ (2 / ((k : ℝ) - 1)) / n1 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right htop hk1.le) hn1.le
    _ ≤ (2 / ((δ / 2) * n1)) / n1 := div_le_div_of_nonneg_right h1 hn1.le
    _ = (4 / δ) / n1 ^ 2 := h2
    _ ≤ (6 / δ) / n1 ^ 2 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ0.le) (sq_nonneg _)

private lemma choose2_sq_approx {S k : ℕ} {δ n1 : ℝ}
    (hS : S ≤ k) (hk2 : 2 ≤ k) (hδ0 : 0 < δ) (hn1 : 0 < n1) (hδk : δ * n1 ≤ (k : ℝ)) :
    |((S.choose 2 : ℕ) : ℝ) / ((k.choose 2 : ℕ) : ℝ) -
      (((S : ℝ) / n1) / ((k : ℝ) / n1)) ^ 2| ≤ 4 / (δ * n1) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hp_alg :
      ((S.choose 2 : ℕ) : ℝ) / ((k.choose 2 : ℕ) : ℝ) -
        (((S : ℝ) / n1) / ((k : ℝ) / n1)) ^ 2 =
      (((S : ℝ) / (k : ℝ)) ^ 2 - (S : ℝ) / (k : ℝ)) / ((k : ℝ) - 1) := by
    rw [choose_two_cast_real S, choose_two_cast_real k]
    field_simp [hk0.ne', hk1.ne', hn1.ne']
    ring
  rw [hp_alg, abs_div, abs_of_pos hk1]
  have hSr : (S : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hS
  have h01 : 0 ≤ (S : ℝ) / (k : ℝ) ∧ (S : ℝ) / (k : ℝ) ≤ 1 :=
    ⟨by positivity, (div_le_one hk0).mpr hSr⟩
  have hnum : |((S : ℝ) / (k : ℝ)) ^ 2 - (S : ℝ) / (k : ℝ)| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hk1_ge : (δ / 2) * n1 ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  calc |((S : ℝ) / (k : ℝ)) ^ 2 - (S : ℝ) / (k : ℝ)| / ((k : ℝ) - 1)
      ≤ 2 / ((k : ℝ) - 1) := div_le_div_of_nonneg_right hnum hk1.le
    _ ≤ 2 / ((δ / 2) * n1) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hk1_ge
    _ = 4 / (δ * n1) := by field_simp [hδ0.ne', hn1.ne']; ring

/-- Hydrodynamic $L^2$ convergence: for every $j \ge 1$, $\delta \in (0, 1)$, and $\eta > 0$,
uniformly over all steps $t$ with $(n - t + 1)/(n + 1) \ge \delta$,
$\mathbb{E}[(S_j(t)/(n+1) - u_j((n-t+1)/(n+1)))^2] \le \eta$ for sufficiently large $n$. -/
private lemma kingman_L2_convergence (j : ℕ) (hj : 1 ≤ j) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, ∀ (t : ℕ) (ht : t ≤ n),
      δ * ((n + 1 : ℕ) : ℝ) ≤ ((n - t + 1 : ℕ) : ℝ) →
      kingmanExp n (fun h =>
        ((countGe j h t ht : ℝ) / ((n + 1 : ℕ) : ℝ) -
          kingmanU j (((n - t + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) ^ 2) ≤ η := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro η hη
    refine ⟨0, fun n _ t ht hδt => ?_⟩
    have hzero : ∀ h : RankedHistory (n + 1),
        ((countGe 1 h t ht : ℝ) / ((n + 1 : ℕ) : ℝ) -
          kingmanU 1 (((n - t + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) ^ 2 = 0 := by
      intro h
      have hcnt : countGe 1 h t ht = n - t + 1 := by
        unfold countGe
        have hall : Finset.univ.filter (fun i : Fin (n - t + 1) =>
            1 ≤ hortonOrder (forestAt h t ht i)) = Finset.univ := by
          ext i; simp [one_le_hortonOrder]
        rw [hall, Finset.card_univ, Fintype.card_fin]
      have hx0 : 0 < ((n - t + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
      have hx1 : ((n - t + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast (show n - t + 1 ≤ n + 1 by omega)
      rw [hcnt, kingmanU_one hx0 hx1, sub_self, zero_pow two_ne_zero]
    simp_rw [hzero]
    rw [kingmanExp_const]
    exact hη.le
  | succ j hj ih =>
    intro η hη
    -- Constants for discrete Gronwall on `[δ, 1]`.
    let L : ℝ := 2 / δ ^ 2
    let K : ℝ := 1 + 24 * L ^ 2
    have hL0 : 0 < L := by positivity
    have hK0 : 0 < K := by positivity
    have hE0 : 0 < Real.exp K := Real.exp_pos K
    -- Choose `η_prev` and `ρ` small enough that `exp K * (24 L^2 η_prev + 6 ρ^2 + ...) ≤ η`.
    let η_prev : ℝ := η / (3 * Real.exp K * (24 * L ^ 2 + 1))
    have hη_prev : 0 < η_prev := by positivity
    obtain ⟨N_prev, hN_prev⟩ := ih η_prev hη_prev
    -- Uniform continuity of `v(x) = -((u_j x)^2 - 2 u_j x u_{j+1} x) / x^2` on `[δ, 1]`.
    let v : ℝ → ℝ := fun x =>
      -((kingmanU j x) ^ 2 - 2 * kingmanU j x * kingmanU (j + 1) x) / x ^ 2
    have hv_cont : ContinuousOn v (Set.Icc δ 1) := by
      refine ContinuousOn.div ?_ (continuousOn_id.pow 2) (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le hδ0 (Set.mem_Icc.mp hx).1
        exact pow_ne_zero 2 hx0.ne')
      exact ContinuousOn.neg (((kingmanU_continuousOn j hδ0).pow 2).sub
        ((continuousOn_const.mul (kingmanU_continuousOn j hδ0)).mul
          (kingmanU_continuousOn (j + 1) hδ0)))
    have hv_uc : UniformContinuousOn v (Set.Icc δ 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hv_cont
    let ρ : ℝ := Real.sqrt (η / (18 * Real.exp K))
    have hρ : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
    rw [Metric.uniformContinuousOn_iff] at hv_uc
    obtain ⟨r_uc, hr_uc, huc⟩ := hv_uc ρ hρ
    -- Choose `N` large enough for `1/(n+1) < r_uc`, `δ(n+1) ≥ 2`, and error term `≤ η / 3`.
    let C_err : ℝ := 4 + 6 * (6 / δ) ^ 2
    have hC_err : 0 < C_err := by positivity
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / r_uc)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (3 * Real.exp K * C_err / η)
    refine ⟨max (max N_prev N₁) (max N₂ N₃), fun n hn => ?_⟩
    have hn_prev : N_prev ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn1 : (N₁ : ℝ) ≤ n :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    have hn2 : (N₂ : ℝ) ≤ n :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hn3 : (N₃ : ℝ) ≤ n :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hinv_lt : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < r_uc := by
      rw [div_lt_iff₀ hn_pos]
      have : 1 / r_uc < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := (div_lt_iff₀ hr_uc).mp this
      linarith
    -- Define the step-wise L2 error `a t`.
    let xPt : ℕ → ℝ := fun t => ((n - t + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
    let a : ℕ → ℝ := fun t =>
      if ht : t ≤ n then
        kingmanExp n (fun h => ((countGe (j + 1) h t ht : ℝ) / ((n + 1 : ℕ) : ℝ) -
          kingmanU (j + 1) (xPt t)) ^ 2)
      else 0
    -- Maximum `T ≤ n` with `δ * (n + 1) ≤ n - T + 1`.
    let T : ℕ := n + 1 - Nat.ceil (δ * ((n + 1 : ℕ) : ℝ))
    have hceil_le : Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) ≤ n + 1 :=
      Nat.ceil_le.mpr (by nlinarith)
    have hceil_ge : 2 ≤ Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) := by
      have h2r : (2 : ℝ) < δ * ((n + 1 : ℕ) : ℝ) := by
        have h2 : 2 / δ < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have := (div_lt_iff₀ hδ0).mp h2
        linarith
      have h2le : (2 : ℝ) ≤ (Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) : ℝ) :=
        h2r.le.trans (Nat.le_ceil _)
      exact_mod_cast h2le
    have hT_le : T ≤ n := by dsimp only [T]; omega
    have hT_iff : ∀ t ≤ n, δ * ((n + 1 : ℕ) : ℝ) ≤ ((n - t + 1 : ℕ) : ℝ) → t ≤ T := by
      intro t ht hδt
      have hceil : Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) ≤ n - t + 1 := Nat.ceil_le.mpr hδt
      dsimp only [T]; omega
    have hT_mem : ∀ t ≤ T, δ * ((n + 1 : ℕ) : ℝ) ≤ ((n - t + 1 : ℕ) : ℝ) := by
      intro t ht
      have h1 : Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) ≤ n - t + 1 := by dsimp only [T] at ht; omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    have ha0 : a 0 = 0 := by
      simp only [a, Nat.zero_le, dite_true, xPt, Nat.sub_zero, div_self hn_pos.ne']
      have hcnt0 : ∀ h : RankedHistory (n + 1), countGe (j + 1) h 0 (Nat.zero_le n) = 0 := by
        intro h
        unfold countGe
        have hempty : Finset.univ.filter (fun i : Fin (n - 0 + 1) =>
            j + 1 ≤ hortonOrder (forestAt h 0 (Nat.zero_le n) i)) = ∅ := by
          have hleaf : forestAt h 0 (Nat.zero_le n) = fun _ => leaf := rfl
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            hleaf, hortonOrder_leaf]
          omega
        rw [hempty, Finset.card_empty]
      simp_rw [hcnt0, Nat.cast_zero, zero_div, kingmanU_at_one (by omega : 2 ≤ j + 1), sub_self,
        zero_pow two_ne_zero]
      exact kingmanExp_const n 0
    -- One-step Gronwall bound for `t < T`.
    let β : ℝ := (24 * L ^ 2 * η_prev + 6 * ρ ^ 2 + C_err / ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)
    have hβ_nn : 0 ≤ β := by positivity
    have hstep : ∀ t < T, a (t + 1) ≤ (1 + K / ((n + 1 : ℕ) : ℝ)) * a t + β := by
      intro t htT
      have ht : t ≤ n := by omega
      have ht1 : t + 1 ≤ n := by omega
      have hδ_t : δ * ((n + 1 : ℕ) : ℝ) ≤ ((n - t + 1 : ℕ) : ℝ) := hT_mem t (by omega)
      have hδ_t1 : δ * ((n + 1 : ℕ) : ℝ) ≤ ((n - (t + 1) + 1 : ℕ) : ℝ) := hT_mem (t + 1) (by omega)
      have hxt_mem : xPt t ∈ Set.Icc δ 1 := by
        refine ⟨(le_div_iff₀ hn_pos).mpr hδ_t, (div_le_one hn_pos).mpr ?_⟩
        exact_mod_cast (show n - t + 1 ≤ n + 1 by omega)
      have hxt1_mem : xPt (t + 1) ∈ Set.Icc δ 1 := by
        refine ⟨(le_div_iff₀ hn_pos).mpr hδ_t1, (div_le_one hn_pos).mpr ?_⟩
        exact_mod_cast (show n - (t + 1) + 1 ≤ n + 1 by omega)
      have hxt_diff : xPt (t + 1) = xPt t - 1 / ((n + 1 : ℕ) : ℝ) := by
        dsimp only [xPt]
        have hsub : ((n - (t + 1) + 1 : ℕ) : ℝ) = ((n - t + 1 : ℕ) : ℝ) - 1 := by
          have : n - t + 1 = (n - (t + 1) + 1) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hsub, sub_div]
      -- MVT bound on `u_{j+1}(x_{t+1}) - u_{j+1}(x_t)`.
      let δ_u : ℝ := kingmanU (j + 1) (xPt (t + 1)) - kingmanU (j + 1) (xPt t)
      have hmvt : |δ_u - (-v (xPt t)) / ((n + 1 : ℕ) : ℝ)| ≤ ρ / ((n + 1 : ℕ) : ℝ) := by
        have hlt : xPt (t + 1) < xPt t := by rw [hxt_diff]; linarith [one_div_pos.mpr hn_pos]
        obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (kingmanU (j + 1)) v hlt
          (kingmanU_continuousOn (j + 1) hδ0 |>.mono fun x hx =>
            ⟨hxt1_mem.1.trans hx.1, hx.2.trans hxt_mem.2⟩)
          (fun x hx => hasDerivAt_kingmanU hj (lt_of_lt_of_le hδ0 (hxt1_mem.1.trans hx.1.le)))
        have hξ_icc : ξ ∈ Set.Icc δ 1 := ⟨hxt1_mem.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hxt_mem.2⟩
        have hdist : dist ξ (xPt t) < r_uc := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ_mem.2)]
          have : xPt t - ξ < xPt t - xPt (t + 1) := by linarith [hξ_mem.1]
          rw [hxt_diff] at this
          linarith
        have hv_close : |v ξ - v (xPt t)| < ρ := by
          simpa [Real.dist_eq] using huc ξ hξ_icc (xPt t) hxt_mem hdist
        have hδu_eq : δ_u = -v ξ / ((n + 1 : ℕ) : ℝ) := by
          dsimp only [δ_u]
          have hsub_ne : xPt t - xPt (t + 1) ≠ 0 := (sub_pos.mpr hlt).ne'
          have h1 : kingmanU (j + 1) (xPt t) - kingmanU (j + 1) (xPt (t + 1)) =
              v ξ * (xPt t - xPt (t + 1)) := by
            rw [hξ_slope]; field_simp
          have h2 : xPt t - xPt (t + 1) = 1 / ((n + 1 : ℕ) : ℝ) := by rw [hxt_diff]; ring
          rw [h2, mul_one_div] at h1
          rw [neg_div]
          linarith
        rw [hδu_eq]
        have hrewrite : -v ξ / ((n + 1 : ℕ) : ℝ) - -v (xPt t) / ((n + 1 : ℕ) : ℝ) =
            -(v ξ - v (xPt t)) / ((n + 1 : ℕ) : ℝ) := by ring
        rw [hrewrite, abs_div, abs_neg, abs_of_pos hn_pos]
        exact div_le_div_of_nonneg_right hv_close.le hn_pos.le
      -- Random variables at step `t`.
      let D_t : RankedHistory (n + 1) → ℝ := fun h =>
        (countGe (j + 1) h t ht : ℝ) / ((n + 1 : ℕ) : ℝ) - kingmanU (j + 1) (xPt t)
      let E_j : RankedHistory (n + 1) → ℝ := fun h =>
        (countGe j h t ht : ℝ) / ((n + 1 : ℕ) : ℝ) - kingmanU j (xPt t)
      let Δ_t : RankedHistory (n + 1) → ℝ := fun h =>
        ((countGe (j + 1) h (t + 1) ht1 : ℝ) - (countGe (j + 1) h t ht : ℝ)) / ((n + 1 : ℕ) : ℝ)
      let tFin : Fin n := ⟨t, by omega⟩
      let k : ℕ := n - t + 1
      have hk_ge2 : 2 ≤ k := by
        have h2 : (2 : ℝ) < ((k : ℕ) : ℝ) := by
          have : (2 : ℝ) < δ * ((n + 1 : ℕ) : ℝ) := by
            have h2' : 2 / δ < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
            have := (div_lt_iff₀ hδ0).mp h2'; linarith
          linarith [hδ_t]
        exact_mod_cast h2.le
      -- Conditional expectation `μ_t` of `Δ_t` given `h 0..t-1`.
      let μ_t : RankedHistory (n + 1) → ℝ := fun h =>
        (((countGe j h t ht - countGe (j + 1) h t ht).choose 2 : ℝ) -
          ((countGe (j + 1) h t ht).choose 2 : ℝ)) /
          (((k.choose 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))
      -- Express `Δ_t h` as `Z h (h tFin)` so `kingmanExp_cond_step` applies!
      let Z : RankedHistory (n + 1) → LineagePair (n + 1 - tFin.val) → ℝ := fun h p =>
        let p' : LineagePair (n - t + 1) :=
          cast (congrArg LineagePair (by dsimp only [tFin]; omega)) p
        let ne := Finset.card_pos.mp (show 0 < p'.val.card by simp [p'.property])
        let f := forestAt h t ht
        ((if hortonOrder (f (p'.val.min' ne)) = j ∧ hortonOrder (f (p'.val.max' ne)) = j
            then (1 : ℝ) else 0) -
          (if j + 1 ≤ hortonOrder (f (p'.val.min' ne)) ∧ j + 1 ≤ hortonOrder (f (p'.val.max' ne))
            then (1 : ℝ) else 0)) / ((n + 1 : ℕ) : ℝ)
      have hΔ_eq_Z : ∀ h, Δ_t h = Z h (h tFin) := by
        intro h
        dsimp only [Δ_t, Z, countGe]
        congr 1
        conv_lhs => rw [show forestAt h (t + 1) ht1 =
          mergePair (cast (congrArg LineagePair (by dsimp only [tFin]; omega)) (h tFin))
            (cast (congrArg (fun m => Fin m → Shape) (by omega)) (forestAt h t ht)) from rfl]
        rw [countGe_mergePair j]
        have hcast_filt : ∀ (a b : ℕ) (hab : a = b) (f : Fin a → Shape) (p : LineagePair a),
            ((Finset.univ.filter fun i : Fin b =>
              j + 1 ≤ hortonOrder (cast (congrArg (fun m => Fin m → Shape) hab) f i)).card : ℝ) +
              (let ne := Finset.card_pos.mp (show 0 < (cast (congrArg LineagePair hab) p).val.card
                by simp [(cast (congrArg LineagePair hab) p).property])
               if hortonOrder (cast (congrArg (fun m => Fin m → Shape) hab) f
                    ((cast (congrArg LineagePair hab) p).val.min' ne)) = j ∧
                  hortonOrder (cast (congrArg (fun m => Fin m → Shape) hab) f
                    ((cast (congrArg LineagePair hab) p).val.max' ne)) = j
               then (1 : ℝ) else 0) -
              (let ne := Finset.card_pos.mp (show 0 < (cast (congrArg LineagePair hab) p).val.card
                by simp [(cast (congrArg LineagePair hab) p).property])
               if j + 1 ≤ hortonOrder (cast (congrArg (fun m => Fin m → Shape) hab) f
                    ((cast (congrArg LineagePair hab) p).val.min' ne)) ∧
                  j + 1 ≤ hortonOrder (cast (congrArg (fun m => Fin m → Shape) hab) f
                    ((cast (congrArg LineagePair hab) p).val.max' ne))
               then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun i : Fin a => j + 1 ≤ hortonOrder (f i)).card : ℝ) +
              (let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
               if hortonOrder (f (p.val.min' ne)) = j ∧ hortonOrder (f (p.val.max' ne)) = j
               then (1 : ℝ) else 0) -
              (let ne := Finset.card_pos.mp (show 0 < p.val.card by simp [p.property])
               if j + 1 ≤ hortonOrder (f (p.val.min' ne)) ∧ j + 1 ≤ hortonOrder (f (p.val.max' ne))
               then (1 : ℝ) else 0) := by
          intro a b hab f p; subst hab; rfl
        have hdim : n - t + 1 = (n - (t + 1) + 1) + 1 := by omega
        have hp_cast : cast (congrArg LineagePair (by omega : n + 1 - t = (n - (t + 1) + 1) + 1))
            (h tFin) =
          cast (congrArg LineagePair hdim)
            (cast (congrArg LineagePair (by omega : n + 1 - t = n - t + 1)) (h tFin)) := by
          rw [cast_cast]
        rw [hp_cast]
        have hrew := hcast_filt (n - t + 1) ((n - (t + 1) + 1) + 1) hdim (forestAt h t ht)
          (cast (congrArg LineagePair (by omega : n + 1 - t = n - t + 1)) (h tFin))
        linarith
      have hZ_avg : ∀ h,
          (∑ p : LineagePair (n + 1 - tFin.val), Z h p) /
            ((n + 1 - tFin.val).choose 2 : ℝ) = μ_t h := by
        intro h
        have hdim : n + 1 - tFin.val = k := by dsimp only [tFin, k]; omega
        have hsum_cast : ∑ p : LineagePair (n + 1 - tFin.val), Z h p =
            ∑ p' : LineagePair k,
              (let ne := Finset.card_pos.mp (show 0 < p'.val.card by simp [p'.property])
               let f := forestAt h t ht
               ((if hortonOrder (f (p'.val.min' ne)) = j ∧ hortonOrder (f (p'.val.max' ne)) = j
                   then (1 : ℝ) else 0) -
                (if j + 1 ≤ hortonOrder (f (p'.val.min' ne)) ∧
                    j + 1 ≤ hortonOrder (f (p'.val.max' ne))
                   then (1 : ℝ) else 0)) / ((n + 1 : ℕ) : ℝ)) := by
          let eCast : LineagePair (n + 1 - tFin.val) ≃ LineagePair k :=
            Equiv.cast (congrArg LineagePair hdim)
          exact Equiv.sum_comp eCast.symm _ |>.symm.trans (by
            refine Finset.sum_congr rfl fun p' _ => ?_
            have hinv :
                cast (congrArg LineagePair (by dsimp only [tFin]; omega)) (eCast.symm p') = p' :=
              eCast.apply_symm_apply p'
            simp only [Z, hinv])
        rw [hsum_cast, hdim]
        simp_rw [sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]
        rw [sum_pair_both_pred (fun i => hortonOrder (forestAt h t ht i) = j),
          sum_pair_both_pred (fun i => j + 1 ≤ hortonOrder (forestAt h t ht i))]
        have hcard_eq :
            (Finset.univ.filter fun i : Fin k => hortonOrder (forestAt h t ht i) = j).card =
            countGe j h t ht - countGe (j + 1) h t ht := by
          unfold countGe
          have hsub :
              Finset.univ.filter (fun i : Fin k => j + 1 ≤ hortonOrder (forestAt h t ht i)) ⊆
              Finset.univ.filter (fun i : Fin k => j ≤ hortonOrder (forestAt h t ht i)) := by
            intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
          rw [← Finset.card_sdiff_of_subset hsub]
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          omega
        rw [hcard_eq]
        dsimp only [μ_t, countGe]
        ring
      -- Orthogonality: `E[(D_t + (μ_t - δ_u)) * (Δ_t - μ_t)] = 0`.
      have horth : kingmanExp n (fun h => (D_t h + (μ_t h - δ_u)) * (Δ_t h - μ_t h)) = 0 := by
        have h1 : ∀ h, (D_t h + (μ_t h - δ_u)) * (Δ_t h - μ_t h) =
            (D_t h + (μ_t h - δ_u)) * Z h (h tFin) - (D_t h + (μ_t h - δ_u)) * μ_t h := fun h => by
          rw [hΔ_eq_Z h]; ring
        simp_rw [h1]
        rw [kingmanExp_sub]
        have hY_ad : ∀ h₁ h₂ : RankedHistory (n + 1),
            (∀ s : Fin n, s ≠ tFin → h₁ s = h₂ s) →
            D_t h₁ + (μ_t h₁ - δ_u) = D_t h₂ + (μ_t h₂ - δ_u) := by
          intro h₁ h₂ hne
          have hpre : ∀ s : Fin n, s.val < t → h₁ s = h₂ s := fun s hs =>
            hne s (fun heq => by subst heq; exact hs.ne rfl)
          have hf := forestAt_depends_only_prefix t ht hpre
          simp only [D_t, μ_t, countGe, hf]
        have hZ_ad : ∀ h₁ h₂ : RankedHistory (n + 1),
            (∀ s : Fin n, s ≠ tFin → h₁ s = h₂ s) → ∀ p, Z h₁ p = Z h₂ p := by
          intro h₁ h₂ hne p
          have hpre : ∀ s : Fin n, s.val < t → h₁ s = h₂ s := fun s hs =>
            hne s (fun heq => by subst heq; exact hs.ne rfl)
          simp only [Z, forestAt_depends_only_prefix t ht hpre]
        rw [kingmanExp_cond_step n tFin _ hY_ad Z hZ_ad]
        simp_rw [hZ_avg]
        exact sub_self _
      -- Decompose `a (t + 1) = E[(D_t + (μ_t - δ_u))^2] + E[(Δ_t - μ_t)^2]`.
      have hdecomp : a (t + 1) =
          kingmanExp n (fun h => (D_t h + (μ_t h - δ_u)) ^ 2) +
            kingmanExp n (fun h => (Δ_t h - μ_t h) ^ 2) := by
        simp only [a, ht1, dite_true]
        have hsq : ∀ h, ((countGe (j + 1) h (t + 1) ht1 : ℝ) / ((n + 1 : ℕ) : ℝ) -
              kingmanU (j + 1) (xPt (t + 1))) ^ 2 =
            (D_t h + (μ_t h - δ_u)) ^ 2 + 2 * ((D_t h + (μ_t h - δ_u)) * (Δ_t h - μ_t h)) +
              (Δ_t h - μ_t h) ^ 2 := by
          intro h
          have heq : (countGe (j + 1) h (t + 1) ht1 : ℝ) / ((n + 1 : ℕ) : ℝ) -
              kingmanU (j + 1) (xPt (t + 1)) =
              (D_t h + (μ_t h - δ_u)) + (Δ_t h - μ_t h) := by
            dsimp only [D_t, Δ_t, δ_u]; ring
          rw [heq]; ring
        simp_rw [hsq]
        rw [kingmanExp_add, kingmanExp_add, kingmanExp_const_mul, horth, mul_zero, add_zero]
      -- Variance bound `E[(Δ_t - μ_t)^2] ≤ 4 / (n + 1)^2`.
      have hvar : kingmanExp n (fun h => (Δ_t h - μ_t h) ^ 2) ≤ 4 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [← kingmanExp_const n (4 / ((n + 1 : ℕ) : ℝ) ^ 2)]
        refine kingmanExp_mono n fun h => ?_
        have hΔ_bd : |Δ_t h| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
          rw [hΔ_eq_Z h]
          dsimp only [Z]
          rw [abs_div, abs_of_pos hn_pos]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          split_ifs <;> norm_num
        have hμ_bd : |μ_t h| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
          have hcard_t : (Fintype.card (LineagePair (n + 1 - tFin.val)) : ℝ) =
              ((n + 1 - tFin.val).choose 2 : ℝ) := by exact_mod_cast card_lineagePair _
          have hpos_t : (0 : ℝ) < ((n + 1 - tFin.val).choose 2 : ℝ) := by
            exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n + 1 - tFin.val)
          rw [← hZ_avg h, abs_div, abs_of_pos hpos_t, div_le_iff₀ hpos_t]
          calc |∑ p : LineagePair (n + 1 - tFin.val), Z h p|
              ≤ ∑ p : LineagePair (n + 1 - tFin.val), |Z h p| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _p : LineagePair (n + 1 - tFin.val), (1 / ((n + 1 : ℕ) : ℝ)) := by
                refine Finset.sum_le_sum fun p _ => ?_
                dsimp only [Z]
                rw [abs_div, abs_of_pos hn_pos]
                refine div_le_div_of_nonneg_right ?_ hn_pos.le
                split_ifs <;> norm_num
            _ = 1 / ((n + 1 : ℕ) : ℝ) * ((n + 1 - tFin.val).choose 2 : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_t, mul_comm]
        have hdiff : |Δ_t h - μ_t h| ≤ 2 / ((n + 1 : ℕ) : ℝ) := by
          calc |Δ_t h - μ_t h| ≤ |Δ_t h| + |μ_t h| := abs_sub _ _
            _ ≤ 1 / ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := add_le_add hΔ_bd hμ_bd
            _ = 2 / ((n + 1 : ℕ) : ℝ) := by ring
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        rw [sq_abs, div_pow] at hsq
        convert hsq using 1
        norm_num
      -- Drift error bound `|μ_t h - δ_u| ≤ (L (|E_j h| + |D_t h|) + ρ + (6/δ)/(n+1)) / (n+1)`.
      have hdrift : ∀ h, |μ_t h - δ_u| ≤
          (L * (|E_j h| + |D_t h|) + ρ + (6 / δ) / ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
        intro h
        let Sj : ℕ := countGe j h t ht
        let Sj1 : ℕ := countGe (j + 1) h t ht
        have hSj1_le : Sj1 ≤ Sj := by
          refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
        have hSj_le : Sj ≤ k := by
          calc Sj ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
            _ = k := by simp
        let Xj : ℝ := (Sj : ℝ) / ((n + 1 : ℕ) : ℝ)
        let Xj1 : ℝ := (Sj1 : ℝ) / ((n + 1 : ℕ) : ℝ)
        have hXj_bd : 0 ≤ Xj ∧ Xj ≤ 1 := by
          refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
          exact_mod_cast (show Sj ≤ n + 1 by omega)
        have hXj1_bd : 0 ≤ Xj1 ∧ Xj1 ≤ 1 := by
          refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
          exact_mod_cast (show Sj1 ≤ n + 1 by omega)
        have huj_bd : 0 ≤ kingmanU j (xPt t) ∧ kingmanU j (xPt t) ≤ 1 :=
          ⟨kingmanU_nonneg j (lt_of_lt_of_le hδ0 hxt_mem.1) hxt_mem.2,
           (kingmanU_le_self hj (lt_of_lt_of_le hδ0 hxt_mem.1) hxt_mem.2).trans hxt_mem.2⟩
        -- Step A: `|μ_t h - ((Xj^2 - 2 Xj Xj1) / (xPt t)^2) / (n + 1)| ≤ (6/δ) / (n + 1)^2`.
        have hA : |μ_t h - ((Xj ^ 2 - 2 * Xj * Xj1) / (xPt t) ^ 2) / ((n + 1 : ℕ) : ℝ)| ≤
            (6 / δ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
          choose2_drift_approx hSj1_le hSj_le hk_ge2 hδ0 hn_pos hδ_t
        -- Step B: Lipschitz bound `|((Xj^2 - 2 Xj Xj1) - (u_j^2 - 2 u_j u_{j+1})) / x_t^2|`.
        have hB : |(Xj ^ 2 - 2 * Xj * Xj1) / (xPt t) ^ 2 - (-v (xPt t))| ≤
            L * (|E_j h| + |D_t h|) := by
          have hnegv : -v (xPt t) =
              ((kingmanU j (xPt t)) ^ 2 - 2 * kingmanU j (xPt t) * kingmanU (j + 1) (xPt t)) /
                (xPt t) ^ 2 := by dsimp only [v]; ring
          rw [hnegv, ← sub_div, abs_div, abs_of_pos (sq_pos_of_pos (lt_of_lt_of_le hδ0 hxt_mem.1))]
          have hfact : (Xj ^ 2 - 2 * Xj * Xj1) -
              ((kingmanU j (xPt t)) ^ 2 - 2 * kingmanU j (xPt t) * kingmanU (j + 1) (xPt t)) =
              E_j h * (Xj + kingmanU j (xPt t) - 2 * Xj1) -
                2 * kingmanU j (xPt t) * D_t h := by
            dsimp only [E_j, D_t, Xj, Xj1, Sj, Sj1]; ring
          rw [hfact]
          have hcoeff1 : |Xj + kingmanU j (xPt t) - 2 * Xj1| ≤ 2 := by
            rw [abs_le]; constructor <;> linarith
          have hnum : |E_j h * (Xj + kingmanU j (xPt t) - 2 * Xj1) -
              2 * kingmanU j (xPt t) * D_t h| ≤ 2 * (|E_j h| + |D_t h|) := by
            calc _ ≤ |E_j h * (Xj + kingmanU j (xPt t) - 2 * Xj1)| +
                    |2 * kingmanU j (xPt t) * D_t h| := abs_sub _ _
              _ = |E_j h| * |Xj + kingmanU j (xPt t) - 2 * Xj1| +
                    (2 * kingmanU j (xPt t)) * |D_t h| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * kingmanU j (xPt t))]
              _ ≤ |E_j h| * 2 + 2 * |D_t h| :=
                  add_le_add (mul_le_mul_of_nonneg_left hcoeff1 (abs_nonneg _))
                    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
              _ = 2 * (|E_j h| + |D_t h|) := by ring
          have hxsq : δ ^ 2 ≤ (xPt t) ^ 2 := pow_le_pow_left₀ hδ0.le hxt_mem.1 2
          calc |E_j h * (Xj + kingmanU j (xPt t) - 2 * Xj1) - 2 * kingmanU j (xPt t) * D_t h| /
                (xPt t) ^ 2
              ≤ (2 * (|E_j h| + |D_t h|)) / (xPt t) ^ 2 :=
                div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ ≤ (2 * (|E_j h| + |D_t h|)) / δ ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ0) hxsq
            _ = L * (|E_j h| + |D_t h|) := by dsimp only [L]; ring
        -- Combine hA, hB, and hmvt by triangle inequality.
        have htri : |μ_t h - δ_u| ≤
            |μ_t h - ((Xj ^ 2 - 2 * Xj * Xj1) / (xPt t) ^ 2) / ((n + 1 : ℕ) : ℝ)| +
            |((Xj ^ 2 - 2 * Xj * Xj1) / (xPt t) ^ 2 - (-v (xPt t))) / ((n + 1 : ℕ) : ℝ)| +
            |(-v (xPt t)) / ((n + 1 : ℕ) : ℝ) - δ_u| := by
          have heq : μ_t h - δ_u =
              (μ_t h - ((Xj ^ 2 - 2 * Xj * Xj1) / (xPt t) ^ 2) / ((n + 1 : ℕ) : ℝ)) +
              (((Xj ^ 2 - 2 * Xj * Xj1) / (xPt t) ^ 2 - (-v (xPt t))) / ((n + 1 : ℕ) : ℝ)) +
              ((-v (xPt t)) / ((n + 1 : ℕ) : ℝ) - δ_u) := by ring
          rw [heq]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have hB' : |((Xj ^ 2 - 2 * Xj * Xj1) / (xPt t) ^ 2 - (-v (xPt t))) / ((n + 1 : ℕ) : ℝ)| ≤
            L * (|E_j h| + |D_t h|) / ((n + 1 : ℕ) : ℝ) := by
          rw [abs_div, abs_of_pos hn_pos]
          exact div_le_div_of_nonneg_right hB hn_pos.le
        have hmvt' : |(-v (xPt t)) / ((n + 1 : ℕ) : ℝ) - δ_u| ≤ ρ / ((n + 1 : ℕ) : ℝ) := by
          rwa [abs_sub_comm]
        have hsum := htri.trans (add_le_add (add_le_add hA hB') hmvt')
        have hrhs : (6 / δ) / ((n + 1 : ℕ) : ℝ) ^ 2 +
            L * (|E_j h| + |D_t h|) / ((n + 1 : ℕ) : ℝ) + ρ / ((n + 1 : ℕ) : ℝ) =
            (L * (|E_j h| + |D_t h|) + ρ + (6 / δ) / ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
          field_simp [hn_pos.ne']; ring
        linarith
      -- Apply `sq_add_le_weighted` with `m = n + 1` to `E[(D_t + (μ_t - δ_u))^2]`.
      have hsq_step : kingmanExp n (fun h => (D_t h + (μ_t h - δ_u)) ^ 2) ≤
          (1 + 1 / ((n + 1 : ℕ) : ℝ)) * a t +
            (24 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * a t +
            (24 * L ^ 2 * η_prev + 6 * ρ ^ 2 + 6 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ)) /
              ((n + 1 : ℕ) : ℝ) := by
        have hpt : ∀ h, (D_t h + (μ_t h - δ_u)) ^ 2 ≤
            (1 + 1 / ((n + 1 : ℕ) : ℝ)) * (D_t h) ^ 2 +
              (24 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * (D_t h) ^ 2 +
              (24 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * (E_j h) ^ 2 +
              (6 * ρ ^ 2 + 6 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
          intro h
          have h1 := sq_add_le_weighted (a := D_t h) (b := μ_t h - δ_u) (m := ((n + 1 : ℕ) : ℝ))
            hn_pos
          have h2 : (μ_t h - δ_u) ^ 2 ≤
              (L * (|E_j h| + |D_t h|) + ρ + (6 / δ) / ((n + 1 : ℕ) : ℝ)) ^ 2 /
                ((n + 1 : ℕ) : ℝ) ^ 2 := by
            have hd := hdrift h
            have := pow_le_pow_left₀ (abs_nonneg _) hd 2
            rwa [sq_abs, div_pow] at this
          have h3 : (L * (|E_j h| + |D_t h|) + ρ + (6 / δ) / ((n + 1 : ℕ) : ℝ)) ^ 2 ≤
              3 * (2 * L ^ 2 * ((E_j h) ^ 2 + (D_t h) ^ 2)) +
                3 * ρ ^ 2 + 3 * ((6 / δ) / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
            have h3a := sq_add3_le (L * (|E_j h| + |D_t h|)) ρ ((6 / δ) / ((n + 1 : ℕ) : ℝ))
            have h3b : (L * (|E_j h| + |D_t h|)) ^ 2 ≤ 2 * L ^ 2 * ((E_j h) ^ 2 + (D_t h) ^ 2) := by
              have h2ab : (|E_j h| + |D_t h|) ^ 2 ≤ 2 * ((E_j h) ^ 2 + (D_t h) ^ 2) := by
                have := sq_add2_le |E_j h| |D_t h|
                rwa [sq_abs, sq_abs] at this
              rw [mul_pow]
              have := mul_le_mul_of_nonneg_left h2ab (sq_nonneg L)
              linarith
            linarith
          have h4 : (((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤
              2 / ((n + 1 : ℕ) : ℝ) := by
            have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
            rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos, sq]
            have hmul : (((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) ≤
                (2 * ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
            linarith
          have h5 : (((n + 1 : ℕ) : ℝ) + 1) * (μ_t h - δ_u) ^ 2 ≤
              (2 / ((n + 1 : ℕ) : ℝ)) *
                (6 * L ^ 2 * ((E_j h) ^ 2 + (D_t h) ^ 2) +
                  3 * ρ ^ 2 + 3 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
            have hnn3 : 0 ≤ 6 * L ^ 2 * ((E_j h) ^ 2 + (D_t h) ^ 2) +
                3 * ρ ^ 2 + 3 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
            calc (((n + 1 : ℕ) : ℝ) + 1) * (μ_t h - δ_u) ^ 2
                ≤ (((n + 1 : ℕ) : ℝ) + 1) *
                    ((6 * L ^ 2 * ((E_j h) ^ 2 + (D_t h) ^ 2) +
                      3 * ρ ^ 2 + 3 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) /
                      ((n + 1 : ℕ) : ℝ) ^ 2) := by
                  refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
                  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
                  have h3eq : 3 * (2 * L ^ 2 * ((E_j h) ^ 2 + (D_t h) ^ 2)) + 3 * ρ ^ 2 +
                      3 * ((6 / δ) / ((n + 1 : ℕ) : ℝ)) ^ 2 =
                      6 * L ^ 2 * ((E_j h) ^ 2 + (D_t h) ^ 2) + 3 * ρ ^ 2 +
                        3 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
                  linarith
              _ = ((((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) ^ 2) *
                    (6 * L ^ 2 * ((E_j h) ^ 2 + (D_t h) ^ 2) +
                      3 * ρ ^ 2 + 3 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right h4 hnn3
          have h6 : (2 / ((n + 1 : ℕ) : ℝ)) * (3 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) ≤
              6 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
            have : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hge1
            have heq : (2 / ((n + 1 : ℕ) : ℝ)) * (3 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) =
                (6 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                  (1 / ((n + 1 : ℕ) : ℝ)) := by ring
            rw [heq]
            exact mul_le_of_le_one_right (by positivity) this
          have h7 : (2 / ((n + 1 : ℕ) : ℝ)) * (6 * L ^ 2 * ((E_j h) ^ 2 + (D_t h) ^ 2)) ≤
              (24 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * (D_t h) ^ 2 +
                (24 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * (E_j h) ^ 2 := by
            have hnnD : 0 ≤ (12 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * (D_t h) ^ 2 := by positivity
            have hnnE : 0 ≤ (12 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * (E_j h) ^ 2 := by positivity
            have heq7 : (2 / ((n + 1 : ℕ) : ℝ)) * (6 * L ^ 2 * ((E_j h) ^ 2 + (D_t h) ^ 2)) =
                (12 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * (D_t h) ^ 2 +
                  (12 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * (E_j h) ^ 2 := by ring
            have heq7b : (24 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * (D_t h) ^ 2 +
                (24 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * (E_j h) ^ 2 =
                2 * ((12 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * (D_t h) ^ 2) +
                  2 * ((12 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * (E_j h) ^ 2) := by ring
            linarith
          have h8 : (2 / ((n + 1 : ℕ) : ℝ)) * (3 * ρ ^ 2) = 6 * ρ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
            ring
          have h9 : (6 * ρ ^ 2 + 6 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) =
              6 * ρ ^ 2 / ((n + 1 : ℕ) : ℝ) +
                6 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by ring
          linarith
        have hexp := kingmanExp_mono n hpt
        rw [kingmanExp_add, kingmanExp_add, kingmanExp_add, kingmanExp_const_mul,
          kingmanExp_const_mul, kingmanExp_const_mul, kingmanExp_const] at hexp
        have hat : kingmanExp n (fun h => (D_t h) ^ 2) = a t := by simp [a, ht, D_t]
        have hej : kingmanExp n (fun h => (E_j h) ^ 2) ≤ η_prev := hN_prev n hn_prev t ht hδ_t
        rw [hat] at hexp
        have hmul_ej : (24 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * kingmanExp n (fun h => (E_j h) ^ 2) ≤
            (24 * L ^ 2 * η_prev) / ((n + 1 : ℕ) : ℝ) := by
          have : (24 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * η_prev =
              (24 * L ^ 2 * η_prev) / ((n + 1 : ℕ) : ℝ) := by ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left hej (by positivity)
        have hcomb : (24 * L ^ 2 * η_prev) / ((n + 1 : ℕ) : ℝ) +
            (6 * ρ ^ 2 + 6 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) =
            (24 * L ^ 2 * η_prev + 6 * ρ ^ 2 + 6 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ)) /
              ((n + 1 : ℕ) : ℝ) := by ring
        linarith
      -- Combine `hdecomp`, `hsq_step`, `hvar`.
      have hK_eq : (1 + 1 / ((n + 1 : ℕ) : ℝ)) * a t + (24 * L ^ 2 / ((n + 1 : ℕ) : ℝ)) * a t =
          (1 + K / ((n + 1 : ℕ) : ℝ)) * a t := by dsimp only [K]; ring
      have hβ_eq : (24 * L ^ 2 * η_prev + 6 * ρ ^ 2 + 6 * (6 / δ) ^ 2 / ((n + 1 : ℕ) : ℝ)) /
            ((n + 1 : ℕ) : ℝ) + 4 / ((n + 1 : ℕ) : ℝ) ^ 2 = β := by
        dsimp only [β, C_err]; field_simp [hn_pos.ne']; ring
      linarith
    -- Apply `discrete_gronwall` on `0..T`.
    have hgron := discrete_gronwall (a := a) (α := K / ((n + 1 : ℕ) : ℝ)) (β := β) (T := T)
      (by positivity) hβ_nn ha0 hstep
    intro t ht hδt
    have htT : t ≤ T := hT_iff t ht hδt
    have h1 := hgron t htT
    simp only [a, ht, dite_true] at h1
    have hT_r : (T : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show T ≤ n + 1 by omega)
    have hexp_le : Real.exp (K / ((n + 1 : ℕ) : ℝ) * (T : ℝ)) ≤ Real.exp K := by
      apply Real.exp_le_exp.mpr
      have : K / ((n + 1 : ℕ) : ℝ) * (T : ℝ) ≤ K / ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hT_r (by positivity)
      rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
    have hTβ : (T : ℝ) * β ≤ 24 * L ^ 2 * η_prev + 6 * ρ ^ 2 + C_err / ((n + 1 : ℕ) : ℝ) := by
      have : (T : ℝ) * β ≤ ((n + 1 : ℕ) : ℝ) * β := mul_le_mul_of_nonneg_right hT_r hβ_nn
      dsimp only [β] at this
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    have hterm1 : Real.exp K * (24 * L ^ 2 * η_prev) ≤ η / 3 := by
      dsimp only [η_prev]
      have hpos1 : 0 < 24 * L ^ 2 + 1 := by positivity
      have h1' : 24 * L ^ 2 ≤ 24 * L ^ 2 + 1 := by linarith
      have : Real.exp K * (24 * L ^ 2 * (η / (3 * Real.exp K * (24 * L ^ 2 + 1)))) ≤
          Real.exp K * ((24 * L ^ 2 + 1) * (η / (3 * Real.exp K * (24 * L ^ 2 + 1)))) := by
        gcongr
      have heq : Real.exp K * ((24 * L ^ 2 + 1) * (η / (3 * Real.exp K * (24 * L ^ 2 + 1)))) =
          η / 3 := by field_simp [hE0.ne', hpos1.ne']
      linarith
    have hterm2 : Real.exp K * (6 * ρ ^ 2) ≤ η / 3 := by
      dsimp only [ρ]
      rw [Real.sq_sqrt (by positivity)]
      have : Real.exp K * (6 * (η / (18 * Real.exp K))) = η / 3 := by
        field_simp [hE0.ne']; ring
      linarith
    have hterm3 : Real.exp K * (C_err / ((n + 1 : ℕ) : ℝ)) ≤ η / 3 := by
      have h3' : 3 * Real.exp K * C_err / η < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := (div_lt_iff₀ hη).mp h3'
      rw [mul_div_assoc', div_le_iff₀ hn_pos]
      linarith
    calc kingmanExp n _ ≤ Real.exp (K / ((n + 1 : ℕ) : ℝ) * (T : ℝ)) * ((T : ℝ) * β) := h1
      _ ≤ Real.exp K * (24 * L ^ 2 * η_prev + 6 * ρ ^ 2 + C_err / ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul hexp_le hTβ (mul_nonneg (Nat.cast_nonneg T) hβ_nn) hE0.le
      _ ≤ η / 3 + η / 3 + η / 3 := by
          rw [mul_add, mul_add]
          exact add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = η := by ring

/-! ### Part 3E: Martingale concentration, Riemann sum, and `kingman_rootHorton` -/

/-- Riemann sum approximation of $\int_\delta^1 (u_j(x)/x)^2\,dx$ over the main steps $t < T$. -/
private lemma riemann_sum_kingmanU_approx {j n : ℕ} (hj : 1 ≤ j) {δ γ r_f : ℝ}
    (hδ0 : 0 < δ) (hγ : 0 < γ) (hr_f : 0 < r_f)
    (huc_f : ∀ x ∈ Set.Icc δ 1, ∀ y ∈ Set.Icc δ 1, dist x y < r_f →
      dist ((kingmanU j x / x) ^ 2) ((kingmanU j y / y) ^ 2) < γ / 12)
    (hN1 : 1 / r_f < ((n + 1 : ℕ) : ℝ)) (hN2 : 12 / γ < ((n + 1 : ℕ) : ℝ))
    (hceil_le : Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) ≤ n + 1)
    (hceil_ge2 : 2 ≤ Nat.ceil (δ * ((n + 1 : ℕ) : ℝ))) :
    |(∑ t ∈ Finset.univ.filter
          (fun t : Fin n => t.val < n + 1 - Nat.ceil (δ * ((n + 1 : ℕ) : ℝ))),
        (kingmanU j (((n - t.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) /
          (((n - t.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) ^ 2) / ((n + 1 : ℕ) : ℝ) -
      ∫ x in δ..1, (kingmanU j x / x) ^ 2| ≤ γ / 6 := by
  let f : ℝ → ℝ := fun x => (kingmanU j x / x) ^ 2
  let T : ℕ := n + 1 - Nat.ceil (δ * ((n + 1 : ℕ) : ℝ))
  let xPt : ℕ → ℝ := fun t => ((n - t + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  let mainIdx : Finset (Fin n) := Finset.univ.filter fun t : Fin n => t.val < T
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hT_le : T ≤ n := by dsimp only [T]; omega
  have hf_cont : ContinuousOn f (Set.Icc δ 1) :=
    ((kingmanU_continuousOn j hδ0).div continuousOn_id
      (fun x hx => (lt_of_lt_of_le hδ0 (Set.mem_Icc.mp hx).1).ne')).pow 2
  have hinv_lt_rf : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < r_f := by
    rw [div_lt_iff₀ hn_pos]; linarith [(div_lt_iff₀ hr_f).mp hN1]
  have hsub_int : ∀ m ≤ T,
      ∫ x in xPt m..1, f x =
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < m),
          ∫ x in xPt (t.val + 1)..xPt t.val, f x := by
    intro m
    induction m with
    | zero =>
      intro _
      have : Finset.univ.filter (fun t : Fin n => t.val < 0) = ∅ := by ext t; simp
      rw [this, Finset.sum_empty]
      have hx0 : xPt 0 = 1 := by
        dsimp only [xPt]; rw [Nat.sub_zero, div_self hn_pos.ne']
      rw [hx0, intervalIntegral.integral_same]
    | succ m ihm =>
      intro hm
      let tFin : Fin n := ⟨m, by omega⟩
      have hfilt : Finset.univ.filter (fun t : Fin n => t.val < m + 1) =
          insert tFin (Finset.univ.filter (fun t : Fin n => t.val < m)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, tFin]; omega
      rw [hfilt, Finset.sum_insert (by simp [tFin]), ← ihm (by omega)]
      have hxm_ge : δ ≤ xPt m := by
        rw [le_div_iff₀ hn_pos]
        have h1 : Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) ≤ n - m + 1 := by dsimp only [T] at hm; omega
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      have hxm1_ge : δ ≤ xPt (m + 1) := by
        rw [le_div_iff₀ hn_pos]
        have h1 : Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) ≤ n - (m + 1) + 1 := by
          dsimp only [T] at hm; omega
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      have hint1 : IntervalIntegrable f volume (xPt (m + 1)) (xPt m) := by
        refine (hf_cont.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le (by
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          exact_mod_cast (show n - (m + 1) + 1 ≤ n - m + 1 by omega))]
        exact fun x hx => ⟨hxm1_ge.trans hx.1, hx.2.trans ((div_le_one hn_pos).mpr
          (by exact_mod_cast (show n - m + 1 ≤ n + 1 by omega)))⟩
      have hint2 : IntervalIntegrable f volume (xPt m) 1 := by
        refine (hf_cont.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le ((div_le_one hn_pos).mpr
          (by exact_mod_cast (show n - m + 1 ≤ n + 1 by omega)))]
        exact fun x hx => ⟨hxm_ge.trans hx.1, hx.2⟩
      exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hxT_ge : δ ≤ xPt T := by
    rw [le_div_iff₀ hn_pos]
    have h1 : Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) = n - T + 1 := by dsimp only [T]; omega
    rw [← h1]; exact Nat.le_ceil _
  have hxT_le : xPt T ≤ 1 := (div_le_one hn_pos).mpr
    (by exact_mod_cast (show n - T + 1 ≤ n + 1 by omega))
  have hsplit_int : ∫ x in δ..1, f x =
      (∫ x in δ..xPt T, f x) + ∑ t ∈ mainIdx, ∫ x in xPt (t.val + 1)..xPt t.val, f x := by
    rw [← hsub_int T le_rfl]
    have h1 : IntervalIntegrable f volume δ (xPt T) := by
      refine (hf_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hxT_ge]; exact fun x hx => ⟨hx.1, hx.2.trans hxT_le⟩
    have h2 : IntervalIntegrable f volume (xPt T) 1 := by
      refine (hf_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hxT_le]; exact fun x hx => ⟨hxT_ge.trans hx.1, hx.2⟩
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hsliver : |∫ x in δ..xPt T, f x| ≤ γ / 12 := by
    have hxT_sub : xPt T - δ ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      have h1 : ((n - T + 1 : ℕ) : ℝ) = (Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) : ℝ) := by
        exact_mod_cast (show n - T + 1 = Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) by dsimp only [T]; omega)
      have h2 : (Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) : ℝ) < δ * ((n + 1 : ℕ) : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      dsimp only [xPt]; rw [h1, sub_le_iff_le_add]
      rw [div_le_iff₀ hn_pos]; field_simp [hn_pos.ne']; linarith
    have hf_le1 : ∀ x ∈ Set.uIoc δ (xPt T), ‖f x‖ ≤ 1 := by
      intro x hx
      rw [Set.uIoc_of_le hxT_ge] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hδ0 hx.1.le
      have hx1 : x ≤ 1 := hx.2.trans hxT_le
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : kingmanU j x / x ≤ 1 := (div_le_one hx0).mpr (kingmanU_le_self hj hx0 hx1)
      have hnn : 0 ≤ kingmanU j x / x := div_nonneg (kingmanU_nonneg j hx0 hx1) hx0.le
      rw [← one_pow 2]
      exact pow_le_pow_left₀ hnn hle 2
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hf_le1
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hxT_ge)] at hnorm
    have h12 : 1 / ((n + 1 : ℕ) : ℝ) ≤ γ / 12 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      linarith [(div_lt_iff₀ hγ).mp hN2]
    linarith
  have hsub_err : ∀ t ∈ mainIdx,
      |f (xPt t.val) / ((n + 1 : ℕ) : ℝ) - ∫ x in xPt (t.val + 1)..xPt t.val, f x| ≤
        (γ / 12) / ((n + 1 : ℕ) : ℝ) := by
    intro t ht_mem
    have htT : t.val < T := (Finset.mem_filter.mp ht_mem).2
    have hxt_ge : δ ≤ xPt t.val := by
      rw [le_div_iff₀ hn_pos]
      have h1 : Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) ≤ n - t.val + 1 := by dsimp only [T] at htT; omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    have hxt1_ge : δ ≤ xPt (t.val + 1) := by
      rw [le_div_iff₀ hn_pos]
      have h1 : Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) ≤ n - (t.val + 1) + 1 := by
        dsimp only [T] at htT; omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    have hxt_le : xPt t.val ≤ 1 := (div_le_one hn_pos).mpr
      (by exact_mod_cast (show n - t.val + 1 ≤ n + 1 by omega))
    have hlen : xPt t.val - xPt (t.val + 1) = 1 / ((n + 1 : ℕ) : ℝ) := by
      dsimp only [xPt]
      have hsub : ((n - t.val + 1 : ℕ) : ℝ) = ((n - (t.val + 1) + 1 : ℕ) : ℝ) + 1 := by
        have : n - t.val + 1 = (n - (t.val + 1) + 1) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hsub]; ring
    have hconst_int : f (xPt t.val) / ((n + 1 : ℕ) : ℝ) =
        ∫ _x in xPt (t.val + 1)..xPt t.val, f (xPt t.val) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]; ring
    rw [hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const
      ((hf_cont.mono (by
        rw [Set.uIcc_of_le (by linarith [one_div_pos.mpr hn_pos])]
        exact fun x hx => ⟨hxt1_ge.trans hx.1, hx.2.trans hxt_le⟩)).intervalIntegrable)]
    have hbd : ∀ x ∈ Set.uIoc (xPt (t.val + 1)) (xPt t.val),
        ‖f (xPt t.val) - f x‖ ≤ γ / 12 := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith [one_div_pos.mpr hn_pos])] at hx
      have hx_icc : x ∈ Set.Icc δ 1 := ⟨hxt1_ge.trans hx.1.le, hx.2.trans hxt_le⟩
      have hdist : dist (xPt t.val) x < r_f := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
        linarith [hx.1]
      simpa [Real.dist_eq] using (huc_f (xPt t.val) ⟨hxt_ge, hxt_le⟩ x hx_icc hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, hlen, abs_of_pos (one_div_pos.mpr hn_pos), mul_one_div] at hnorm
    exact hnorm
  change |(∑ t ∈ mainIdx, f (xPt t.val)) / ((n + 1 : ℕ) : ℝ) - ∫ x in δ..1, f x| ≤ γ / 6
  rw [hsplit_int, Finset.sum_div]
  have hdiff_eq : (∑ t ∈ mainIdx, f (xPt t.val) / ((n + 1 : ℕ) : ℝ)) -
      ((∫ x in δ..xPt T, f x) + ∑ t ∈ mainIdx, ∫ x in xPt (t.val + 1)..xPt t.val, f x) =
      (∑ t ∈ mainIdx, (f (xPt t.val) / ((n + 1 : ℕ) : ℝ) -
        ∫ x in xPt (t.val + 1)..xPt t.val, f x)) - ∫ x in δ..xPt T, f x := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hdiff_eq]
  have hcard_main : (mainIdx.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    have : mainIdx.card ≤ n := by
      calc mainIdx.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    exact_mod_cast (show mainIdx.card ≤ n + 1 by omega)
  have hsum_err : |∑ t ∈ mainIdx, (f (xPt t.val) / ((n + 1 : ℕ) : ℝ) -
      ∫ x in xPt (t.val + 1)..xPt t.val, f x)| ≤ γ / 12 := by
    calc _ ≤ ∑ t ∈ mainIdx, |f (xPt t.val) / ((n + 1 : ℕ) : ℝ) -
            ∫ x in xPt (t.val + 1)..xPt t.val, f x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ mainIdx, ((γ / 12) / ((n + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hsub_err
      _ = (mainIdx.card : ℝ) * ((γ / 12) / ((n + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n + 1 : ℕ) : ℝ) * ((γ / 12) / ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_main (by positivity)
      _ = γ / 12 := mul_div_cancel₀ _ hn_pos.ne'
  calc _ ≤ |∑ t ∈ mainIdx, (f (xPt t.val) / ((n + 1 : ℕ) : ℝ) -
            ∫ x in xPt (t.val + 1)..xPt t.val, f x)| + |∫ x in δ..xPt T, f x| := abs_sub _ _
    _ ≤ γ / 12 + γ / 12 := add_le_add hsum_err hsliver
    _ = γ / 6 := by ring

/-- Concentration in probability of `kingmanFraction j` around `kingmanC j`. -/
private lemma kingmanFraction_concentrates (j : ℕ) (hj : 1 ≤ j) :
    Concentrates (fun n => randomJoining (n + 1))
      (fun _ h => kingmanFraction j h) (kingmanC j) := by
  intro ε hε
  -- By Markov's inequality, it suffices to show `kingmanExp n (|kingmanFraction j - c j|) → 0`.
  suffices hL1 : Tendsto (fun n => kingmanExp n (fun h => |kingmanFraction j h - kingmanC j|))
      atTop (𝓝 0) by
    have hdiv : Tendsto (fun n => ENNReal.ofReal
        (kingmanExp n (fun h => |kingmanFraction j h - kingmanC j|) / ε)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => kingmanExp n (fun h => |kingmanFraction j h - kingmanC j|) / ε)
          atTop (𝓝 (0 / ε)) := hL1.div_const ε
      rw [zero_div] at h1
      have h0 : Tendsto (fun x : ℝ => ENNReal.ofReal x) (𝓝 0) (𝓝 0) := by
        simpa [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.tendsto 0
      exact h0.comp h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv (fun _ => bot_le) ?_
    intro n
    exact randomJoining_markov n (fun h => kingmanFraction j h - kingmanC j) hε
  -- Show for every `γ > 0`, eventually `kingmanExp n |kingmanFraction j - kingmanC j| ≤ γ`.
  rw [Metric.tendsto_atTop]
  intro γ hγ
  have hγ2 : 0 < γ / 2 := by positivity
  let δ : ℝ := min (γ / 12) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδ_le : δ ≤ γ / 12 := min_le_left _ _
  -- Uniform continuity of `f(x) = (kingmanU j x / x)^2` on `[δ, 1]`.
  let f : ℝ → ℝ := fun x => (kingmanU j x / x) ^ 2
  have hf_cont : ContinuousOn f (Set.Icc δ 1) :=
    ((kingmanU_continuousOn j hδ0).div continuousOn_id
      (fun x hx => (lt_of_lt_of_le hδ0 (Set.mem_Icc.mp hx).1).ne')).pow 2
  have hf_uc := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf_cont)
  obtain ⟨r_f, hr_f, huc_f⟩ := hf_uc (γ / 12) (by positivity)
  -- `L^2` convergence of `countGe j / (n + 1)` to `kingmanU j` on `[δ, 1]`.
  let η : ℝ := (γ * δ ^ 2 / 48) ^ 2
  have hη : 0 < η := by positivity
  obtain ⟨N_L2, hN_L2⟩ := kingman_L2_convergence j hj hδ0 hδ1 η hη
  -- Pick `N` large enough for all small error terms.
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / r_f)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (12 / γ)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (48 / (δ * γ))
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt (144 / γ ^ 2)
  obtain ⟨N₅, hN₅⟩ := exists_nat_gt (2 / δ)
  refine ⟨max (max (max N_L2 N₁) (max N₂ N₃)) (max N₄ N₅), fun n hn => ?_⟩
  have hn_L2 : N_L2 ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hn1 : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr
    (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hn)
  have hn2 : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr
    (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hn)
  have hn3 : (N₃ : ℝ) ≤ n := Nat.cast_le.mpr
    (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hn)
  have hn4 : (N₄ : ℝ) ≤ n :=
    Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hn5 : (N₅ : ℝ) ≤ n :=
    Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (kingmanExp_nonneg n fun _ => abs_nonneg _)]
  -- Cut-off index `T = n + 1 - ⌈δ (n + 1)⌉`.
  let T : ℕ := n + 1 - Nat.ceil (δ * ((n + 1 : ℕ) : ℝ))
  have hceil_le : Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) ≤ n + 1 := Nat.ceil_le.mpr (by nlinarith)
  have hceil_ge2 : 2 ≤ Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) := by
    have h2r : (2 : ℝ) < δ * ((n + 1 : ℕ) : ℝ) := by
      have : 2 / δ < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := (div_lt_iff₀ hδ0).mp this; linarith
    have h2le : (2 : ℝ) ≤ (Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) : ℝ) :=
      h2r.le.trans (Nat.le_ceil _)
    exact_mod_cast h2le
  have hT_le : T ≤ n := by dsimp only [T]; omega
  let xPt : ℕ → ℝ := fun t => ((n - t + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  -- For each step `t : Fin n`, let `I_t = mergeBothGe j h t` and `p_t = C(countGe j, 2) / C(k, 2)`.
  let I : Fin n → RankedHistory (n + 1) → ℝ := fun t h => (mergeBothGe j h t : ℝ)
  let pCond : Fin n → RankedHistory (n + 1) → ℝ := fun t h =>
    (((countGe j h t.val (Nat.le_of_lt t.isLt)).choose 2 : ℕ) : ℝ) /
      (((n - t.val + 1).choose 2 : ℕ) : ℝ)
  let mainIdx : Finset (Fin n) := Finset.univ.filter fun t : Fin n => t.val < T
  let tailIdx : Finset (Fin n) := Finset.univ.filter fun t : Fin n => T ≤ t.val
  -- 1. Martingale sum `M = (1/(n+1)) ∑_{t ∈ mainIdx} (I t - pCond t)` has `E[M^2] ≤ 1/(n+1)`.
  have hM_sq : kingmanExp n (fun h =>
      ((∑ t ∈ mainIdx, (I t h - pCond t h)) / ((n + 1 : ℕ) : ℝ)) ^ 2) ≤
      1 / ((n + 1 : ℕ) : ℝ) := by
    -- Helper: conditional expectation of `I t` given `h` off `t` is `pCond t`.
    have hcond_I : ∀ (t : Fin n) (Y : RankedHistory (n + 1) → ℝ),
        (∀ h₁ h₂ : RankedHistory (n + 1),
          (∀ s : Fin n, s.val < t.val → h₁ s = h₂ s) → Y h₁ = Y h₂) →
        kingmanExp n (fun h => Y h * (I t h - pCond t h)) = 0 := by
      intro t Y hY
      let Z : RankedHistory (n + 1) → LineagePair (n + 1 - t.val) → ℝ := fun h p =>
        let p' : LineagePair (n - t.val + 1) := cast (congrArg LineagePair (by omega)) p
        let ne := Finset.card_pos.mp (show 0 < p'.val.card by simp [p'.property])
        let f := forestAt h t.val (Nat.le_of_lt t.isLt)
        if j ≤ hortonOrder (f (p'.val.min' ne)) ∧ j ≤ hortonOrder (f (p'.val.max' ne))
        then 1 else 0
      have hIZ : ∀ h, I t h = Z h (h t) := fun h => by
        dsimp only [I, Z, mergeBothGe]; split_ifs <;> simp
      have hZ_avg : ∀ h,
          (∑ p : LineagePair (n + 1 - t.val), Z h p) / ((n + 1 - t.val).choose 2 : ℝ) =
            pCond t h := by
        intro h
        have hdim : n + 1 - t.val = n - t.val + 1 := by omega
        let eCast : LineagePair (n + 1 - t.val) ≃ LineagePair (n - t.val + 1) :=
          Equiv.cast (congrArg LineagePair hdim)
        have hsum_eq : ∑ p : LineagePair (n + 1 - t.val), Z h p =
            ∑ p' : LineagePair (n - t.val + 1),
              let ne := Finset.card_pos.mp (show 0 < p'.val.card by simp [p'.property])
              let f := forestAt h t.val (Nat.le_of_lt t.isLt)
              if j ≤ hortonOrder (f (p'.val.min' ne)) ∧ j ≤ hortonOrder (f (p'.val.max' ne))
              then (1 : ℝ) else 0 :=
          (Equiv.sum_comp eCast.symm _).symm.trans (Finset.sum_congr rfl fun p' _ => by
            have hinv : cast (congrArg LineagePair (by omega)) (eCast.symm p') = p' :=
              eCast.apply_symm_apply p'
            simp only [Z, hinv])
        rw [hsum_eq, hdim, sum_pair_both_pred (fun i => j ≤ hortonOrder (forestAt h t.val _ i))]
        rfl
      have hrew : ∀ h, Y h * (I t h - pCond t h) = Y h * Z h (h t) - Y h * pCond t h := fun h => by
        rw [hIZ h]; ring
      simp_rw [hrew]
      rw [kingmanExp_sub]
      rw [kingmanExp_cond_step n t Y
        (fun h₁ h₂ hne => hY h₁ h₂ fun s hs => hne s (fun heq => by subst heq; exact hs.ne rfl))
        Z (fun h₁ h₂ hne p => by
          have hf := forestAt_depends_only_prefix t.val (Nat.le_of_lt t.isLt)
            (fun s hs => hne s (fun heq => by subst heq; exact hs.ne rfl))
          simp only [Z, hf])]
      simp_rw [hZ_avg]
      exact sub_self _
    -- Prove `E[(∑_{t < m} (I t - pCond t))^2] ≤ m` by induction on `m ≤ n`.
    have horth_sum : ∀ m ≤ n,
        kingmanExp n (fun h =>
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < m), (I t h - pCond t h)) ^ 2) ≤
          (m : ℝ) := by
      intro m
      induction m with
      | zero =>
        intro _
        have : Finset.univ.filter (fun t : Fin n => t.val < 0) = ∅ := by ext t; simp
        rw [this]; simp [kingmanExp_const]
      | succ m ihm =>
        intro hm
        let tFin : Fin n := ⟨m, by omega⟩
        have hfilt : Finset.univ.filter (fun t : Fin n => t.val < m + 1) =
            insert tFin (Finset.univ.filter (fun t : Fin n => t.val < m)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, tFin]; omega
        rw [hfilt]
        have hnotmem : tFin ∉ Finset.univ.filter (fun t : Fin n => t.val < m) := by simp [tFin]
        have hexp : ∀ h,
            (∑ t ∈ insert tFin (Finset.univ.filter (fun t : Fin n => t.val < m)),
                (I t h - pCond t h)) ^ 2 =
              (∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < m), (I t h - pCond t h)) ^ 2 +
              2 * ((∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < m), (I t h - pCond t h)) *
                (I tFin h - pCond tFin h)) +
              (I tFin h - pCond tFin h) ^ 2 := by
          intro h; rw [Finset.sum_insert hnotmem]; ring
        simp_rw [hexp]
        rw [kingmanExp_add, kingmanExp_add, kingmanExp_const_mul]
        have hcross : kingmanExp n (fun h =>
            (∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < m), (I t h - pCond t h)) *
              (I tFin h - pCond tFin h)) = 0 := by
          refine hcond_I tFin _ fun h₁ h₂ hpre => Finset.sum_congr rfl fun s hs => ?_
          have hsm : s.val < m := (Finset.mem_filter.mp hs).2
          have hf := forestAt_depends_only_prefix s.val (Nat.le_of_lt s.isLt)
            (fun r hr => hpre r (by dsimp only [tFin]; omega))
          have hhs : h₁ s = h₂ s := hpre s hsm
          simp only [I, pCond, mergeBothGe, countGe, hf, hhs]
        have hterm_le : kingmanExp n (fun h => (I tFin h - pCond tFin h) ^ 2) ≤ 1 := by
          rw [← kingmanExp_const n 1]
          refine kingmanExp_mono n fun h => ?_
          have hI_bd : 0 ≤ I tFin h ∧ I tFin h ≤ 1 := by
            dsimp only [I, mergeBothGe]; split_ifs <;> norm_num
          have hp_bd : 0 ≤ pCond tFin h ∧ pCond tFin h ≤ 1 := by
            have hchpos : (0 : ℝ) < ((n - m + 1).choose 2 : ℝ) := by
              exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n - m + 1)
            refine ⟨by positivity, (div_le_one hchpos).mpr ?_⟩
            exact_mod_cast Nat.choose_le_choose 2 (by
              calc countGe j h m (by omega) ≤ (Finset.univ : Finset (Fin (n - m + 1))).card :=
                    Finset.card_le_univ _
                _ = n - m + 1 := by simp)
          nlinarith
        rw [hcross, mul_zero, add_zero]
        have := ihm (by omega)
        push_cast; linarith
    have h1 := horth_sum T hT_le
    have hdiv : ∀ h, ((∑ t ∈ mainIdx, (I t h - pCond t h)) / ((n + 1 : ℕ) : ℝ)) ^ 2 =
        (1 / ((n + 1 : ℕ) : ℝ) ^ 2) * (∑ t ∈ mainIdx, (I t h - pCond t h)) ^ 2 := fun h => by
      rw [div_pow]; ring
    simp_rw [hdiv]
    rw [kingmanExp_const_mul]
    have hT_le_n1 : (T : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show T ≤ n + 1 by omega)
    calc (1 / ((n + 1 : ℕ) : ℝ) ^ 2) * kingmanExp n _
        ≤ (1 / ((n + 1 : ℕ) : ℝ) ^ 2) * (T : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (1 / ((n + 1 : ℕ) : ℝ) ^ 2) * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hT_le_n1 (by positivity)
      _ = 1 / ((n + 1 : ℕ) : ℝ) := by field_simp [hn_pos.ne']
  -- Convert `L^2` martingale bound to `L^1`: `E|M| ≤ γ / 6`.
  have hM_L1 : kingmanExp n (fun h =>
      |(∑ t ∈ mainIdx, (I t h - pCond t h)) / ((n + 1 : ℕ) : ℝ)|) ≤ γ / 6 := by
    have hpt : ∀ h, |(∑ t ∈ mainIdx, (I t h - pCond t h)) / ((n + 1 : ℕ) : ℝ)| ≤
        ((∑ t ∈ mainIdx, (I t h - pCond t h)) / ((n + 1 : ℕ) : ℝ)) ^ 2 / (γ / 12) + γ / 12 :=
      fun h => abs_le_sq_div_add _ (γ / 12) (by positivity)
    have h1 := kingmanExp_mono n hpt
    rw [kingmanExp_add, kingmanExp_const] at h1
    have hdiv_eq : kingmanExp n (fun h =>
        ((∑ t ∈ mainIdx, (I t h - pCond t h)) / ((n + 1 : ℕ) : ℝ)) ^ 2 / (γ / 12)) =
        (1 / (γ / 12)) * kingmanExp n (fun h =>
          ((∑ t ∈ mainIdx, (I t h - pCond t h)) / ((n + 1 : ℕ) : ℝ)) ^ 2) := by
      rw [← kingmanExp_const_mul]; congr 1; ext h; ring
    rw [hdiv_eq] at h1
    have h2 : (1 / (γ / 12)) * (1 / ((n + 1 : ℕ) : ℝ)) ≤ γ / 12 := by
      have h4' : 144 / γ ^ 2 < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := (div_lt_iff₀ (sq_pos_of_pos hγ)).mp h4'
      rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hM_sq (by positivity : (0 : ℝ) ≤ 1 / (γ / 12))]
  -- 2. Drift approximation: `E | (1/(n+1)) ∑_{t ∈ mainIdx} (pCond t - f (xPt t)) | ≤ γ / 6`.
  have hDrift_L1 : kingmanExp n (fun h =>
      |(∑ t ∈ mainIdx, (pCond t h - f (xPt t.val))) / ((n + 1 : ℕ) : ℝ)|) ≤ γ / 6 := by
    have htri : ∀ h, |(∑ t ∈ mainIdx, (pCond t h - f (xPt t.val))) / ((n + 1 : ℕ) : ℝ)| ≤
        (∑ t ∈ mainIdx, |pCond t h - f (xPt t.val)|) / ((n + 1 : ℕ) : ℝ) := fun h => by
      rw [abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn_pos.le
    have hexp_le := kingmanExp_mono n htri
    have hsum_exp : kingmanExp n (fun h =>
        (∑ t ∈ mainIdx, |pCond t h - f (xPt t.val)|) / ((n + 1 : ℕ) : ℝ)) =
        (∑ t ∈ mainIdx, kingmanExp n (fun h => |pCond t h - f (xPt t.val)|)) /
          ((n + 1 : ℕ) : ℝ) := by
      simp_rw [div_eq_inv_mul, kingmanExp_const_mul, kingmanExp_sum]
    rw [hsum_exp] at hexp_le
    -- Bound each term `t ∈ mainIdx` by `γ / 6`.
    have hterm : ∀ t ∈ mainIdx, kingmanExp n (fun h => |pCond t h - f (xPt t.val)|) ≤ γ / 6 := by
      intro t ht_mem
      have htT : t.val < T := (Finset.mem_filter.mp ht_mem).2
      have hδt : δ * ((n + 1 : ℕ) : ℝ) ≤ ((n - t.val + 1 : ℕ) : ℝ) := by
        have h1 : Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) ≤ n - t.val + 1 := by
          dsimp only [T] at htT; omega
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      let k : ℕ := n - t.val + 1
      have hk_ge2 : 2 ≤ k := by
        have h2 : (2 : ℝ) < (k : ℝ) := by
          have : (2 : ℝ) < δ * ((n + 1 : ℕ) : ℝ) := by
            have : 2 / δ < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
            have := (div_lt_iff₀ hδ0).mp this; linarith
          linarith [hδt]
        exact_mod_cast h2.le
      have hxt_ge : δ ≤ xPt t.val := (le_div_iff₀ hn_pos).mpr hδt
      have hxt_le : xPt t.val ≤ 1 := (div_le_one hn_pos).mpr
        (by exact_mod_cast (show n - t.val + 1 ≤ n + 1 by omega))
      -- Pointwise bound: `|pCond t h - f (xPt t)| ≤ (2/δ^2) |X_j - u_j| + 4 / (δ (n + 1))`.
      have hpt : ∀ h, |pCond t h - f (xPt t.val)| ≤
          (2 / δ ^ 2) * |(countGe j h t.val (Nat.le_of_lt t.isLt) : ℝ) / ((n + 1 : ℕ) : ℝ) -
            kingmanU j (xPt t.val)| + 4 / (δ * ((n + 1 : ℕ) : ℝ)) := by
        intro h
        let S : ℕ := countGe j h t.val (Nat.le_of_lt t.isLt)
        have hS_le : S ≤ k := by
          calc S ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
            _ = k := by simp
        let X : ℝ := (S : ℝ) / ((n + 1 : ℕ) : ℝ)
        have h1 : |pCond t h - (X / xPt t.val) ^ 2| ≤ 4 / (δ * ((n + 1 : ℕ) : ℝ)) :=
          choose2_sq_approx hS_le hk_ge2 hδ0 hn_pos hδt
        have h2 : |(X / xPt t.val) ^ 2 - f (xPt t.val)| ≤
            (2 / δ ^ 2) * |X - kingmanU j (xPt t.val)| := by
          dsimp only [f]
          have hdiff : (X / xPt t.val) ^ 2 - (kingmanU j (xPt t.val) / xPt t.val) ^ 2 =
              ((X - kingmanU j (xPt t.val)) * (X + kingmanU j (xPt t.val))) / (xPt t.val) ^ 2 := by
            ring
          rw [hdiff, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos (lt_of_lt_of_le hδ0 hxt_ge))]
          have hX1 : X ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (show S ≤ n + 1 by omega))
          have hu1 : kingmanU j (xPt t.val) ≤ 1 :=
            (kingmanU_le_self hj (lt_of_lt_of_le hδ0 hxt_ge) hxt_le).trans hxt_le
          have hsum2 : |X + kingmanU j (xPt t.val)| ≤ 2 := by
            rw [abs_of_nonneg (add_nonneg (by positivity)
              (kingmanU_nonneg j (lt_of_lt_of_le hδ0 hxt_ge) hxt_le))]
            linarith
          have hxsq : δ ^ 2 ≤ (xPt t.val) ^ 2 := pow_le_pow_left₀ hδ0.le hxt_ge 2
          calc |X - kingmanU j (xPt t.val)| * |X + kingmanU j (xPt t.val)| / (xPt t.val) ^ 2
              ≤ (|X - kingmanU j (xPt t.val)| * 2) / (xPt t.val) ^ 2 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum2 (abs_nonneg _))
                  (sq_nonneg _)
            _ ≤ (|X - kingmanU j (xPt t.val)| * 2) / δ ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ0) hxsq
            _ = (2 / δ ^ 2) * |X - kingmanU j (xPt t.val)| := by ring
        have htri2 : |pCond t h - f (xPt t.val)| ≤
            |pCond t h - (X / xPt t.val) ^ 2| + |(X / xPt t.val) ^ 2 - f (xPt t.val)| := by
          have : pCond t h - f (xPt t.val) =
              (pCond t h - (X / xPt t.val) ^ 2) + ((X / xPt t.val) ^ 2 - f (xPt t.val)) := by ring
          rw [this]; exact abs_add_le _ _
        linarith
      -- Bound `E |X - u|` via `|X - u| ≤ (X - u)^2 / (√η) + √η`.
      have hL2 := hN_L2 n hn_L2 t.val (Nat.le_of_lt t.isLt) hδt
      have hL1_X : kingmanExp n (fun h =>
          |(countGe j h t.val (Nat.le_of_lt t.isLt) : ℝ) / ((n + 1 : ℕ) : ℝ) -
            kingmanU j (xPt t.val)|) ≤ 2 * (γ * δ ^ 2 / 48) := by
        let s : ℝ := γ * δ ^ 2 / 48
        have hs : 0 < s := by positivity
        have hsq_pt : ∀ h,
            |(countGe j h t.val (Nat.le_of_lt t.isLt) : ℝ) / ((n + 1 : ℕ) : ℝ) -
              kingmanU j (xPt t.val)| ≤
            ((countGe j h t.val (Nat.le_of_lt t.isLt) : ℝ) / ((n + 1 : ℕ) : ℝ) -
              kingmanU j (xPt t.val)) ^ 2 / s + s :=
          fun h => abs_le_sq_div_add _ s hs
        have h1 := kingmanExp_mono n hsq_pt
        rw [kingmanExp_add, kingmanExp_const] at h1
        have hdiv_eq : kingmanExp n (fun h =>
            ((countGe j h t.val (Nat.le_of_lt t.isLt) : ℝ) / ((n + 1 : ℕ) : ℝ) -
              kingmanU j (xPt t.val)) ^ 2 / s) =
            (1 / s) * kingmanExp n (fun h =>
              ((countGe j h t.val (Nat.le_of_lt t.isLt) : ℝ) / ((n + 1 : ℕ) : ℝ) -
                kingmanU j (xPt t.val)) ^ 2) := by
          rw [← kingmanExp_const_mul]; congr 1; ext h; ring
        rw [hdiv_eq] at h1
        have h2 : (1 / s) * η = s := by dsimp only [η, s]; field_simp [hs.ne']
        have h3 : (1 / s) * kingmanExp n (fun h =>
            ((countGe j h t.val (Nat.le_of_lt t.isLt) : ℝ) / ((n + 1 : ℕ) : ℝ) -
              kingmanU j (xPt t.val)) ^ 2) ≤ s := by
          calc (1 / s) * kingmanExp n (fun h =>
                ((countGe j h t.val (Nat.le_of_lt t.isLt) : ℝ) / ((n + 1 : ℕ) : ℝ) -
                  kingmanU j (xPt t.val)) ^ 2)
              ≤ (1 / s) * η :=
                mul_le_mul_of_nonneg_left (by simpa only [xPt] using hL2) (by positivity)
            _ = s := h2
        have hsum_s : kingmanExp n (fun h =>
            |(countGe j h t.val (Nat.le_of_lt t.isLt) : ℝ) / ((n + 1 : ℕ) : ℝ) -
              kingmanU j (xPt t.val)|) ≤ 2 * s := by linarith
        exact hsum_s
      have h3 : 4 / (δ * ((n + 1 : ℕ) : ℝ)) ≤ γ / 12 := by
        have h3' : 48 / (δ * γ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have := (div_lt_iff₀ (mul_pos hδ0 hγ)).mp h3'
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hexp_pt := kingmanExp_mono n hpt
      rw [kingmanExp_add, kingmanExp_const_mul, kingmanExp_const] at hexp_pt
      have hmul : (2 / δ ^ 2) * (2 * (γ * δ ^ 2 / 48)) = γ / 12 := by
        field_simp [hδ0.ne']; ring
      have hmul_le : (2 / δ ^ 2) * kingmanExp n (fun h =>
          |(countGe j h t.val (Nat.le_of_lt t.isLt) : ℝ) / ((n + 1 : ℕ) : ℝ) -
            kingmanU j (xPt t.val)|) ≤ γ / 12 := by
        rw [← hmul]; exact mul_le_mul_of_nonneg_left hL1_X (by positivity)
      linarith
    have hcard_main : (mainIdx.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have : mainIdx.card ≤ n := by
        calc mainIdx.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := by simp
      exact_mod_cast (show mainIdx.card ≤ n + 1 by omega)
    have hsum_le : ∑ t ∈ mainIdx, kingmanExp n (fun h => |pCond t h - f (xPt t.val)|) ≤
        ((n + 1 : ℕ) : ℝ) * (γ / 6) := by
      calc ∑ t ∈ mainIdx, kingmanExp n (fun h => |pCond t h - f (xPt t.val)|)
          ≤ ∑ _t ∈ mainIdx, (γ / 6) := Finset.sum_le_sum hterm
        _ = (mainIdx.card : ℝ) * (γ / 6) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n + 1 : ℕ) : ℝ) * (γ / 6) := mul_le_mul_of_nonneg_right hcard_main (by positivity)
    have hdiv_le : (∑ t ∈ mainIdx, kingmanExp n (fun h => |pCond t h - f (xPt t.val)|)) /
        ((n + 1 : ℕ) : ℝ) ≤ γ / 6 := by
      rw [div_le_iff₀ hn_pos]; linarith
    linarith
  -- 3. Riemann sum bound: `|(∑_{t ∈ mainIdx} f (xPt t)) / (n + 1) - ∫_δ^1 f| ≤ γ / 6`.
  have hRiem : |(∑ t ∈ mainIdx, f (xPt t.val)) / ((n + 1 : ℕ) : ℝ) - ∫ x in δ..1, f x| ≤
      γ / 6 :=
    riemann_sum_kingmanU_approx hj hδ0 hγ hr_f huc_f
      (by push_cast; linarith) (by push_cast; linarith) hceil_le hceil_ge2
  -- 4. Put all pieces together!
  have hTail : ∀ h, |(∑ t ∈ tailIdx, I t h) / ((n + 1 : ℕ) : ℝ)| ≤ δ + 1 / ((n + 1 : ℕ) : ℝ) := by
    intro h
    have hnn : 0 ≤ (∑ t ∈ tailIdx, I t h) / ((n + 1 : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun t _ => Nat.cast_nonneg _) hn_pos.le
    rw [abs_of_nonneg hnn]
    have hle1 : ∑ t ∈ tailIdx, I t h ≤ (tailIdx.card : ℝ) := by
      calc ∑ t ∈ tailIdx, I t h ≤ ∑ _t ∈ tailIdx, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
            dsimp only [I, mergeBothGe]; split_ifs <;> norm_num
        _ = (tailIdx.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_tail : tailIdx.card ≤ n - T := by
      have hcompl : mainIdx.card + tailIdx.card = n := by
        rw [← Finset.card_union_of_disjoint]
        · have hu : mainIdx ∪ tailIdx = Finset.univ := by
            ext t; simp only [mainIdx, tailIdx, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact iff_true_intro (lt_or_ge t.val T)
          rw [hu, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]
          intro t h1 h2
          simp only [mainIdx, tailIdx, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
      have hmain_card : mainIdx.card = T := by
        have hbij : mainIdx.card = (Finset.range T).card :=
          Finset.card_bij (fun t _ => t.val)
            (fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
            (fun t₁ _ t₂ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      omega
    have htail_r : (tailIdx.card : ℝ) ≤ δ * ((n + 1 : ℕ) : ℝ) + 1 := by
      have h1 : n - T ≤ Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) := by dsimp only [T]; omega
      have h2 : (Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) : ℝ) < δ * ((n + 1 : ℕ) : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h3 : (tailIdx.card : ℝ) ≤ (Nat.ceil (δ * ((n + 1 : ℕ) : ℝ)) : ℝ) :=
        Nat.cast_le.mpr (hcard_tail.trans h1)
      linarith
    calc (∑ t ∈ tailIdx, I t h) / ((n + 1 : ℕ) : ℝ)
        ≤ (δ * ((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hle1.trans htail_r) hn_pos.le
      _ = δ + 1 / ((n + 1 : ℕ) : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ hn_pos.ne']
  have hint_diff : |(∫ x in δ..1, f x) - kingmanC j| ≤ δ := by
    rw [show ∫ x in δ..1, f x = (1 / 2) * ∫ t in (0 : ℝ)..(2 / δ - 2), (kingmanG j t) ^ 2 from
      integral_kingmanU_div_sq hδ0 hδ1]
    exact abs_integral_kingmanG_sub_kingmanC_le hj hδ0 hδ1
  have h12_n : 1 / ((n + 1 : ℕ) : ℝ) ≤ γ / 12 := by
    have : 12 / γ < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    linarith [(div_lt_iff₀ hγ).mp this]
  have hpt_all : ∀ h, |kingmanFraction j h - kingmanC j| ≤
      |(∑ t ∈ mainIdx, (I t h - pCond t h)) / ((n + 1 : ℕ) : ℝ)| +
      |(∑ t ∈ mainIdx, (pCond t h - f (xPt t.val))) / ((n + 1 : ℕ) : ℝ)| +
      (γ / 6 + 2 * δ + 2 / ((n + 1 : ℕ) : ℝ)) := by
    intro h
    have hfrac : kingmanFraction j h =
        (∑ t ∈ mainIdx, I t h) / ((n + 1 : ℕ) : ℝ) +
        (∑ t ∈ tailIdx, I t h) / ((n + 1 : ℕ) : ℝ) +
        ((if j ≤ hortonOrder (kingmanShape h) then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ)) := by
      unfold kingmanFraction
      rw [branchCount_eq_geOrderMerges j hj, geOrderMerges_kingmanShape]
      have hsplit : ∑ t : Fin n, I t h = (∑ t ∈ mainIdx, I t h) + ∑ t ∈ tailIdx, I t h := by
        rw [← Finset.sum_union]
        · have hu : mainIdx ∪ tailIdx = Finset.univ := by
            ext t; simp only [mainIdx, tailIdx, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact iff_true_intro (lt_or_ge t.val T)
          rw [hu]
        · rw [Finset.disjoint_left]
          intro t h1 h2
          simp only [mainIdx, tailIdx, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
      have hcast : ((∑ t : Fin n, mergeBothGe j h t : ℕ) : ℝ) = ∑ t : Fin n, I t h := by
        simp [I]
      rw [Nat.cast_add, hcast, hsplit]
      split_ifs <;> simp <;> ring
    have hroot_bd : |(if j ≤ hortonOrder (kingmanShape h) then (1 : ℝ) else 0) /
        ((n + 1 : ℕ) : ℝ)| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [abs_div, abs_of_pos hn_pos]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      split_ifs <;> norm_num
    have heq : kingmanFraction j h - kingmanC j =
        (∑ t ∈ mainIdx, (I t h - pCond t h)) / ((n + 1 : ℕ) : ℝ) +
        (∑ t ∈ mainIdx, (pCond t h - f (xPt t.val))) / ((n + 1 : ℕ) : ℝ) +
        ((∑ t ∈ mainIdx, f (xPt t.val)) / ((n + 1 : ℕ) : ℝ) - ∫ x in δ..1, f x) +
        ((∫ x in δ..1, f x) - kingmanC j) +
        (∑ t ∈ tailIdx, I t h) / ((n + 1 : ℕ) : ℝ) +
        (if j ≤ hortonOrder (kingmanShape h) then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) := by
      rw [hfrac]; simp only [Finset.sum_sub_distrib]; ring
    rw [heq]
    have htri6 : ∀ a b c d e g : ℝ,
        |a + b + c + d + e + g| ≤ |a| + |b| + |c| + |d| + |e| + |g| := fun a b c d e g => by
      calc |a + b + c + d + e + g|
          ≤ |a + b + c + d + e| + |g| := abs_add_le _ _
        _ ≤ |a + b + c + d| + |e| + |g| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |a + b + c| + |d| + |e| + |g| :=
            add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ |a + b| + |c| + |d| + |e| + |g| :=
            add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
        _ ≤ |a| + |b| + |c| + |d| + |e| + |g| :=
            add_le_add (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl)
              le_rfl) le_rfl
    have h2n : 1 / ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) = 2 / ((n + 1 : ℕ) : ℝ) := by ring
    exact (htri6 _ _ _ _ _ _).trans (by linarith [hRiem, hint_diff, hTail h, hroot_bd, h2n])
  have hfinal := kingmanExp_mono n hpt_all
  rw [kingmanExp_add, kingmanExp_add, kingmanExp_const] at hfinal
  have h2_n : 2 / ((n + 1 : ℕ) : ℝ) = 2 * (1 / ((n + 1 : ℕ) : ℝ)) := by ring
  linarith [hM_L1, hDrift_L1, hδ_le, h12_n, h2_n]

/-- **Root-Horton law for Kingman's coalescent** (Kovchegov and Zaliapin, Theorem 23,
(186), (198) and the integral identity following (199)). For each positive order `j` the
number of order-`j` branches of a random-joining tree, divided by its `n + 1` leaves,
converges in probability as `n → ∞` to a positive finite constant `c j`. These same constants
are the half-integrals of the squared tail cluster densities `g j` on the nonnegative
half-line. The first density is `2/(t+2)` and the higher densities start at zero and obey
the triangular ODE, including a right derivative at zero. The inverse `j`-th roots of `c j`
tend to one exponent `R ∈ [2,4]`. The successive frequencies also satisfy the two-sided
bounds of Proposition 16(d,e). The paper's decimal `3.0438279…` is a numerical estimate,
not an exact value or a claim that successive frequency ratios converge.

Under the finite shape law, `whiteNoise_rootHorton_of_kingman` then gives Corollary 17:
normalizing the ordinary noise tree by its own leaf count gives `c (j+1) / c 2`, with the
same exponent `R`. The time scale in (198) is pair-merger rate `1/(n+1)`; waiting times do
not enter the shape law. -/
theorem kingman_rootHorton :
    ∃ (c : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (R : ℝ),
      (∀ j, 0 < j → 0 < c j ∧ Concentrates (fun n => randomJoining (n + 1))
        (fun _ h => kingmanFraction j h) (c j)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), g 1 t = 2 / (t + 2)) ∧
      (∀ j, 2 ≤ j → g j 0 = 0) ∧
      (∀ j, 0 < j → ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (g (j + 1))
        ((g j t) ^ 2 / 2 - g j t * g (j + 1) t) (Set.Ici 0) t) ∧
      (∀ j, 0 < j → IntegrableOn (fun t => (g j t) ^ 2) (Set.Ici 0) ∧
        c j = (1 / 2) * ∫ t in Set.Ici (0 : ℝ), (g j t) ^ 2) ∧
      (∀ j, 0 < j → c j / c (j + 1) ∈ Set.Icc 2 4) ∧
      R ∈ Set.Icc 2 4 ∧ RootLaw c R := by
  obtain ⟨R, hR_icc, hR_law⟩ := exists_kingman_rootLaw
  refine ⟨kingmanC, kingmanG, R, ?_, ?_, ?_, ?_, ?_, ?_, hR_icc, hR_law⟩
  · intro j hj
    exact ⟨kingmanC_pos hj, kingmanFraction_concentrates j hj⟩
  · intro t ht
    exact kingmanG_one_eq ht
  · intro j hj
    exact kingmanG_zero hj
  · intro j hj t _
    exact (hasDerivAt_kingmanG hj t).hasDerivWithinAt
  · intro j hj
    exact ⟨kingmanG_sq_integrableOn hj, rfl⟩
  · intro j hj
    exact kingmanC_ratio_mem_Icc hj

end HydrodynamicConcentration

end WantedExt.Biology.PopulationGenetics.Coalescent.KingmanHortonWanted
