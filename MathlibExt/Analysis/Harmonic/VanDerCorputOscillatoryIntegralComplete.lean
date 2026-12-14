/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Van der Corput oscillatory integral lemma

This module proves Stein's Van der Corput oscillatory integral lemma (*Harmonic Analysis*,
Ch. VIII, §1.2, Proposition 2 and Corollary) with the explicit constant $c_k = 5 \cdot 2^{k-1} - 2$:

1. For $k = 1$ with monotone $\varphi'$ and $|\varphi'| \ge 1$ on $[a, b]$, we establish
   $\left\|\int_a^b e^{i\lambda\varphi(x)}\,dx\right\| \le 3\lambda^{-1}$ via Riemann-sum
   summation by parts (requiring only $C^1$ regularity of $\varphi$).
2. For $k \to k + 1$, we excise a $\delta$-neighborhood of a minimizer of $|\varphi^{(k)}|$ with
   $\delta = \lambda^{-1/(k+1)}$ and apply the induction hypothesis to the rescaled phase
   $\varphi / \delta$ on the remaining subintervals, yielding $c_{k+1} = 2 c_k + 2$.
3. For any $C^1$ amplitude $\psi : [a, b] \to \mathbb{C}$, integration by parts against the
   primitive $F(x) = \int_a^x e^{i\lambda\varphi(t)}\,dt$ yields the weighted bound.
-/

public section

namespace WantedExt.Analysis.VanDerCorputOscillatoryIntegralWanted

open MeasureTheory Filter Topology

/-- Van der Corput constant $c_k = 5 \cdot 2^{k-1} - 2$. -/
private noncomputable def vdcConst (k : ℕ) : ℝ :=
  5 * (2 : ℝ) ^ (k - 1) - 2

private lemma vdcConst_one : vdcConst 1 = 3 := by
  simp [vdcConst]; norm_num

private lemma vdcConst_succ {k : ℕ} (hk : 1 ≤ k) :
    vdcConst (k + 1) = 2 * vdcConst k + 2 := by
  unfold vdcConst
  have hk1 : k = (k - 1) + 1 := by omega
  conv_lhs => rw [Nat.add_sub_cancel, hk1, pow_succ]
  ring

private lemma vdcConst_pos (k : ℕ) : 0 < vdcConst k := by
  unfold vdcConst
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
  linarith

/-- On any nondegenerate subinterval $[u, v] \subseteq [a, b]$, `iteratedDerivWithin` agrees with
the ambient `iteratedDerivWithin` on $[a, b]$. -/
private lemma iteratedDerivWithin_Icc_mono {a b u v : ℝ} (huv : u < v)
    (hau : a ≤ u) (hvb : v ≤ b) (φ : ℝ → ℝ) :
    ∀ (m : ℕ), ContDiffOn ℝ m φ (Set.Icc a b) → ∀ (x : ℝ), x ∈ Set.Icc u v →
      iteratedDerivWithin m φ (Set.Icc u v) x = iteratedDerivWithin m φ (Set.Icc a b) x := by
  have hsub : Set.Icc u v ⊆ Set.Icc a b := fun x hx => ⟨hau.trans hx.1, hx.2.trans hvb⟩
  have hab : a < b := lt_of_le_of_lt hau (lt_of_lt_of_le huv hvb)
  intro m
  induction m with
  | zero => intro _ x _; simp [iteratedDerivWithin_zero]
  | succ m ih =>
    intro hφ x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hφm : ContDiffOn ℝ m φ (Set.Icc a b) := hφ.of_le (by exact_mod_cast Nat.le_succ m)
    have hcongr : Set.EqOn (iteratedDerivWithin m φ (Set.Icc u v))
        (iteratedDerivWithin m φ (Set.Icc a b)) (Set.Icc u v) := fun y hy => ih hφm y hy
    rw [derivWithin_congr hcongr (ih hφm x hx)]
    have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin m φ (Set.Icc a b))
        (Set.Icc a b) x :=
      hφ.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self m)
        (uniqueDiffOn_Icc hab) x (hsub hx)
    exact derivWithin_subset hsub (uniqueDiffOn_Icc huv x hx) hdiff

/-- If a continuous function $g$ on $[a, b]$ satisfies $|g(x)| \ge 1$ everywhere, then either
$g(x) \ge 1$ for all $x \in [a, b]$ or $g(x) \le -1$ for all $x \in [a, b]$. -/
private lemma continuousOn_abs_ge_one_sign {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hge : ∀ x ∈ Set.Icc a b, 1 ≤ |g x|) :
    (∀ x ∈ Set.Icc a b, 1 ≤ g x) ∨ (∀ x ∈ Set.Icc a b, g x ≤ -1) := by
  have hne : ∀ x ∈ Set.Icc a b, g x ≠ 0 := fun x hx h0 => by
    have := hge x hx; rw [h0, abs_zero] at this; linarith
  by_cases ha : 0 < g a
  · left
    intro x hx
    have hpos : 0 < g x := by
      by_contra hle
      push Not at hle
      have h0 : (0 : ℝ) ∈ Set.Icc (g x) (g a) := ⟨hle, ha.le⟩
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hx.1
        (hg.mono fun y hy => ⟨hy.1, hy.2.trans hx.2⟩) h0
      exact hne c ⟨hc.1, hc.2.trans hx.2⟩ hgc
    have h1 := hge x hx
    rwa [abs_of_pos hpos] at h1
  · right
    have ha_neg : g a < 0 := lt_of_le_of_ne (not_lt.mp ha) (hne a ⟨le_rfl, hab⟩)
    intro x hx
    have hneg : g x < 0 := by
      by_contra hge0
      push Not at hge0
      have h0 : (0 : ℝ) ∈ Set.Icc (g a) (g x) := ⟨ha_neg.le, hge0⟩
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hx.1
        (hg.mono fun y hy => ⟨hy.1, hy.2.trans hx.2⟩) h0
      exact hne c ⟨hc.1, hc.2.trans hx.2⟩ hgc
    have h1 := hge x hx
    rw [abs_of_neg hneg] at h1
    linarith

/-- Finite Abel summation (summation by parts) for $\sum_{m=0}^{N-1} h(m)(G(m+1) - G(m))$. -/
private lemma abel_sum_parts (N : ℕ) (hN : 1 ≤ N) (h : ℕ → ℝ) (G : ℕ → ℂ) :
    ∑ m ∈ Finset.range N, (h m : ℂ) * (G (m + 1) - G m) =
      (h (N - 1) : ℂ) * G N - (h 0 : ℂ) * G 0 -
        ∑ m ∈ Finset.range (N - 1), ((h (m + 1) - h m : ℝ) : ℂ) * G (m + 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp; ring
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
    have hN1 : N - 1 + 1 = N := by omega
    conv_rhs => rw [← hN1, Finset.sum_range_succ]
    simp only [hN1, Complex.ofReal_sub]
    ring

/-- Base case $k = 1$ with positive derivative $\varphi' \ge 1$ on $[a, b]$:
$\left\|\int_a^b e^{i\lambda\varphi(x)}\,dx\right\| \le 3 / \lambda$. -/
private lemma vdc_base_pos {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Icc a b))
    (hφ1 : ∀ x ∈ Set.Icc a b, 1 ≤ derivWithin φ (Set.Icc a b) x)
    (hmono : MonotoneOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b) ∨
      AntitoneOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b))
    {lam : ℝ} (hlam : 0 < lam) :
    ‖∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I)‖ ≤ 3 / lam := by
  let φ' : ℝ → ℝ := derivWithin φ (Set.Icc a b)
  let h : ℝ → ℝ := fun x => (φ' x)⁻¹
  let G : ℝ → ℂ := fun x => Complex.exp (↑(lam * φ x) * Complex.I) / ((lam : ℂ) * Complex.I)
  let G' : ℝ → ℂ := fun x => Complex.exp (↑(lam * φ x) * Complex.I) * (φ' x : ℂ)
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := hφ.continuousOn
  have hφ'_cont : ContinuousOn φ' (Set.Icc a b) :=
    hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hh_cont : ContinuousOn h (Set.Icc a b) :=
    hφ'_cont.inv₀ fun x hx => by linarith [hφ1 x hx]
  have hh_bd : ∀ x ∈ Set.Icc a b, 0 ≤ h x ∧ h x ≤ 1 := fun x hx =>
    ⟨inv_nonneg.mpr (by linarith [hφ1 x hx]), inv_le_one_of_one_le₀ (hφ1 x hx)⟩
  have hh_mono : MonotoneOn h (Set.Icc a b) ∨ AntitoneOn h (Set.Icc a b) := by
    rcases hmono with hm | ha
    · right
      intro x hx y hy hxy
      exact inv_anti₀ (by linarith [hφ1 x hx]) (hm hx hy hxy)
    · left
      intro x hx y hy hxy
      exact inv_anti₀ (by linarith [hφ1 y hy]) (ha hx hy hxy)
  have hG_norm : ∀ x : ℝ, ‖G x‖ = 1 / lam := by
    intro x
    dsimp only [G]
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hlam.le, Complex.norm_I, mul_one]
  have hG_cont : ContinuousOn G (Set.Icc a b) := by
    refine ContinuousOn.div ?_ continuousOn_const (fun _ _ => by simp [hlam.ne'])
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul hφ_cont)).mul continuousOn_const)
  have hG'_cont : ContinuousOn G' (Set.Icc a b) :=
    (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul hφ_cont)).mul continuousOn_const)).mul
      (Complex.continuous_ofReal.comp_continuousOn hφ'_cont)
  have hG_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt G (G' x) x := by
    intro x hx
    have hφ_da : HasDerivAt φ (φ' x) x :=
      (hφ.differentiableOn (by norm_num) x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    have h1 : HasDerivAt (fun y : ℝ => (↑(lam * φ y) : ℂ) * Complex.I)
        ((↑(lam * φ' x) : ℂ) * Complex.I) x := by
      have hmul : HasDerivAt (fun y : ℝ => lam * φ y) (lam * φ' x) x := hφ_da.const_mul lam
      exact (hmul.ofReal_comp).mul_const Complex.I
    have h2 : HasDerivAt (fun y : ℝ => Complex.exp (↑(lam * φ y) * Complex.I))
        (Complex.exp (↑(lam * φ x) * Complex.I) * ((↑(lam * φ' x) : ℂ) * Complex.I)) x :=
      h1.cexp
    have h3 := h2.div_const ((lam : ℂ) * Complex.I)
    convert h3 using 1
    dsimp only [G']
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hIC : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp [hlamC, hIC]
  have hG_ftc : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      ∫ x in u..v, G' x = G v - G u := by
    intro u v hau huv hvb
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (hG_cont.mono fun x hx => ⟨hau.trans hx.1, hx.2.trans hvb⟩)
      (fun x hx => hG_deriv x ⟨lt_of_le_of_lt hau hx.1, lt_of_lt_of_le hx.2 hvb⟩)
      ((hG'_cont.mono fun x hx => ?_).intervalIntegrable)
    rw [Set.uIcc_of_le huv] at hx
    exact ⟨hau.trans hx.1, hx.2.trans hvb⟩
  -- Express the integrand as `h x * G' x`.
  have hint_eq : ∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I) =
      ∫ x in a..b, (h x : ℂ) * G' x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hab.le] at hx
    have hne : (φ' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hφ1 x hx])
    dsimp only [h, G']
    rw [Complex.ofReal_inv]
    field_simp [hne]
  rw [hint_eq]
  -- Bound the integral via Riemann sums `S N = ∑_{m < N} h(x_m) * (G(x_{m+1}) - G(x_m))`.
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc a b, ‖G' x‖ ≤ M := by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le)
      (continuous_norm.comp_continuousOn hG'_cont)
    exact ⟨‖G' x₀‖, norm_nonneg _, fun x hx => hx₀ hx⟩
  obtain ⟨M, hM0, hM⟩ := hM_exists
  have hh_uc := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hh_cont)
  -- Show `‖∫_a^b h * G'‖ ≤ 3 / lam + ε` for every `ε > 0`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hden_pos : 0 < (b - a) * (M + 1) := mul_pos (sub_pos.mpr hab) (by linarith)
  obtain ⟨δ, hδ0, hδ⟩ := hh_uc (ε / ((b - a) * (M + 1))) (div_pos hε hden_pos)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN_gt
    linarith [div_pos (sub_pos.mpr hab) hδ0]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hstep_lt : (b - a) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hδ0).mp hN_gt
    linarith
  let xPt : ℕ → ℝ := fun m => a + (m : ℝ) * ((b - a) / (N : ℝ))
  have hxPt_mem : ∀ m ≤ N, xPt m ∈ Set.Icc a b := by
    intro m hm
    dsimp only [xPt]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmN : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
    refine ⟨by nlinarith [div_pos (sub_pos.mpr hab) hN_pos], ?_⟩
    have hmul : (m : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hmN (div_nonneg (sub_nonneg.mpr hab.le) hN_pos.le)
    rw [mul_div_cancel₀ _ hN_pos.ne'] at hmul
    linarith
  have hxPt_le : ∀ m : ℕ, xPt m ≤ xPt (m + 1) := fun m => by
    dsimp only [xPt]; push_cast
    linarith [div_pos (sub_pos.mpr hab) hN_pos]
  have hxPt_diff : ∀ m : ℕ, xPt (m + 1) - xPt m = (b - a) / (N : ℝ) := fun m => by
    dsimp only [xPt]; push_cast; ring
  have hxPt_0 : xPt 0 = a := by simp [xPt]
  have hxPt_N : xPt N = b := by
    dsimp only [xPt]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
  -- Split `∫_a^b h * G'` over the `N` subintervals.
  have hcont_hG' : ContinuousOn (fun x => (h x : ℂ) * G' x) (Set.Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hh_cont).mul hG'_cont
  have hsplit : ∀ k ≤ N,
      ∫ x in a..xPt k, (h x : ℂ) * G' x =
        ∑ m ∈ Finset.range k, ∫ x in xPt m..xPt (m + 1), (h x : ℂ) * G' x := by
    intro k
    induction k with
    | zero => intro _; simp [hxPt_0]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have h1 : IntervalIntegrable (fun x => (h x : ℂ) * G' x) volume a (xPt k) := by
        refine (hcont_hG'.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le (hxPt_mem k (by omega)).1]
        exact fun x hx => ⟨hx.1, hx.2.trans (hxPt_mem k (by omega)).2⟩
      have h2 : IntervalIntegrable (fun x => (h x : ℂ) * G' x) volume (xPt k) (xPt (k + 1)) := by
        refine (hcont_hG'.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le (hxPt_le k)]
        exact fun x hx => ⟨(hxPt_mem k (by omega)).1.trans hx.1,
          hx.2.trans (hxPt_mem (k + 1) hk).2⟩
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  let S : ℂ := ∑ m ∈ Finset.range N, (h (xPt m) : ℂ) * (G (xPt (m + 1)) - G (xPt m))
  -- 1. Bound `‖S‖ ≤ 3 / lam` via Abel summation.
  have hS_bd : ‖S‖ ≤ 3 / lam := by
    have habel := abel_sum_parts N hN1 (fun m => h (xPt m)) (fun m => G (xPt m))
    dsimp only [S]
    rw [habel]
    have hsum_abs : ∑ m ∈ Finset.range (N - 1), |h (xPt (m + 1)) - h (xPt m)| ≤ 1 := by
      have htele : ∀ K : ℕ, ∀ f : ℕ → ℝ,
          ∑ m ∈ Finset.range K, (f (m + 1) - f m) = f K - f 0 := by
        intro K f
        induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ, ih]; ring
      rcases hh_mono with hm | ha
      · have hpos_diff : ∀ m ∈ Finset.range (N - 1),
            |h (xPt (m + 1)) - h (xPt m)| = h (xPt (m + 1)) - h (xPt m) := by
          intro m hm_mem
          have hmN : m < N - 1 := Finset.mem_range.mp hm_mem
          exact abs_of_nonneg (sub_nonneg.mpr
            (hm (hxPt_mem m (by omega)) (hxPt_mem (m + 1) (by omega)) (hxPt_le m)))
        rw [Finset.sum_congr rfl hpos_diff, htele (N - 1) (fun m => h (xPt m))]
        have h1 := hh_bd (xPt (N - 1)) (hxPt_mem (N - 1) (by omega))
        have h0 := hh_bd (xPt 0) (hxPt_mem 0 (by omega))
        linarith
      · have hneg_diff : ∀ m ∈ Finset.range (N - 1),
            |h (xPt (m + 1)) - h (xPt m)| = -(h (xPt (m + 1)) - h (xPt m)) := by
          intro m hm_mem
          have hmN : m < N - 1 := Finset.mem_range.mp hm_mem
          exact abs_of_nonpos (sub_nonpos.mpr
            (ha (hxPt_mem m (by omega)) (hxPt_mem (m + 1) (by omega)) (hxPt_le m)))
        rw [Finset.sum_congr rfl hneg_diff, Finset.sum_neg_distrib,
          htele (N - 1) (fun m => h (xPt m))]
        have h1 := hh_bd (xPt (N - 1)) (hxPt_mem (N - 1) (by omega))
        have h0 := hh_bd (xPt 0) (hxPt_mem 0 (by omega))
        linarith
    have ht1 : ‖(h (xPt (N - 1)) : ℂ) * G (xPt N)‖ ≤ 1 / lam := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hG_norm]
      have h1 := hh_bd (xPt (N - 1)) (hxPt_mem (N - 1) (by omega))
      rw [abs_of_nonneg h1.1]
      exact mul_le_of_le_one_left (by positivity) h1.2
    have ht2 : ‖(h (xPt 0) : ℂ) * G (xPt 0)‖ ≤ 1 / lam := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hG_norm]
      have h0 := hh_bd (xPt 0) (hxPt_mem 0 (by omega))
      rw [abs_of_nonneg h0.1]
      exact mul_le_of_le_one_left (by positivity) h0.2
    have ht3 : ‖∑ m ∈ Finset.range (N - 1),
        ((h (xPt (m + 1)) - h (xPt m) : ℝ) : ℂ) * G (xPt (m + 1))‖ ≤ 1 / lam := by
      calc _ ≤ ∑ m ∈ Finset.range (N - 1),
              ‖((h (xPt (m + 1)) - h (xPt m) : ℝ) : ℂ) * G (xPt (m + 1))‖ :=
            norm_sum_le _ _
        _ = ∑ m ∈ Finset.range (N - 1), |h (xPt (m + 1)) - h (xPt m)| * (1 / lam) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hG_norm]
        _ = (∑ m ∈ Finset.range (N - 1), |h (xPt (m + 1)) - h (xPt m)|) * (1 / lam) := by
            rw [Finset.sum_mul]
        _ ≤ 1 * (1 / lam) := mul_le_mul_of_nonneg_right hsum_abs (by positivity)
        _ = 1 / lam := one_mul _
    calc ‖(h (xPt (N - 1)) : ℂ) * G (xPt N) - (h (xPt 0) : ℂ) * G (xPt 0) -
            ∑ m ∈ Finset.range (N - 1),
              ((h (xPt (m + 1)) - h (xPt m) : ℝ) : ℂ) * G (xPt (m + 1))‖
        ≤ ‖(h (xPt (N - 1)) : ℂ) * G (xPt N) - (h (xPt 0) : ℂ) * G (xPt 0)‖ +
          ‖∑ m ∈ Finset.range (N - 1),
            ((h (xPt (m + 1)) - h (xPt m) : ℝ) : ℂ) * G (xPt (m + 1))‖ := norm_sub_le _ _
      _ ≤ ‖(h (xPt (N - 1)) : ℂ) * G (xPt N)‖ + ‖(h (xPt 0) : ℂ) * G (xPt 0)‖ +
          ‖∑ m ∈ Finset.range (N - 1),
            ((h (xPt (m + 1)) - h (xPt m) : ℝ) : ℂ) * G (xPt (m + 1))‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 1 / lam + 1 / lam + 1 / lam := add_le_add (add_le_add ht1 ht2) ht3
      _ = 3 / lam := by ring
  -- 2. Bound `‖∫_a^b h * G' - S‖ ≤ ε`.
  have herr_bd : ‖(∫ x in a..b, (h x : ℂ) * G' x) - S‖ ≤ ε := by
    have hsp := hsplit N le_rfl
    rw [hxPt_N] at hsp
    rw [hsp]
    dsimp only [S]
    rw [← Finset.sum_sub_distrib]
    have hterm_err : ∀ m ∈ Finset.range N,
        ‖(∫ x in xPt m..xPt (m + 1), (h x : ℂ) * G' x) -
          (h (xPt m) : ℂ) * (G (xPt (m + 1)) - G (xPt m))‖ ≤ ε / (N : ℝ) := by
      intro m hm_mem
      have hmN : m < N := Finset.mem_range.mp hm_mem
      have hftc := hG_ftc (xPt m) (xPt (m + 1)) (hxPt_mem m (by omega)).1 (hxPt_le m)
        (hxPt_mem (m + 1) (by omega)).2
      rw [← hftc, ← intervalIntegral.integral_const_mul]
      have hint1 : IntervalIntegrable (fun x => (h x : ℂ) * G' x) volume
          (xPt m) (xPt (m + 1)) := by
        refine (hcont_hG'.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le (hxPt_le m)]
        exact fun x hx => ⟨(hxPt_mem m (by omega)).1.trans hx.1,
          hx.2.trans (hxPt_mem (m + 1) (by omega)).2⟩
      have hint2 : IntervalIntegrable (fun x => (h (xPt m) : ℂ) * G' x) volume
          (xPt m) (xPt (m + 1)) := by
        refine ((continuousOn_const.mul hG'_cont).mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le (hxPt_le m)]
        exact fun x hx => ⟨(hxPt_mem m (by omega)).1.trans hx.1,
          hx.2.trans (hxPt_mem (m + 1) (by omega)).2⟩
      rw [← intervalIntegral.integral_sub hint1 hint2]
      have hpt : ∀ x ∈ Set.uIoc (xPt m) (xPt (m + 1)),
          ‖(h x : ℂ) * G' x - (h (xPt m) : ℂ) * G' x‖ ≤ ε / (b - a) := by
        intro x hx
        rw [Set.uIoc_of_le (hxPt_le m)] at hx
        have hx_mem : x ∈ Set.Icc a b :=
          ⟨(hxPt_mem m (by omega)).1.trans hx.1.le, hx.2.trans (hxPt_mem (m + 1) (by omega)).2⟩
        have hdist : dist x (xPt m) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
          calc x - xPt m ≤ xPt (m + 1) - xPt m := by linarith [hx.2]
            _ = (b - a) / (N : ℝ) := hxPt_diff m
            _ < δ := hstep_lt
        have hh_close : |h x - h (xPt m)| < ε / ((b - a) * (M + 1)) := by
          simpa [Real.dist_eq] using hδ x hx_mem (xPt m) (hxPt_mem m (by omega)) hdist
        have hfac : (h x : ℂ) * G' x - (h (xPt m) : ℂ) * G' x =
            ((h x - h (xPt m) : ℝ) : ℂ) * G' x := by push_cast; ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |h x - h (xPt m)| * ‖G' x‖
            ≤ (ε / ((b - a) * (M + 1))) * M :=
              mul_le_mul hh_close.le (hM x hx_mem) (norm_nonneg _) (by positivity)
          _ ≤ (ε / ((b - a) * (M + 1))) * (M + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε / (b - a) := by field_simp [(sub_pos.mpr hab).ne', (by linarith : M + 1 ≠ 0)]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [abs_of_nonneg (sub_nonneg.mpr (hxPt_le m)), hxPt_diff m] at hnorm
      have hmul_eq : ε / (b - a) * ((b - a) / (N : ℝ)) = ε / (N : ℝ) := by
        field_simp [(sub_pos.mpr hab).ne', hN_pos.ne']
      linarith
    calc ‖∑ m ∈ Finset.range N, ((∫ x in xPt m..xPt (m + 1), (h x : ℂ) * G' x) -
            (h (xPt m) : ℂ) * (G (xPt (m + 1)) - G (xPt m)))‖
        ≤ ∑ m ∈ Finset.range N, ‖(∫ x in xPt m..xPt (m + 1), (h x : ℂ) * G' x) -
            (h (xPt m) : ℂ) * (G (xPt (m + 1)) - G (xPt m))‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range N, (ε / (N : ℝ)) := Finset.sum_le_sum hterm_err
      _ = (N : ℝ) * (ε / (N : ℝ)) := by simp
      _ = ε := mul_div_cancel₀ _ hN_pos.ne'
  calc ‖∫ x in a..b, (h x : ℂ) * G' x‖
      = ‖S + ((∫ x in a..b, (h x : ℂ) * G' x) - S)‖ := by congr 1; ring
    _ ≤ ‖S‖ + ‖(∫ x in a..b, (h x : ℂ) * G' x) - S‖ := norm_add_le _ _
    _ ≤ 3 / lam + ε := add_le_add hS_bd herr_bd

/-- Unweighted Van der Corput bound for all $k \ge 1$ with exact constant
$c_k = 5 \cdot 2^{k-1} - 2$. -/
private lemma vdc_unweighted (k : ℕ) (hk : 1 ≤ k) :
    ∀ (a b : ℝ) (_hab : a < b) (φ : ℝ → ℝ)
      (_hφ : ContDiffOn ℝ k φ (Set.Icc a b))
      (_hφk : ∀ x ∈ Set.Icc a b, 1 ≤ |iteratedDerivWithin k φ (Set.Icc a b) x|)
      (_hmono : k = 1 → MonotoneOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b) ∨
        AntitoneOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b))
      (lam : ℝ) (_hlam : 0 < lam),
      ‖∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I)‖ ≤
        vdcConst k * lam ^ (-1 / (k : ℝ)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro a b hab φ hφ hφ1 hmono lam hlam
    have hφ1' : ∀ x ∈ Set.Icc a b, 1 ≤ |derivWithin φ (Set.Icc a b) x| := by
      simpa [iteratedDerivWithin_one] using hφ1
    have hcont : ContinuousOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b) :=
      hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    have hrhs : vdcConst 1 * lam ^ (-1 / ((1 : ℕ) : ℝ)) = 3 / lam := by
      rw [vdcConst_one, Nat.cast_one, div_one, Real.rpow_neg_one, div_eq_mul_inv]
    rw [hrhs]
    rcases continuousOn_abs_ge_one_sign hab.le hcont hφ1' with hpos | hneg
    · exact vdc_base_pos hab hφ hpos (hmono rfl) hlam
    · -- Negate the phase `φ ↦ -φ`, which conjugates the integral and preserves norm.
      have hneg_φ : ContDiffOn ℝ 1 (fun x => -φ x) (Set.Icc a b) := hφ.neg
      have hneg_deriv : ∀ x ∈ Set.Icc a b,
          derivWithin (fun y => -φ y) (Set.Icc a b) x = -derivWithin φ (Set.Icc a b) x :=
        fun x hx => ((hφ.differentiableOn (by norm_num) x hx).hasDerivWithinAt.neg).derivWithin
          (uniqueDiffOn_Icc hab x hx)
      have hneg_pos : ∀ x ∈ Set.Icc a b, 1 ≤ derivWithin (fun y => -φ y) (Set.Icc a b) x := by
        intro x hx; rw [hneg_deriv x hx]; linarith [hneg x hx]
      have hneg_mono : MonotoneOn (derivWithin (fun y => -φ y) (Set.Icc a b)) (Set.Icc a b) ∨
          AntitoneOn (derivWithin (fun y => -φ y) (Set.Icc a b)) (Set.Icc a b) := by
        rcases hmono rfl with hm | ha
        · right; intro x hx y hy hxy; rw [hneg_deriv x hx, hneg_deriv y hy]; linarith [hm hx hy hxy]
        · left; intro x hx y hy hxy; rw [hneg_deriv x hx, hneg_deriv y hy]; linarith [ha hx hy hxy]
      have hconj : ∫ x in a..b, Complex.exp (↑(lam * -φ x) * Complex.I) =
          starRingEnd ℂ (∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I)) := by
        rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
          ← integral_conj]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
        rw [← Complex.exp_conj]
        congr 1
        simp [mul_neg]
      have hbd := vdc_base_pos hab hneg_φ hneg_pos hneg_mono hlam
      rwa [hconj, Complex.norm_conj] at hbd
  | succ k hk ih =>
    intro a b hab φ hφ hφk1 _ lam hlam
    let g : ℝ → ℝ := iteratedDerivWithin k φ (Set.Icc a b)
    let g' : ℝ → ℝ := iteratedDerivWithin (k + 1) φ (Set.Icc a b)
    have hg'_eq : ∀ x ∈ Set.Icc a b, derivWithin g (Set.Icc a b) x = g' x := fun x _ => by
      dsimp only [g, g']
      rw [iteratedDerivWithin_succ]
    have hg_cont : ContinuousOn g (Set.Icc a b) :=
      hφ.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.le_succ k) (uniqueDiffOn_Icc hab)
    have hg'_cont : ContinuousOn g' (Set.Icc a b) :=
      hφ.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
    have hg_diff : DifferentiableOn ℝ g (Set.Icc a b) :=
      hφ.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self k)
        (uniqueDiffOn_Icc hab)
    have hg'_sign : (∀ x ∈ Set.Icc a b, 1 ≤ g' x) ∨ (∀ x ∈ Set.Icc a b, g' x ≤ -1) :=
      continuousOn_abs_ge_one_sign hab.le hg'_cont hφk1
    -- Pick a minimizer `c₀ ∈ [a, b]` of `|g|`.
    obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr hab.le) (continuous_abs.comp_continuousOn hg_cont)
    -- Lower bound `|g x| ≥ |x - c₀|` for all `x ∈ [a, b]`.
    have hg_lb : ∀ x ∈ Set.Icc a b, |x - c₀| ≤ |g x| := by
      intro x hx
      have hmvt : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
          (∀ y ∈ Set.Icc a b, 1 ≤ g' y) → v - u ≤ g v - g u := by
        intro u v hau huv hvb hpos
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' huv
          (hg_cont.mono fun y hy => ⟨hau.trans hy.1, hy.2.trans hvb⟩)
          (fun y hy => by
            have hy_mem : y ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hau hy.1, lt_of_lt_of_le hy.2 hvb⟩
            have hda := (hg_diff y ⟨hy_mem.1.le, hy_mem.2.le⟩).hasDerivWithinAt.hasDerivAt
              (Icc_mem_nhds hy_mem.1 hy_mem.2)
            rwa [← hg'_eq y ⟨hy_mem.1.le, hy_mem.2.le⟩])
        have h1 : 1 ≤ g' ξ := hpos ξ ⟨hau.trans hξ.1.le, hξ.2.le.trans hvb⟩
        rw [hslope, le_div_iff₀ (sub_pos.mpr huv)] at h1
        linarith
      have hmvt_neg : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
          (∀ y ∈ Set.Icc a b, g' y ≤ -1) → v - u ≤ g u - g v := by
        intro u v hau huv hvb hneg
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' huv
          (hg_cont.mono fun y hy => ⟨hau.trans hy.1, hy.2.trans hvb⟩)
          (fun y hy => by
            have hy_mem : y ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hau hy.1, lt_of_lt_of_le hy.2 hvb⟩
            have hda := (hg_diff y ⟨hy_mem.1.le, hy_mem.2.le⟩).hasDerivWithinAt.hasDerivAt
              (Icc_mem_nhds hy_mem.1 hy_mem.2)
            rwa [← hg'_eq y ⟨hy_mem.1.le, hy_mem.2.le⟩])
        have h1 : g' ξ ≤ -1 := hneg ξ ⟨hau.trans hξ.1.le, hξ.2.le.trans hvb⟩
        rw [hslope, div_le_iff₀ (sub_pos.mpr huv)] at h1
        linarith
      have hsame_sign_or_zero : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b →
          (g u ≤ 0 ∧ 0 ≤ g v) → ∃ y ∈ Set.Icc a b, g y = 0 := by
        intro u v hu hv ⟨hgu, hgv⟩
        rcases le_total u v with huv | hvu
        · obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc huv
            (hg_cont.mono fun z hz => ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩) ⟨hgu, hgv⟩
          exact ⟨y, ⟨hu.1.trans hy.1, hy.2.trans hv.2⟩, hgy⟩
        · obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc' hvu
            (hg_cont.mono fun z hz => ⟨hv.1.trans hz.1, hz.2.trans hu.2⟩) ⟨hgu, hgv⟩
          exact ⟨y, ⟨hv.1.trans hy.1, hy.2.trans hu.2⟩, hgy⟩
      rcases lt_trichotomy x c₀ with hlt | rfl | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
        rcases hg'_sign with hpos | hneg
        · have hdiff := hmvt x c₀ hx.1 hlt hc₀_mem.2 hpos
          by_cases hgx : g x ≤ 0
          · have hgc : g c₀ ≤ 0 := by
              by_contra hgc_pos; push Not at hgc_pos
              obtain ⟨y, hy, hgy⟩ := hsame_sign_or_zero x c₀ hx hc₀_mem ⟨hgx, hgc_pos.le⟩
              have hmin := hc₀_min hy; simp [hgy] at hmin; linarith
            rw [abs_of_nonpos hgx]; linarith
          · push Not at hgx
            have hmin : |g c₀| ≤ |g x| := hc₀_min hx
            rw [abs_of_pos hgx, abs_of_pos (by linarith : 0 < g c₀)] at hmin
            linarith
        · have hdiff := hmvt_neg x c₀ hx.1 hlt hc₀_mem.2 hneg
          by_cases hgx : 0 ≤ g x
          · have hgc : 0 ≤ g c₀ := by
              by_contra hgc_neg; push Not at hgc_neg
              obtain ⟨y, hy, hgy⟩ := hsame_sign_or_zero c₀ x hc₀_mem hx ⟨hgc_neg.le, hgx⟩
              have hmin := hc₀_min hy; simp [hgy] at hmin; linarith
            rw [abs_of_nonneg hgx]; linarith
          · push Not at hgx
            have hmin : |g c₀| ≤ |g x| := hc₀_min hx
            rw [abs_of_neg hgx, abs_of_neg (by linarith : g c₀ < 0)] at hmin
            linarith
      · simp
      · rw [abs_of_pos (sub_pos.mpr hgt)]
        rcases hg'_sign with hpos | hneg
        · have hdiff := hmvt c₀ x hc₀_mem.1 hgt hx.2 hpos
          by_cases hgx : 0 ≤ g x
          · have hgc : 0 ≤ g c₀ := by
              by_contra hgc_neg; push Not at hgc_neg
              obtain ⟨y, hy, hgy⟩ := hsame_sign_or_zero c₀ x hc₀_mem hx ⟨hgc_neg.le, hgx⟩
              have hmin := hc₀_min hy; simp [hgy] at hmin; linarith
            rw [abs_of_nonneg hgx]; linarith
          · push Not at hgx
            have hmin : |g c₀| ≤ |g x| := hc₀_min hx
            rw [abs_of_neg hgx, abs_of_neg (by linarith : g c₀ < 0)] at hmin
            linarith
        · have hdiff := hmvt_neg c₀ x hc₀_mem.1 hgt hx.2 hneg
          by_cases hgx : g x ≤ 0
          · have hgc : g c₀ ≤ 0 := by
              by_contra hgc_pos; push Not at hgc_pos
              obtain ⟨y, hy, hgy⟩ := hsame_sign_or_zero x c₀ hx hc₀_mem ⟨hgx, hgc_pos.le⟩
              have hmin := hc₀_min hy; simp [hgy] at hmin; linarith
            rw [abs_of_nonpos hgx]; linarith
          · push Not at hgx
            have hmin : |g c₀| ≤ |g x| := hc₀_min hx
            rw [abs_of_pos hgx, abs_of_pos (by linarith : 0 < g c₀)] at hmin
            linarith
    -- Excision parameter `δ = lam ^ (-1 / (k + 1))`.
    let δ : ℝ := lam ^ (-1 / ((k + 1 : ℕ) : ℝ))
    have hδ0 : 0 < δ := Real.rpow_pos_of_pos hlam _
    -- Helper: on any subinterval `[u, v] ⊆ [a, b]` where `|g| ≥ δ`, the integral is `≤ c_k * δ`.
    have hsub_bd : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
        (∀ x ∈ Set.Icc u v, δ ≤ |g x|) →
        ‖∫ x in u..v, Complex.exp (↑(lam * φ x) * Complex.I)‖ ≤ vdcConst k * δ := by
      intro u v hau huv hvb hge_δ
      rcases eq_or_lt_of_le huv with rfl | huv_lt
      · simp only [intervalIntegral.integral_same, norm_zero]
        exact mul_nonneg (vdcConst_pos k).le hδ0.le
      · let φ1 : ℝ → ℝ := fun x => δ⁻¹ * φ x
        have hφk_cd : ContDiffOn ℝ k φ (Set.Icc a b) :=
          hφ.of_le (by exact_mod_cast Nat.le_succ k)
        have hφ1_cd : ContDiffOn ℝ k φ1 (Set.Icc u v) :=
          (contDiffOn_const.mul hφk_cd).mono fun x hx => ⟨hau.trans hx.1, hx.2.trans hvb⟩
        have hφ1_deriv : ∀ x ∈ Set.Icc u v,
            iteratedDerivWithin k φ1 (Set.Icc u v) x = δ⁻¹ * g x := by
          intro x hx
          have h1 : iteratedDerivWithin k φ1 (Set.Icc u v) x =
              δ⁻¹ * iteratedDerivWithin k φ (Set.Icc u v) x :=
            iteratedDerivWithin_const_mul_field δ⁻¹ φ
          rw [h1, iteratedDerivWithin_Icc_mono huv_lt hau hvb φ k hφk_cd x hx]
        have hφ1_k : ∀ x ∈ Set.Icc u v, 1 ≤ |iteratedDerivWithin k φ1 (Set.Icc u v) x| := by
          intro x hx
          rw [hφ1_deriv x hx, abs_mul, abs_inv, abs_of_pos hδ0, inv_mul_eq_div,
            one_le_div hδ0]
          exact hge_δ x hx
        have hφ1_mono : k = 1 → MonotoneOn (derivWithin φ1 (Set.Icc u v)) (Set.Icc u v) ∨
            AntitoneOn (derivWithin φ1 (Set.Icc u v)) (Set.Icc u v) := by
          intro hk1
          have hderiv_eq : ∀ x ∈ Set.Icc u v, derivWithin φ1 (Set.Icc u v) x = δ⁻¹ * g x := by
            intro x hx
            have := hφ1_deriv x hx
            rwa [hk1, iteratedDerivWithin_one] at this
          have hg_mono : MonotoneOn g (Set.Icc u v) ∨ AntitoneOn g (Set.Icc u v) := by
            rcases hg'_sign with hpos | hneg
            · left
              intro x hx y hy hxy
              rcases eq_or_lt_of_le hxy with rfl | hlt
              · exact le_rfl
              · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
                  (hg_cont.mono fun z hz =>
                    ⟨hau.trans (hx.1.trans hz.1), (hz.2.trans hy.2).trans hvb⟩)
                  (fun z hz => by
                    have hz_ioo : z ∈ Set.Ioo a b :=
                      ⟨lt_of_le_of_lt (hau.trans hx.1) hz.1,
                        lt_of_lt_of_le hz.2 (hy.2.trans hvb)⟩
                    have hda := (hg_diff z ⟨hz_ioo.1.le, hz_ioo.2.le⟩).hasDerivWithinAt.hasDerivAt
                      (Icc_mem_nhds hz_ioo.1 hz_ioo.2)
                    rwa [← hg'_eq z ⟨hz_ioo.1.le, hz_ioo.2.le⟩])
                have h1 := hpos ξ ⟨hau.trans (hx.1.trans hξ.1.le), (hξ.2.le.trans hy.2).trans hvb⟩
                rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at h1
                linarith
            · right
              intro x hx y hy hxy
              rcases eq_or_lt_of_le hxy with rfl | hlt
              · exact le_rfl
              · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
                  (hg_cont.mono fun z hz =>
                    ⟨hau.trans (hx.1.trans hz.1), (hz.2.trans hy.2).trans hvb⟩)
                  (fun z hz => by
                    have hz_ioo : z ∈ Set.Ioo a b :=
                      ⟨lt_of_le_of_lt (hau.trans hx.1) hz.1,
                        lt_of_lt_of_le hz.2 (hy.2.trans hvb)⟩
                    have hda := (hg_diff z ⟨hz_ioo.1.le, hz_ioo.2.le⟩).hasDerivWithinAt.hasDerivAt
                      (Icc_mem_nhds hz_ioo.1 hz_ioo.2)
                    rwa [← hg'_eq z ⟨hz_ioo.1.le, hz_ioo.2.le⟩])
                have h1 := hneg ξ ⟨hau.trans (hx.1.trans hξ.1.le), (hξ.2.le.trans hy.2).trans hvb⟩
                rw [hslope, div_le_iff₀ (sub_pos.mpr hlt)] at h1
                linarith
          rcases hg_mono with hm | ha
          · left; intro x hx y hy hxy
            rw [hderiv_eq x hx, hderiv_eq y hy]
            exact mul_le_mul_of_nonneg_left (hm hx hy hxy) (inv_nonneg.mpr hδ0.le)
          · right; intro x hx y hy hxy
            rw [hderiv_eq x hx, hderiv_eq y hy]
            exact mul_le_mul_of_nonneg_left (ha hx hy hxy) (inv_nonneg.mpr hδ0.le)
        have hih := ih u v huv_lt φ1 hφ1_cd hφ1_k hφ1_mono (lam * δ) (mul_pos hlam hδ0)
        have hint_same : ∫ x in u..v, Complex.exp (↑(lam * δ * φ1 x) * Complex.I) =
            ∫ x in u..v, Complex.exp (↑(lam * φ x) * Complex.I) := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          dsimp only [φ1]
          have : lam * δ * (δ⁻¹ * φ x) = lam * φ x := by field_simp [hδ0.ne']
          rw [this]
        have hrpow_eq : (lam * δ) ^ (-1 / (k : ℝ)) = δ := by
          dsimp only [δ]
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          calc (lam * lam ^ (-1 / ((k + 1 : ℕ) : ℝ))) ^ (-1 / (k : ℝ))
              = (lam ^ (1 + -1 / ((k + 1 : ℕ) : ℝ))) ^ (-1 / (k : ℝ)) := by
                rw [Real.rpow_add hlam, Real.rpow_one]
            _ = lam ^ ((1 + -1 / ((k + 1 : ℕ) : ℝ)) * (-1 / (k : ℝ))) := by
                rw [← Real.rpow_mul hlam.le]
            _ = lam ^ (-1 / ((k + 1 : ℕ) : ℝ)) := by
                congr 1; push_cast; field_simp [hk0, hk10]; ring
        rw [hint_same, hrpow_eq] at hih
        exact hih
    -- Split `[a, b]` at `u = max a (c₀ - δ)` and `v = min b (c₀ + δ)`.
    let u : ℝ := max a (c₀ - δ)
    let v : ℝ := min b (c₀ + δ)
    have hau : a ≤ u := le_max_left _ _
    have hvb : v ≤ b := min_le_left _ _
    have huv : u ≤ v := by
      dsimp only [u, v]
      rw [max_le_iff, le_min_iff, le_min_iff]
      exact ⟨⟨hab.le, by linarith [hc₀_mem.1]⟩, ⟨by linarith [hc₀_mem.2], by linarith⟩⟩
    have hcont_exp : ContinuousOn (fun x => Complex.exp (↑(lam * φ x) * Complex.I))
        (Set.Icc a b) :=
      Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul hφ.continuousOn)).mul continuousOn_const)
    have hint_au : IntervalIntegrable (fun x => Complex.exp (↑(lam * φ x) * Complex.I))
        volume a u :=
      (hcont_exp.mono (by
        rw [Set.uIcc_of_le hau]; exact fun x hx => ⟨hx.1, hx.2.trans (huv.trans hvb)⟩
      )).intervalIntegrable
    have hint_uv : IntervalIntegrable (fun x => Complex.exp (↑(lam * φ x) * Complex.I))
        volume u v :=
      (hcont_exp.mono (by
        rw [Set.uIcc_of_le huv]; exact fun x hx => ⟨hau.trans hx.1, hx.2.trans hvb⟩
      )).intervalIntegrable
    have hint_vb : IntervalIntegrable (fun x => Complex.exp (↑(lam * φ x) * Complex.I))
        volume v b :=
      (hcont_exp.mono (by
        rw [Set.uIcc_of_le hvb]; exact fun x hx => ⟨(hau.trans huv).trans hx.1, hx.2⟩
      )).intervalIntegrable
    have hsplit_int : ∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I) =
        (∫ x in a..u, Complex.exp (↑(lam * φ x) * Complex.I)) +
        (∫ x in u..v, Complex.exp (↑(lam * φ x) * Complex.I)) +
        (∫ x in v..b, Complex.exp (↑(lam * φ x) * Complex.I)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv,
        intervalIntegral.integral_add_adjacent_intervals (hint_au.trans hint_uv) hint_vb]
    have hleft : ‖∫ x in a..u, Complex.exp (↑(lam * φ x) * Complex.I)‖ ≤ vdcConst k * δ := by
      by_cases hlt : a < u
      · have hu_eq : u = c₀ - δ := max_eq_right_of_lt (by
          by_contra hge; push Not at hge; linarith [max_eq_left hge])
        refine hsub_bd a u le_rfl hau (huv.trans hvb) fun x hx => ?_
        have h1 := hg_lb x ⟨hx.1, hx.2.trans (huv.trans hvb)⟩
        have h2 : δ ≤ |x - c₀| := by
          rw [abs_of_neg (by linarith [hx.2, hu_eq])]; linarith [hx.2, hu_eq]
        exact h2.trans h1
      · have hu_eq : u = a := le_antisymm (not_lt.mp hlt) hau
        rw [hu_eq, intervalIntegral.integral_same, norm_zero]
        exact mul_nonneg (vdcConst_pos k).le hδ0.le
    have hright : ‖∫ x in v..b, Complex.exp (↑(lam * φ x) * Complex.I)‖ ≤ vdcConst k * δ := by
      by_cases hlt : v < b
      · have hv_eq : v = c₀ + δ := min_eq_right_of_lt (by
          by_contra hge; push Not at hge; linarith [min_eq_left hge])
        refine hsub_bd v b (hau.trans huv) hvb le_rfl fun x hx => ?_
        have h1 := hg_lb x ⟨(hau.trans huv).trans hx.1, hx.2⟩
        have h2 : δ ≤ |x - c₀| := by
          rw [abs_of_pos (by linarith [hx.1, hv_eq])]; linarith [hx.1, hv_eq]
        exact h2.trans h1
      · have hv_eq : v = b := le_antisymm hvb (not_lt.mp hlt)
        rw [hv_eq, intervalIntegral.integral_same, norm_zero]
        exact mul_nonneg (vdcConst_pos k).le hδ0.le
    have hmid : ‖∫ x in u..v, Complex.exp (↑(lam * φ x) * Complex.I)‖ ≤ 2 * δ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (f := fun x => Complex.exp (↑(lam * φ x) * Complex.I))
        (a := u) (b := v) (fun x _ => by rw [Complex.norm_exp_ofReal_mul_I])
      rw [one_mul, abs_of_nonneg (sub_nonneg.mpr huv)] at h1
      have hlen : v - u ≤ 2 * δ := by
        have h1' : v ≤ c₀ + δ := min_le_right _ _
        have h2' : c₀ - δ ≤ u := le_max_right _ _
        linarith
      exact h1.trans hlen
    rw [hsplit_int, vdcConst_succ hk]
    calc ‖(∫ x in a..u, Complex.exp (↑(lam * φ x) * Complex.I)) +
            (∫ x in u..v, Complex.exp (↑(lam * φ x) * Complex.I)) +
            (∫ x in v..b, Complex.exp (↑(lam * φ x) * Complex.I))‖
        ≤ ‖(∫ x in a..u, Complex.exp (↑(lam * φ x) * Complex.I)) +
            (∫ x in u..v, Complex.exp (↑(lam * φ x) * Complex.I))‖ +
          ‖∫ x in v..b, Complex.exp (↑(lam * φ x) * Complex.I)‖ := norm_add_le _ _
      _ ≤ ‖∫ x in a..u, Complex.exp (↑(lam * φ x) * Complex.I)‖ +
          ‖∫ x in u..v, Complex.exp (↑(lam * φ x) * Complex.I)‖ +
          ‖∫ x in v..b, Complex.exp (↑(lam * φ x) * Complex.I)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ vdcConst k * δ + 2 * δ + vdcConst k * δ :=
          add_le_add (add_le_add hleft hmid) hright
      _ = (2 * vdcConst k + 2) * δ := by ring

set_option linter.unusedVariables false in
/-- **Van der Corput oscillatory integral lemma.** Let `k ≥ 1` and let
`φ ∈ C^k([a, b]; ℝ)` with `|φ^{(k)}(x)| ≥ 1` on `[a, b]`, where `φ'` is
monotone (in either direction) when `k = 1`. Then there is a constant
`c > 0` depending only on `k`, namely `c = 5 * 2 ^ (k - 1) - 2`, such
that for every `lam > 0`,
`‖∫ x in a..b, exp (i * lam * φ x)‖ ≤ c * lam ^ (-1 / k)`, and moreover for
every amplitude `ψ ∈ C^1([a, b]; ℂ)` and every `lam > 0`,
`‖∫ x in a..b, exp (i * lam * φ x) * ψ x‖ ≤ c * lam ^ (-1 / k) * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖)`.

All derivatives are interval derivatives on `Set.Icc a b`: `φ^{(k)}` is
`iteratedDerivWithin`, while `φ'` and `ψ'` are `derivWithin`. The constant is
chosen before `a`, `b`, `φ` and `lam`, so it is independent of them. No
integrability hypothesis is needed: the integrands are continuous on `[a, b]`
since `φ` and `ψ` are continuously differentiable there.

Sources: E. M. Stein, _Harmonic Analysis: Real-Variable Methods,
Orthogonality, and Oscillatory Integrals_, Princeton University Press (1993),
Ch. VIII, §1.2, Proposition 2 and Corollary, pp. 332–334
(https://doi.org/10.1515/9781400883929). -/
theorem van_der_corput_oscillatory_integral
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ c = 5 * (2 : ℝ) ^ (k - 1) - 2 ∧
      ∀ (a b : ℝ) (hab : a < b) (φ : ℝ → ℝ)
      (hφ : ContDiffOn ℝ k φ (Set.Icc a b))
      (hφk : ∀ x ∈ Set.Icc a b, 1 ≤ |iteratedDerivWithin k φ (Set.Icc a b) x|)
      (hmono : k = 1 → MonotoneOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b) ∨
        AntitoneOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b)),
      (∀ lam : ℝ, 0 < lam →
        ‖∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I)‖ ≤
          c * lam ^ (-1 / (k : ℝ))) ∧
      (∀ (ψ : ℝ → ℂ), ContDiffOn ℝ 1 ψ (Set.Icc a b) → ∀ lam : ℝ, 0 < lam →
        ‖∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I) * ψ x‖ ≤
          c * lam ^ (-1 / (k : ℝ)) *
            (‖ψ b‖ + ∫ x in a..b, ‖derivWithin ψ (Set.Icc a b) x‖)) := by
  refine ⟨vdcConst k, vdcConst_pos k, rfl, ?_⟩
  intro a b hab φ hφ hφk hmono
  refine ⟨fun lam hlam => vdc_unweighted k hk a b hab φ hφ hφk hmono lam hlam, ?_⟩
  intro ψ hψ lam hlam
  let M : ℝ := vdcConst k * lam ^ (-1 / (k : ℝ))
  have hM0 : 0 ≤ M := mul_nonneg (vdcConst_pos k).le (Real.rpow_pos_of_pos hlam _).le
  let E : ℝ → ℂ := fun x => Complex.exp (↑(lam * φ x) * Complex.I)
  let F : ℝ → ℂ := fun x => ∫ t in a..x, E t
  let ψ' : ℝ → ℂ := derivWithin ψ (Set.Icc a b)
  have hE_cont : ContinuousOn E (Set.Icc a b) :=
    Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul hφ.continuousOn)).mul continuousOn_const)
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) := hψ.continuousOn
  have hψ'_cont : ContinuousOn ψ' (Set.Icc a b) :=
    hψ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  -- Bound `‖F x‖ ≤ M` for every `x ∈ [a, b]`.
  have hF_bd : ∀ x ∈ Set.Icc a b, ‖F x‖ ≤ M := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · simp only [F, intervalIntegral.integral_same, norm_zero]; exact hM0
    · refine vdc_unweighted k hk a x hax φ
        (hφ.mono fun y hy => ⟨hy.1, hy.2.trans hx.2⟩)
        (fun y hy => by
          rw [iteratedDerivWithin_Icc_mono hax le_rfl hx.2 φ k hφ y hy]
          exact hφk y ⟨hy.1, hy.2.trans hx.2⟩)
        (fun hk1 => by
          have hφ1 : ContDiffOn ℝ 1 φ (Set.Icc a b) := by
            simpa [hk1] using hφ
          have hcongr : ∀ y ∈ Set.Icc a x,
              derivWithin φ (Set.Icc a x) y = derivWithin φ (Set.Icc a b) y := fun y hy => by
            simpa [iteratedDerivWithin_one] using
              iteratedDerivWithin_Icc_mono hax le_rfl hx.2 φ 1 hφ1 y hy
          rcases hmono hk1 with hm | ha
          · left; intro y hy z hz hyz
            rw [hcongr y hy, hcongr z hz]
            exact hm ⟨hy.1, hy.2.trans hx.2⟩ ⟨hz.1, hz.2.trans hx.2⟩ hyz
          · right; intro y hy z hz hyz
            rw [hcongr y hy, hcongr z hz]
            exact ha ⟨hy.1, hy.2.trans hx.2⟩ ⟨hz.1, hz.2.trans hx.2⟩ hyz)
        lam hlam
  -- Continuity and derivative of `F` on `[a, b]`.
  have hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (E x) x := by
    intro x hx
    have hint : IntervalIntegrable E volume a x :=
      (hE_cont.mono (by
        rw [Set.uIcc_of_le hx.1.le]; exact fun y hy => ⟨hy.1, hy.2.trans hx.2.le⟩
      )).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter E (𝓝 x) volume :=
      (hE_cont.mono (Set.Ioo_subset_Icc_self)).stronglyMeasurableAtFilter isOpen_Ioo x hx
    have hca : ContinuousAt E x := hE_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
    exact intervalIntegral.integral_hasDerivAt_right hint hsm hca
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    have hint : IntervalIntegrable E volume a b :=
      (hE_cont.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
    exact Set.uIcc_of_le hab.le ▸
      intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  -- Integration by parts via FTC on `F * ψ`.
  have hprod_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => F t * ψ t)
      (E x * ψ x + F x * ψ' x) x := by
    intro x hx
    have hψ_da : HasDerivAt ψ (ψ' x) x :=
      (hψ.differentiableOn (by norm_num) x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    exact (hF_deriv x hx).mul hψ_da
  have hint_Eψ : IntervalIntegrable (fun x => E x * ψ x) volume a b :=
    ((hE_cont.mul hψ_cont).mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
  have hint_Fψ' : IntervalIntegrable (fun x => F x * ψ' x) volume a b :=
    ((hF_cont.mul hψ'_cont).mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
  have hftc : ∫ x in a..b, (E x * ψ x + F x * ψ' x) = F b * ψ b - F a * ψ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (hF_cont.mul hψ_cont)
      hprod_deriv (hint_Eψ.add hint_Fψ')
  rw [intervalIntegral.integral_add hint_Eψ hint_Fψ'] at hftc
  have hFa : F a = 0 := intervalIntegral.integral_same
  rw [hFa, zero_mul, sub_zero] at hftc
  have hibp : ∫ x in a..b, E x * ψ x = F b * ψ b - ∫ x in a..b, F x * ψ' x :=
    eq_sub_of_add_eq hftc
  have hnorm_int : ‖∫ x in a..b, F x * ψ' x‖ ≤ M * ∫ x in a..b, ‖ψ' x‖ := by
    rw [← intervalIntegral.integral_const_mul]
    have h1 := intervalIntegral.norm_integral_le_integral_norm hab.le
      (f := fun x => F x * ψ' x) (μ := volume)
    have h2 : ∫ x in a..b, ‖F x * ψ' x‖ ≤ ∫ x in a..b, M * ‖ψ' x‖ := by
      refine intervalIntegral.integral_mono_on hab.le
        (((continuous_norm.comp_continuousOn (hF_cont.mul hψ'_cont)).mono
          (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable)
        (((continuousOn_const.mul (continuous_norm.comp_continuousOn hψ'_cont)).mono
          (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable)
        fun x hx => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hF_bd x hx) (norm_nonneg _)
    exact h1.trans h2
  calc ‖∫ x in a..b, E x * ψ x‖
      = ‖F b * ψ b - ∫ x in a..b, F x * ψ' x‖ := by rw [hibp]
    _ ≤ ‖F b * ψ b‖ + ‖∫ x in a..b, F x * ψ' x‖ := norm_sub_le _ _
    _ = ‖F b‖ * ‖ψ b‖ + ‖∫ x in a..b, F x * ψ' x‖ := by rw [norm_mul]
    _ ≤ M * ‖ψ b‖ + M * ∫ x in a..b, ‖ψ' x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hF_bd b ⟨hab.le, le_rfl⟩) (norm_nonneg _))
          hnorm_int
    _ = M * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by ring

end WantedExt.Analysis.VanDerCorputOscillatoryIntegralWanted
