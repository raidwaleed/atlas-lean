/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Interval.Set.Basic
public import MathlibExt.Dynamics.EquilibriumStability
import all MathlibExt.Dynamics.TranscriticalBifurcation
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.ODE.ExistUnique
import MathlibExt.Analysis.ODE.ScalarAutonomous
import Mathlib.Tactic

/-!
# Saddle-node bifurcation normal form

The saddle-node (fold) bifurcation of a scalar equation `ẋ = f (x, μ)`. The implicit function
theorem solves `f (x, μ) = 0` uniquely as `μ = φ x` on a small box. Differentiating `f (x, φ x) = 0`
twice gives `φ' 0 = 0` and `φ'' 0 = -f_{xx}(0, 0) / f_μ(0, 0) ≠ 0`, so `φ` has a strict extremum at
`0`. Since `f_x (x, φ x) = f_{xx}(0, 0) x + o(x)`, the linearization changes sign along the curve,
and the sign criteria for scalar equations give the stability of the two branches. At `μ = 0` the
field has one sign on both sides of `0`: solutions come in on one side and leave on the other.

## The question as first asked

This statement was first asked in a form that is false in two places.

* **The two equilibria were claimed for every `μ ∈ (-ε, ε)` with `σ μ > 0`** (`σ` as below), where
  `ε` also bounds the curve `φ` on `(-δ, δ)`. Take `f (x, μ) = μ - x ^ 2 - x ^ 3`. Then `σ = 1` and
  `φ x = x ^ 2 + x ^ 3`. On the right, `φ` comes as close as we like to `δ ^ 2 + δ ^ 3`, so
  `δ ^ 2 + δ ^ 3 ≤ ε`. On the left, `φ x = x ^ 2 * (1 + x) < δ ^ 2`. So `μ = δ ^ 2` lies in
  `(0, ε)`, but no equilibrium lies in `(-δ, 0)`. The statement below has a bound `ε₁ ≤ ε` of its
  own for this claim.
* **At `μ = 0`, on the repelling side, `0` was claimed to be not Lyapunov stable for the solutions
  on `[0, ∞)` that start there.** Take `f (x, μ) = μ - x ^ 2`. At `μ = 0` a solution that starts
  at `x₀ < 0` runs to `-∞` at the time `1 / |x₀|`, so no solution on `[0, ∞)` starts there, and the
  claim fails because it speaks of the constant solution `0` alone. The statement below follows a
  solution only until it has reached a fixed distance from `0`.

Everything else is as first asked.
-/

open Set Filter Metric
open scoped Topology
open MathlibExt.Dynamics.EquilibriumStability
open MathlibExt.Analysis.ODE

private theorem box_basis {P : ℝ × ℝ → Prop} (h : ∀ᶠ p in 𝓝 (0, 0), P p) :
    ∃ r > 0, ∀ p ∈ box r, P p := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨r, hr, fun p hp => hball p ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  simp only [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨hp.1, hp.2⟩

private theorem window_basis {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∃ r > 0, ∀ x ∈ window r, P x := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨r, hr, fun x hx => hball x ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact hx

/-- A field that points to the left on `[-r, r]` except at `0`: `0` attracts from the right, and
from every point on the left a solution reaches `-r` in finite time. -/
private theorem semistable_of_neg {F : ℝ → ℝ} {r : ℝ} {K : NNReal} (hr : 0 < r)
    (hL : LipschitzOnWith K F (Icc (-r) r)) (h0 : F 0 = 0)
    (hneg : ∀ y ∈ Icc (-r) r, y ≠ 0 → F y < 0) :
    IsGloballyAttracting (fun p => IsIntegralCurveOn p (fun _ y => F y) (Ici 0)) 0 (Ico 0 r) ∧
      ∀ x₀ ∈ Ioo (-r) 0, ∃ T > 0, ∃ p : ℝ → ℝ,
        IsIntegralCurveOn p (fun _ y => F y) (Icc 0 T) ∧ p 0 = x₀ ∧ p T = -r := by
  obtain ⟨g, hg, hFg⟩ := hL.extend_real
  have h0r : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hle : ∀ y ∈ Icc (-r) r, F y ≤ 0 := fun y hy => by
    rcases eq_or_ne y 0 with rfl | hne
    · exact h0.le
    · exact (hneg y hy hne).le
  constructor
  · intro p hp hp₀
    have hsub : Icc 0 (p 0) ⊆ Icc (-r) r := fun y hy => ⟨by linarith [hy.1], hy.2.trans hp₀.2.le⟩
    obtain ⟨q, hq₀, hqm, hq⟩ := exists_forall_hasDerivAt_mem_Icc hp₀.1 (hL.mono hsub) h0.ge
      (hle _ (hsub ⟨hp₀.1, le_rfl⟩)) 0 (⟨hp₀.1, le_rfl⟩ : p 0 ∈ Icc 0 (p 0))
    have hpc : ContinuousOn p (Ici 0) := fun t ht => (hp t ht).continuousWithinAt
    have hqc : ContinuousOn q (Ici 0) := fun t ht => (hq t ht).continuousAt.continuousWithinAt
    have huniq : ∀ T, 0 ≤ T → (∀ t ∈ Ico 0 T, p t ∈ Icc (-r) r) → EqOn p q (Icc 0 T) := by
      intro T hT hin
      refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => Icc (-r) r)
        (K := K) (fun _ _ => hL) (hpc.mono Icc_subset_Ici_self)
        (fun t ht => (hp t ht.1).mono (Ici_subset_Ici.mpr ht.1)) hin
        (hqc.mono Icc_subset_Ici_self) (fun t ht => (hq t ht.1).hasDerivWithinAt)
        (fun t ht => hsub (hqm t ht.1)) hq₀.symm
    have hbd : ∀ t, 0 ≤ t → |p t| < r := by
      by_contra hcon
      push Not at hcon
      have hcl : IsClosed (Ici (0 : ℝ) ∩ (fun t => |p t|) ⁻¹' Ici r) :=
        (continuous_abs.comp_continuousOn hpc).preimage_isClosed_of_isClosed isClosed_Ici
          isClosed_Ici
      have hne : (Ici (0 : ℝ) ∩ (fun t => |p t|) ⁻¹' Ici r).Nonempty := by
        obtain ⟨t, ht, h⟩ := hcon; exact ⟨t, ht, h⟩
      have hbb : BddBelow (Ici (0 : ℝ) ∩ (fun t => |p t|) ⁻¹' Ici r) := ⟨0, fun t ht => ht.1⟩
      have hm := hcl.csInf_mem hne hbb
      set T := sInf (Ici (0 : ℝ) ∩ (fun t => |p t|) ⁻¹' Ici r) with hTdef
      have hin : ∀ t ∈ Ico 0 T, p t ∈ Icc (-r) r := by
        intro t ht
        have hnot : ¬ r ≤ |p t| := fun h => absurd (csInf_le hbb ⟨ht.1, h⟩) (not_le.mpr ht.2)
        exact abs_le.mp (not_le.mp hnot).le
      have he := huniq T hm.1 hin ⟨hm.1, le_rfl⟩
      have h1 : r ≤ |p T| := hm.2
      rw [he, abs_of_nonneg (hqm T hm.1).1] at h1
      linarith [(hqm T hm.1).2, hp₀.2]
    have hmem : ∀ t, 0 ≤ t → p t ∈ Icc (-r) r := fun t ht => abs_le.mp (hbd t ht).le
    have hpg : IsIntegralCurveOn p (fun _ => g) (Ici 0) := fun t ht => by
      have h := hp t ht
      simp only at h ⊢
      rwa [hFg (hmem t ht)] at h
    exact (tendsto_of_forall_mem_Ioc_neg (LipschitzWith.locallyLipschitz hg) hpg hp₀.1
      (by rw [← hFg h0r, h0]) (fun y hy => by
        rw [← hFg (hsub ⟨hy.1.le, hy.2⟩)]
        exact hneg y (hsub ⟨hy.1.le, hy.2⟩) hy.1.ne')).2.2
  · intro x₀ hx₀
    have hsub : Icc (-r) 0 ⊆ Icc (-r) r := Icc_subset_Icc_right hr.le
    have hL' : LipschitzOnWith K (fun y => -F y) (Icc (-r) 0) := (hL.mono hsub).neg
    obtain ⟨q, hq₀, hqm, hq⟩ := exists_forall_hasDerivAt_mem_Icc (by linarith : -r ≤ 0) hL'
      (by linarith [hle (-r) ⟨le_rfl, by linarith⟩]) (by rw [h0, neg_zero]) 0
      (⟨le_rfl, by linarith⟩ : -r ∈ Icc (-r) 0)
    have hqc : ContinuousOn q (Ici 0) := fun t ht => (hq t ht).continuousAt.continuousWithinAt
    have hqg : IsIntegralCurveOn q (fun _ y => -g y) (Ici 0) := fun t ht => by
      have h := (hq t ht).hasDerivWithinAt (s := Ici 0)
      simp only at h ⊢
      rwa [hFg (hsub (hqm t ht))] at h
    have hlim : Tendsto q atTop (𝓝 0) :=
      (tendsto_of_forall_mem_Ico_pos (F := fun y => -g y) (LipschitzWith.locallyLipschitz hg.neg)
        hqg (by rw [hq₀]; linarith) (by rw [← hFg h0r, h0, neg_zero]) (fun y hy => by
          rw [hq₀] at hy
          have hy' : y ∈ Icc (-r) r := hsub ⟨hy.1, hy.2.le⟩
          rw [← hFg hy']
          linarith [hneg y hy' hy.2.ne])).2.2
    obtain ⟨t₁, ht₁, hq₁⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hlim.eventually (lt_mem_nhds hx₀.2))).exists
    obtain ⟨T, hT, hqT⟩ := intermediate_value_Icc ht₁ (hqc.mono Icc_subset_Ici_self)
      (show x₀ ∈ Icc (q 0) (q t₁) from ⟨by rw [hq₀]; exact hx₀.1.le, hq₁.le⟩)
    have hT0 : 0 < T := lt_of_le_of_ne hT.1 (by
      rintro rfl; rw [hq₀] at hqT; linarith [hx₀.1])
    refine ⟨T, hT0, fun t => q (T - t), fun t ht => ?_, by simpa using hqT, by simpa using hq₀⟩
    have h := (hq (T - t) (by simpa using ht.2)).comp_const_sub T t
    simpa using h.hasDerivWithinAt

/-- The mirror image of `semistable_of_neg`, for a field that points to the right. -/
private theorem semistable_of_pos {F : ℝ → ℝ} {r : ℝ} {K : NNReal} (hr : 0 < r)
    (hL : LipschitzOnWith K F (Icc (-r) r)) (h0 : F 0 = 0)
    (hpos : ∀ y ∈ Icc (-r) r, y ≠ 0 → 0 < F y) :
    IsGloballyAttracting (fun p => IsIntegralCurveOn p (fun _ y => F y) (Ici 0)) 0 (Ioc (-r) 0) ∧
      ∀ x₀ ∈ Ioo 0 r, ∃ T > 0, ∃ p : ℝ → ℝ,
        IsIntegralCurveOn p (fun _ y => F y) (Icc 0 T) ∧ p 0 = x₀ ∧ p T = r := by
  have hsym : ∀ y ∈ Icc (-r) r, -y ∈ Icc (-r) r := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hL' : LipschitzOnWith K (fun y => -F (-y)) (Icc (-r) r) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      have h := hL.dist_le_mul (-x) (hsym x hx) (-y) (hsym y hy)
      rwa [dist_neg_neg, ← dist_neg_neg (F (-x))] at h
  obtain ⟨hA, hR⟩ := semistable_of_neg hr hL' (by simp [h0]) (fun y hy hne => by
    linarith [hpos (-y) (hsym y hy) (neg_ne_zero.mpr hne)])
  constructor
  · intro p hp hp₀
    have h := hA (fun t => -p t) (fun t ht => by simpa using (hp t ht).fun_neg)
      ⟨by linarith [hp₀.2], by linarith [hp₀.1]⟩
    simpa using h.neg
  · intro x₀ hx₀
    obtain ⟨T, hT, p, hp, h1, h2⟩ := hR (-x₀) ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
    exact ⟨T, hT, fun t => -p t, fun t ht => by simpa using (hp t ht).fun_neg, by simp [h1],
      by simp [h2]⟩

/-- If `g 0 = 0` and `g'` has the sign of `x`, then `g` falls strictly before `0`, rises strictly
after it, and is positive elsewhere. -/
private theorem valley {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hc : ContinuousOn g (Ioo (-δ) δ))
    (h0 : g 0 = 0) (hd : ∀ x ∈ Ioo (-δ) δ, x ≠ 0 → 0 < x * deriv g x) :
    StrictMonoOn g (Ico 0 δ) ∧ StrictAntiOn g (Ioc (-δ) 0) ∧
      ∀ x ∈ Ioo (-δ) δ, x ≠ 0 → 0 < g x := by
  have h1 : StrictMonoOn g (Ico 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (hc.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩) fun x hx => ?_
    rw [interior_Ico] at hx
    exact (mul_pos_iff_of_pos_left hx.1).mp (hd x ⟨by linarith [hx.1], hx.2⟩ hx.1.ne')
  have h2 : StrictAntiOn g (Ioc (-δ) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (hc.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩) fun x hx => ?_
    rw [interior_Ioc] at hx
    have := hd x ⟨hx.1, by linarith [hx.2]⟩ hx.2.ne
    nlinarith [hx.2]
  refine ⟨h1, h2, fun x hx hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · have := h2 ⟨hx.1, h.le⟩ ⟨by linarith, le_rfl⟩ h; rwa [h0] at this
  · have := h1 ⟨le_rfl, hδ⟩ ⟨h.le, hx.2⟩ h; rwa [h0] at this

private theorem sign_eq_of_mul_pos {u v : ℝ} (h : 0 < u * v) : Real.sign u = Real.sign v := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [Real.sign_of_pos hu, Real.sign_of_pos hv]
  · rw [Real.sign_of_neg hu, Real.sign_of_neg hv]

/-- The partial derivative in the second variable; `dx`, from the transcritical module, is the one
in the first. -/
private noncomputable def dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ f p (0, 1)

private theorem dy_has {f : ℝ × ℝ → ℝ} {x μ : ℝ} (h : DifferentiableAt ℝ f (x, μ)) :
    HasDerivAt (fun ν => f (x, ν)) (dy f (x, μ)) μ :=
  h.hasFDerivAt.comp_hasDerivAt μ ((hasDerivAt_const μ x).prodMk (hasDerivAt_id μ))

/-- The derivative of `f` along the graph of `φ`. -/
private theorem along {f : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {x c : ℝ} (h : DifferentiableAt ℝ f (x, φ x))
    (hφ : HasDerivAt φ c x) :
    HasDerivAt (fun u => f (u, φ u)) (dx f (x, φ x) + c * dy f (x, φ x)) x := by
  have h1 : HasDerivAt (fun u => f (u, φ u)) (fderiv ℝ f (x, φ x) (1, c)) x :=
    h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk hφ)
  have h2 : ((1 : ℝ), c) = (1, 0) + c • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [h2, map_add, map_smul, smul_eq_mul] at h1
  exact h1

/-- **Saddle-node bifurcation normal form.** Let `U ⊆ ℝ²` be an open neighborhood of `(0, 0)`
and `f` twice continuously differentiable on `U`, with `f (0, 0) = 0`, `f_x(0, 0) = 0`,
`f_μ(0, 0) ≠ 0` and `f_{xx}(0, 0) ≠ 0` (partial derivatives written as iterated `deriv` of the
coordinate slices). Solutions of `ẋ = f (x, μ)` are taken on `[0, ∞)`, unless a finite time is
named. Then there are
`δ, ε > 0` with the box `(-δ, δ) × (-ε, ε)` inside `U`, and a function `φ`, twice continuously
differentiable on `(-δ, δ)` with values in `(-ε, ε)`, such that `φ 0 = 0`, `φ' 0 = 0`,
`φ'' 0 = -f_{xx}(0, 0) / f_μ(0, 0)`, and for `(x, μ)` in the box, `f (x, μ) = 0` exactly when
`μ = φ x`; every function with this last property agrees with `φ` on `(-δ, δ)`. With
`σ = -sgn (f_{xx}(0, 0) / f_μ(0, 0))`, and for some `ε₁` with `0 < ε₁ ≤ ε`:

1. if `μ ∈ (-ε, ε)` and `σ μ < 0`, `f (·, μ)` has no zero in `(-δ, δ)`;
2. for `μ = 0`, the only zero in `(-δ, δ)` is `0`, and it is semistable: for some `r > 0`,
   solutions starting in `[0, r)` tend to `0`, while from every point of `(-r, 0)` a solution
   reaches `-r` in finite time, or the same with the two sides exchanged;
3. if `μ ∈ (-ε₁, ε₁)` and `σ μ > 0`, the zeros in `(-δ, δ)` are exactly two points `x₋ < 0 < x₊`,
   both hyperbolic (`f_x ≠ 0` there), one locally asymptotically stable with `f_x < 0` (Lyapunov
   stable and attracting the solutions that start near it) and the other unstable with
   `f_x > 0` (not Lyapunov stable);

and `sgn f_x(x, φ x) = sgn (x f_{xx}(0, 0))` for `0 < |x| < δ`.

Sources: J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and
Bifurcations of Vector Fields*, Springer, 1983, Section 3.4, Theorem 3.4.1 (Sotomayor's
saddle-node criterion, pp. 148–150, https://doi.org/10.1007/978-1-4612-1140-2) (not read; unverified);
Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Springer, 2004, Chapter 3
(topological normal form of the fold bifurcation, https://doi.org/10.1007/978-1-4757-3978-7) (not read; unverified).
-/
public theorem saddle_node_bifurcation
    (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hU : IsOpen U) (h0U : (0, 0) ∈ U)
    (hf : ContDiffOn ℝ 2 f U)
    (hf0 : f (0, 0) = 0)
    (hfx : deriv (fun x => f (x, 0)) 0 = 0)
    (hfmu : deriv (fun μ => f (0, μ)) 0 ≠ 0)
    (hfxx : deriv (fun x => deriv (fun u => f (u, 0)) x) 0 ≠ 0) :
    ∃ δ > 0, ∃ ε > 0, ∃ φ : ℝ → ℝ,
      Ioo (-δ) δ ×ˢ Ioo (-ε) ε ⊆ U ∧
      ContDiffOn ℝ 2 φ (Ioo (-δ) δ) ∧
      MapsTo φ (Ioo (-δ) δ) (Ioo (-ε) ε) ∧
      φ 0 = 0 ∧ deriv φ 0 = 0 ∧
      deriv (deriv φ) 0 = -(deriv (fun x => deriv (fun u => f (u, 0)) x) 0 /
        deriv (fun μ => f (0, μ)) 0) ∧
      (∀ x ∈ Ioo (-δ) δ, ∀ μ ∈ Ioo (-ε) ε, f (x, μ) = 0 ↔ μ = φ x) ∧
      (∀ ψ : ℝ → ℝ, (∀ x ∈ Ioo (-δ) δ, ∀ μ ∈ Ioo (-ε) ε, f (x, μ) = 0 ↔ μ = ψ x) →
        EqOn ψ φ (Ioo (-δ) δ)) ∧
      (∀ μ ∈ Ioo (-ε) ε,
        -Real.sign (deriv (fun x => deriv (fun u => f (u, 0)) x) 0 /
          deriv (fun μ => f (0, μ)) 0) * μ < 0 →
        ∀ x ∈ Ioo (-δ) δ, f (x, μ) ≠ 0) ∧
      ((∀ x ∈ Ioo (-δ) δ, f (x, 0) = 0 ↔ x = 0) ∧
        ∃ r > 0,
          (IsGloballyAttracting (fun p => IsIntegralCurveOn p (fun _ y => f (y, 0)) (Ici 0))
              0 (Ico 0 r) ∧
            ∀ x₀ ∈ Ioo (-r) 0, ∃ T > 0, ∃ p : ℝ → ℝ,
              IsIntegralCurveOn p (fun _ y => f (y, 0)) (Icc 0 T) ∧ p 0 = x₀ ∧ p T = -r) ∨
          (IsGloballyAttracting (fun p => IsIntegralCurveOn p (fun _ y => f (y, 0)) (Ici 0))
              0 (Ioc (-r) 0) ∧
            ∀ x₀ ∈ Ioo 0 r, ∃ T > 0, ∃ p : ℝ → ℝ,
              IsIntegralCurveOn p (fun _ y => f (y, 0)) (Icc 0 T) ∧ p 0 = x₀ ∧ p T = r)) ∧
      (∃ ε₁ > 0, ε₁ ≤ ε ∧ ∀ μ ∈ Ioo (-ε₁) ε₁,
        0 < -Real.sign (deriv (fun x => deriv (fun u => f (u, 0)) x) 0 /
          deriv (fun μ => f (0, μ)) 0) * μ →
        ∃ xm ∈ Ioo (-δ) 0, ∃ xp ∈ Ioo 0 δ,
          (∀ x ∈ Ioo (-δ) δ, f (x, μ) = 0 ↔ x = xm ∨ x = xp) ∧
          deriv (fun u => f (u, μ)) xm ≠ 0 ∧ deriv (fun u => f (u, μ)) xp ≠ 0 ∧
          ((deriv (fun u => f (u, μ)) xm < 0 ∧ 0 < deriv (fun u => f (u, μ)) xp ∧
              (IsLyapunovStable (fun p => IsIntegralCurveOn p (fun _ y => f (y, μ)) (Ici 0))
                  xm univ ∧
                ∃ r > 0, IsGloballyAttracting
                  (fun p => IsIntegralCurveOn p (fun _ y => f (y, μ)) (Ici 0)) xm
                    (Ioo (xm - r) (xm + r))) ∧
              ¬ IsLyapunovStable (fun p => IsIntegralCurveOn p (fun _ y => f (y, μ)) (Ici 0))
                xp univ) ∨
            (0 < deriv (fun u => f (u, μ)) xm ∧ deriv (fun u => f (u, μ)) xp < 0 ∧
              ¬ IsLyapunovStable (fun p => IsIntegralCurveOn p (fun _ y => f (y, μ)) (Ici 0))
                xm univ ∧
              (IsLyapunovStable (fun p => IsIntegralCurveOn p (fun _ y => f (y, μ)) (Ici 0))
                  xp univ ∧
                ∃ r > 0, IsGloballyAttracting
                  (fun p => IsIntegralCurveOn p (fun _ y => f (y, μ)) (Ici 0)) xp
                    (Ioo (xp - r) (xp + r)))))) ∧
      (∀ x ∈ Ioo (-δ) δ, x ≠ 0 →
        Real.sign (deriv (fun u => f (u, φ x)) x) =
          Real.sign (x * deriv (fun x => deriv (fun u => f (u, 0)) x) 0)) := by
  -- names for the two partial derivatives that don't vanish
  set a : ℝ := deriv (fun x => deriv (fun u => f (u, 0)) x) 0 with ha
  set b : ℝ := deriv (fun μ => f (0, μ)) 0 with hb
  have hUn : ∀ p ∈ U, ContDiffAt ℝ 2 f p := fun p hp => (hf p hp).contDiffAt (hU.mem_nhds hp)
  have hf2 : ContDiffAt ℝ 2 f (0, 0) := hUn _ h0U
  have hdf : ∀ p ∈ U, DifferentiableAt ℝ f p := fun p hp => (hUn p hp).differentiableAt two_ne_zero
  have hD1 : ContDiffAt ℝ 1 (fderiv ℝ f) (0, 0) := hf2.fderiv_right (by norm_num)
  have hdx1 : ContDiffAt ℝ 1 (dx f) (0, 0) := hD1.clm_apply contDiffAt_const
  have hdy1 : ContDiffAt ℝ 1 (dy f) (0, 0) := hD1.clm_apply contDiffAt_const
  have hdx0 : dx f (0, 0) = 0 := (dx_has (hdf _ h0U)).deriv ▸ hfx
  have hdy0 : dy f (0, 0) = b := (dy_has (hdf _ h0U)).deriv.symm
  have hnearx : ∀ᶠ x : ℝ in 𝓝 0, (x, (0 : ℝ)) ∈ U :=
    (Continuous.continuousAt (by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ)))).eventually
      (hU.mem_nhds h0U)
  -- the slice at `μ = 0`
  have hE : HasDerivAt (fun x => dx f (x, 0)) a 0 := by
    have h1 : DifferentiableAt ℝ (fun x : ℝ => dx f (x, 0)) 0 :=
      (dx_has (hdx1.differentiableAt one_ne_zero)).differentiableAt
    have h2 : (fun x => deriv (fun u => f (u, 0)) x) =ᶠ[𝓝 0] fun x => dx f (x, 0) := by
      filter_upwards [hnearx] with x hx using (dx_has (hdf _ hx)).deriv
    rw [ha, h2.deriv_eq]
    exact h1.hasDerivAt
  -- the curve
  let F (p : ℝ × ℝ) := f p / b
  have hF : ContDiffAt ℝ 2 F (0, 0) := hf2.div_const b
  have hs : HasDerivAt (fun x => F (0, x)) 1 0 := by
    have h := (dy_has (hdf _ h0U)).div_const b
    rwa [hdy0, div_self hfmu] at h
  have hi : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ ℝ, ?_⟩
    exact (hasFDerivAt_iff_hasDerivAt.mpr hs).unique
      ((hF.differentiableAt two_ne_zero).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right 0 0))
  let φ := hF.implicitFunction two_ne_zero hi
  have hφ : ContDiffAt ℝ 2 φ 0 := hF.contDiffAt_implicitFunction two_ne_zero hi
  have hφ₀ : φ 0 = 0 := hF.implicitFunction_apply_self two_ne_zero hi
  have hroot : ∀ᶠ x in 𝓝 0, f (x, φ x) = 0 := by
    have h : ∀ᶠ x in 𝓝 0, F (x, φ x) = F (0, 0) :=
      hF.eventually_apply_implicitFunction two_ne_zero hi
    filter_upwards [h] with x hx
    simpa [F, hf0, hfmu] using hx
  have hiff : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), f p = 0 ↔ p.2 = φ p.1 := by
    have h : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), F p = F (0, 0) ↔ φ p.1 = p.2 :=
      hF.eventually_apply_eq_iff_implicitFunction two_ne_zero hi
    filter_upwards [h] with p hp
    have h1 : F p = F (0, 0) ↔ f p = 0 := by simp [F, hf0, hfmu]
    rw [← h1, hp, eq_comm]
  have hγ : ContinuousAt (fun x => (x, φ x)) 0 := continuousAt_id.prodMk hφ.continuousAt
  have hγ' : Tendsto (fun x => (x, φ x)) (𝓝 0) (𝓝 (0, 0)) := by
    have h := hγ.tendsto; simpa only [hφ₀] using h
  have hdφ : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ 2 φ x := hφ.eventually (by simp)
  have hslope : ∀ᶠ x in 𝓝 0, dx f (x, φ x) + deriv φ x * dy f (x, φ x) = 0 := by
    filter_upwards [hroot.eventually_nhds, hdφ, hγ'.eventually (hU.mem_nhds h0U)] with x h1 h2 h3
    have h4 := along (hdf _ h3) (h2.differentiableAt two_ne_zero).hasDerivAt
    have h5 : (fun u => f (u, φ u)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := h1
    exact h4.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h5)
  have hφ₁ : deriv φ 0 = 0 := by
    have h := hslope.self_of_nhds
    rw [hφ₀, hdx0, hdy0, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hfmu
  have hφd : HasDerivAt φ 0 0 := by
    have h := (hφ.differentiableAt two_ne_zero).hasDerivAt
    rwa [hφ₁] at h
  have hG : HasDerivAt (fun x => dx f (x, φ x)) a 0 := by
    have h1 : DifferentiableAt ℝ (dx f) (0, φ 0) := by
      rw [hφ₀]; exact hdx1.differentiableAt one_ne_zero
    have h2 := along h1 hφd
    have h3 : HasDerivAt (fun x => dx f (x, 0)) (dx (dx f) (0, 0)) 0 :=
      dx_has (hdx1.differentiableAt one_ne_zero)
    rw [zero_mul, add_zero, hφ₀] at h2
    rwa [hE.unique h3]
  have hH : DifferentiableAt ℝ (fun x => dy f (x, φ x)) 0 := by
    have h1 : DifferentiableAt ℝ (dy f) (0, φ 0) := by
      rw [hφ₀]; exact hdy1.differentiableAt one_ne_zero
    exact (along h1 hφd).differentiableAt
  have hG0 : dx f (0, φ 0) = 0 := by rw [hφ₀, hdx0]
  have hH0 : dy f (0, φ 0) = b := by rw [hφ₀, hdy0]
  have hdyne : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), 0 < dy f p * b := by
    have h : ContinuousAt (fun p => dy f p * b) (0, 0) := hdy1.continuousAt.mul continuousAt_const
    exact h.eventually (lt_mem_nhds (by simp only [hdy0]; exact mul_self_pos.mpr hfmu))
  have hφ₂ : deriv (deriv φ) 0 = -(a / b) := by
    have h1 : deriv φ =ᶠ[𝓝 0] fun x => -(dx f (x, φ x) / dy f (x, φ x)) := by
      filter_upwards [hslope, hγ'.eventually hdyne] with x h2 h3
      have h4 : dy f (x, φ x) ≠ 0 := by rintro h; rw [h, zero_mul] at h3; exact h3.false
      field_simp
      linarith
    have h2 := (hG.fun_div hH.hasDerivAt (by rw [hH0]; exact hfmu)).fun_neg
    rw [h1.deriv_eq, h2.deriv, hG0, hH0]
    field_simp
    ring
  have hsgn (u : ℝ → ℝ) (hu : HasDerivAt u a 0) (h0 : u 0 = 0) :
      ∀ᶠ x in 𝓝 0, x ≠ 0 → 0 < u x * (x * a) := by
    have h := ((ratio_limit hu h0).mul_const a).eventually
      (lt_mem_nhds (mul_self_pos.mpr hfxx))
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with x hx hne
    have h1 := hx hne
    have h2 : u x * (x * a) = (u x / x * a) * (x * x) := by field_simp
    rw [h2]
    exact mul_pos h1 (mul_self_pos.mpr hne)
  -- one box for everything
  have hUev : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), p ∈ U := hU.mem_nhds h0U
  obtain ⟨ε, hε, hbox⟩ := box_basis (hUev.and (hiff.and hdyne))
  have hwin : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ window ε := isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩
  have hφwin : ∀ᶠ x in 𝓝 (0 : ℝ), φ x ∈ window ε :=
    hφ.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hφ₀]; exact ⟨by linarith, hε⟩))
  obtain ⟨δ, hδ, hw⟩ := window_basis (hwin.and (hφwin.and (hdφ.and (hslope.and
    ((hsgn _ hG hG0).and (hsgn _ hE hdx0))))))
  have hw1 : ∀ x ∈ window δ, x ∈ window ε := fun x hx => (hw x hx).1
  have hw2 : ∀ x ∈ window δ, φ x ∈ window ε := fun x hx => (hw x hx).2.1
  have hw3 : ∀ x ∈ window δ, ContDiffAt ℝ 2 φ x := fun x hx => (hw x hx).2.2.1
  have hw4 : ∀ x ∈ window δ, dx f (x, φ x) + deriv φ x * dy f (x, φ x) = 0 :=
    fun x hx => (hw x hx).2.2.2.1
  have hw5 : ∀ x ∈ window δ, x ≠ 0 → 0 < dx f (x, φ x) * (x * a) :=
    fun x hx => (hw x hx).2.2.2.2.1
  have hw6 : ∀ x ∈ window δ, x ≠ 0 → 0 < dx f (x, 0) * (x * a) :=
    fun x hx => (hw x hx).2.2.2.2.2
  have hzero : ∀ x ∈ window δ, ∀ μ ∈ window ε, f (x, μ) = 0 ↔ μ = φ x :=
    fun x hx μ hμ => (hbox (x, μ) ⟨hw1 x hx, hμ⟩).2.1
  have hinU : ∀ x ∈ window δ, ∀ μ ∈ window ε, (x, μ) ∈ U :=
    fun x hx μ hμ => (hbox (x, μ) ⟨hw1 x hx, hμ⟩).1
  have h0δ : (0 : ℝ) ∈ window δ := ⟨by linarith, hδ⟩
  have h0ε : (0 : ℝ) ∈ window ε := ⟨by linarith, hε⟩
  -- the curve, turned so that it opens upwards
  set κ : ℝ := -(a * b) with hκ
  have hκ0 : κ ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hfxx hfmu)
  have hcφ : ContinuousOn (fun x => κ * φ x) (window δ) := fun x hx =>
    ((hw3 x hx).continuousAt.const_mul κ).continuousWithinAt
  obtain ⟨hmono, hanti, hup⟩ := valley hδ hcφ (by simp [hφ₀]) fun x hx hne => by
    have h1 : deriv (fun x => κ * φ x) x = κ * deriv φ x :=
      deriv_const_mul κ ((hw3 x hx).differentiableAt two_ne_zero)
    have h2 := hw4 x hx
    have h3 := hw5 x hx hne
    have h4 := (hbox (x, φ x) ⟨hw1 x hx, hw2 x hx⟩).2.2
    rw [h1]
    have h5 : dy f (x, φ x) ≠ 0 := by rintro h; rw [h, zero_mul] at h4; exact h4.false
    have h6 : x * (κ * deriv φ x) * (dy f (x, φ x)) ^ 2
        = dx f (x, φ x) * (x * a) * (dy f (x, φ x) * b) := by
      have h7 : deriv φ x * dy f (x, φ x) = -dx f (x, φ x) := by linarith
      calc x * (κ * deriv φ x) * (dy f (x, φ x)) ^ 2
          = x * κ * dy f (x, φ x) * (deriv φ x * dy f (x, φ x)) := by ring
        _ = _ := by rw [h7, hκ]; ring
    have h8 : 0 < x * (κ * deriv φ x) * (dy f (x, φ x)) ^ 2 := by rw [h6]; exact mul_pos h3 h4
    exact (mul_pos_iff_of_pos_right (by positivity)).mp h8
  have hφne : ∀ x ∈ window δ, φ x = 0 ↔ x = 0 := fun x hx => by
    refine ⟨fun h => ?_, fun h => by rw [h, hφ₀]⟩
    by_contra hne
    have := hup x hx hne
    simp [h] at this
  have hσ : ∀ μ : ℝ, (-Real.sign (a / b) * μ < 0 ↔ κ * μ < 0) ∧
      (0 < -Real.sign (a / b) * μ ↔ 0 < κ * μ) := fun μ => by
    rcases lt_or_gt_of_ne (div_ne_zero hfxx hfmu) with h | h
    · have hk : 0 < κ := by
        have : a / b * (b * b) = a * b := by field_simp
        have h2 := mul_neg_of_neg_of_pos h (mul_self_pos.mpr hfmu)
        rw [hκ]; linarith
      rw [Real.sign_of_neg h]
      constructor
      · constructor <;> intro h' <;> nlinarith
      · constructor <;> intro h' <;> nlinarith
    · have hk : κ < 0 := by
        have : a / b * (b * b) = a * b := by field_simp
        have h2 := mul_pos h (mul_self_pos.mpr hfmu)
        rw [hκ]; linarith
      rw [Real.sign_of_pos h]
      constructor <;> constructor <;> intro h' <;> nlinarith
  refine ⟨δ, hδ, ε, hε, φ, fun p hp => hinU p.1 hp.1 p.2 hp.2,
    fun x hx => (hw3 x hx).contDiffWithinAt, hw2, hφ₀, hφ₁, hφ₂, hzero, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ x hx
    exact ((hψ x hx (φ x) (hw2 x hx)).mp ((hzero x hx _ (hw2 x hx)).mpr rfl)).symm
  · intro μ hμ hneg x hx h
    have h1 := (hσ μ).1.mp hneg
    rw [(hzero x hx μ hμ).mp h] at h1
    rcases eq_or_ne x 0 with rfl | hne
    · simp [hφ₀] at h1
    · exact absurd h1 (not_lt.mpr (hup x hx hne).le)
  · refine ⟨fun x hx => by rw [hzero x hx 0 h0ε, eq_comm, hφne x hx], δ / 2, by linarith, ?_⟩
    have hsub : Icc (-(δ / 2)) (δ / 2) ⊆ window δ := fun y hy =>
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hslice : ContDiffOn ℝ 1 (fun y => f (y, 0)) (Icc (-(δ / 2)) (δ / 2)) := fun y hy =>
      (((hUn _ (hinU y (hsub hy) 0 h0ε)).of_le one_le_two).comp y
        (by fun_prop : ContDiffAt ℝ 1 (fun y : ℝ => (y, (0 : ℝ))) y)).contDiffWithinAt
    obtain ⟨K, hK⟩ := hslice.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
    have hval := valley (g := fun y => a * f (y, 0)) hδ
      (fun y hy => ((hdf _ (hinU y hy 0 h0ε)).continuousAt.comp_of_eq
        (by fun_prop : ContinuousAt (fun y : ℝ => (y, (0 : ℝ))) y) rfl).const_mul a
          |>.continuousWithinAt) (by simp [hf0]) (fun y hy hne => by
        have h1 := (dx_has (hdf _ (hinU y hy 0 h0ε))).const_mul a
        rw [h1.deriv]
        linarith [hw6 y hy hne])
    rcases lt_or_gt_of_ne hfxx with h | h
    · left
      exact semistable_of_neg (by linarith) hK hf0 fun y hy hne => by
        have h1 : 0 < a * f (y, 0) := hval.2.2 y (hsub hy) hne
        nlinarith
    · right
      exact semistable_of_pos (by linarith) hK hf0 fun y hy hne => by
        have h1 : 0 < a * f (y, 0) := hval.2.2 y (hsub hy) hne
        nlinarith
  · have hR : δ / 2 ∈ window δ := ⟨by linarith, by linarith⟩
    have hLm : -(δ / 2) ∈ window δ := ⟨by linarith, by linarith⟩
    have hRp := hup _ hR (by linarith)
    have hLp := hup _ hLm (by linarith)
    have hκa : 0 < |κ| := abs_pos.mpr hκ0
    refine ⟨min (κ * φ (δ / 2)) (κ * φ (-(δ / 2))) / |κ|, div_pos (lt_min hRp hLp) hκa, ?_, ?_⟩
    · rw [div_le_iff₀ hκa]
      refine (min_le_left _ _).trans ?_
      calc κ * φ (δ / 2) ≤ |κ * φ (δ / 2)| := le_abs_self _
        _ = |φ (δ / 2)| * |κ| := by rw [abs_mul, mul_comm]
        _ ≤ ε * |κ| := by gcongr; exact (abs_lt.mpr (hw2 _ hR)).le
    · intro μ hμ hpos
      have h1 : 0 < κ * μ := (hσ μ).2.mp hpos
      have h2 : κ * μ < min (κ * φ (δ / 2)) (κ * φ (-(δ / 2))) := by
        have h3 : |μ| < min (κ * φ (δ / 2)) (κ * φ (-(δ / 2))) / |κ| := abs_lt.mpr hμ
        rw [lt_div_iff₀ hκa] at h3
        calc κ * μ ≤ |κ * μ| := le_abs_self _
          _ = |μ| * |κ| := by rw [abs_mul, mul_comm]
          _ < _ := h3
      obtain ⟨xp, hxp, hp⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ δ / 2)
        (hcφ.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (show κ * μ ∈ Ioo (κ * φ 0) (κ * φ (δ / 2)) from
          ⟨by simpa [hφ₀] using h1, h2.trans_le (min_le_left _ _)⟩)
      obtain ⟨xm, hxm, hm⟩ := intermediate_value_Ioo' (by linarith : -(δ / 2) ≤ (0 : ℝ))
        (hcφ.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (show κ * μ ∈ Ioo (κ * φ 0) (κ * φ (-(δ / 2))) from
          ⟨by simpa [hφ₀] using h1, h2.trans_le (min_le_right _ _)⟩)
      have hxp' : xp ∈ window δ := ⟨by linarith [hxp.1], by linarith [hxp.2]⟩
      have hxm' : xm ∈ window δ := ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
      have hφp : φ xp = μ := mul_left_cancel₀ hκ0 hp
      have hφm : φ xm = μ := mul_left_cancel₀ hκ0 hm
      have hμε : μ ∈ window ε := hφp ▸ hw2 xp hxp'
      have hdp : HasDerivAt (fun u => f (u, μ)) (dx f (xp, φ xp)) xp := by
        rw [hφp]; exact dx_has (hdf _ (hinU xp hxp' μ hμε))
      have hdm : HasDerivAt (fun u => f (u, μ)) (dx f (xm, φ xm)) xm := by
        rw [hφm]; exact dx_has (hdf _ (hinU xm hxm' μ hμε))
      have hzp : f (xp, μ) = 0 := (hzero xp hxp' μ hμε).mpr hφp.symm
      have hzm : f (xm, μ) = 0 := (hzero xm hxm' μ hμε).mpr hφm.symm
      have hsp := hw5 xp hxp' hxp.1.ne'
      have hsm := hw5 xm hxm' hxm.2.ne
      have hCD : ∀ s ⊆ window δ, ContDiffOn ℝ 1 (fun u => f (u, μ)) s := fun s hs y hy =>
        (((hUn _ (hinU y (hs hy) μ hμε)).of_le one_le_two).comp y
          (by fun_prop : ContDiffAt ℝ 1 (fun y : ℝ => (y, μ)) y)).contDiffWithinAt
      have hord : window δ |>.OrdConnected := ordConnected_Ioo
      refine ⟨xm, ⟨by linarith [hxm.1], hxm.2⟩, xp, ⟨hxp.1, by linarith [hxp.2]⟩, ?_, ?_⟩
      · intro x hx
        rw [hzero x hx μ hμε]
        constructor
        · intro h
          have h3 : κ * φ x = κ * μ := by rw [h]
          rcases le_total 0 x with h0 | h0
          · exact .inr (hmono.injOn ⟨h0, hx.2⟩ ⟨hxp.1.le, hxp'.2⟩ (h3.trans hp.symm))
          · exact .inl (hanti.injOn ⟨hx.1, h0⟩ ⟨hxm'.1, hxm.2.le⟩ (h3.trans hm.symm))
        · rintro (rfl | rfl)
          · exact hφm.symm
          · exact hφp.symm
      · rw [hdm.deriv, hdp.deriv]
        rcases lt_or_gt_of_ne hfxx with h | h
        · have hp1 : dx f (xp, φ xp) < 0 := by
            by_contra hc
            have := mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hc)
              (mul_neg_of_pos_of_neg hxp.1 h).le
            linarith
          have hm1 : 0 < dx f (xm, φ xm) := by
            by_contra hc
            have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (mul_pos_of_neg_of_neg hxm.2 h).le
            linarith
          refine ⟨hm1.ne', hp1.ne, .inr ⟨hm1, hp1, ?_, ?_⟩⟩
          · exact unstable_of_pos (hxm.2.trans hxp.1).ne hzm hzp hdm hm1
              (hCD _ (hord.uIcc_subset hxm' hxp'))
          · exact stable_of_neg hzp hdp hp1
        · have hp1 : 0 < dx f (xp, φ xp) := by
            by_contra hc
            have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (mul_pos hxp.1 h).le
            linarith
          have hm1 : dx f (xm, φ xm) < 0 := by
            by_contra hc
            have := mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hc)
              (mul_neg_of_neg_of_pos hxm.2 h).le
            linarith
          refine ⟨hm1.ne, hp1.ne', .inl ⟨hm1, hp1, ?_, ?_⟩⟩
          · exact stable_of_neg hzm hdm hm1
          · exact unstable_of_pos (hxm.2.trans hxp.1).ne' hzp hzm hdp hp1
              (hCD _ (hord.uIcc_subset hxp' hxm'))
  · intro x hx hne
    rw [(dx_has (hdf _ (hinU x hx _ (hw2 x hx)))).deriv]
    exact sign_eq_of_mul_pos (hw5 x hx hne)
