/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ParametricCircleIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-!
# Parameter derivatives of a Cauchy coefficient integral

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (2009), Note VI.7, p. 389
(not read; unverified).
-/

namespace MathlibExt.Analysis.Complex

open Metric Filter Topology MeasureTheory

/-- **Differentiation in the exponent.** Fix a natural number $n$ and $0<r<1$. On the circle
$|w|=r$ let $L(w)=-\operatorname{Log}(1-w)$ with the principal logarithm. The Cauchy coefficient
integral of $\exp(sL(w))$ with kernel $w^{-n-1}$ and normalizing factor $1/(2\pi i)$ is entire
in $s$. At each $s\in\mathbb C$ its complex derivative of order $k\ge 0$ has the same integral
formula with an additional factor $L(w)^k$.

Source: Flajolet and Sedgewick (2009), Note VI.7, p. 389 (not read; unverified). -/
public theorem cauchy_coefficient_exponent_derivative (n : ℕ) {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    let L := fun w : ℂ => -Complex.log (1 - w)
    let I := fun s : ℂ => (2 * Real.pi * Complex.I)⁻¹ *
      (∮ w in C(0, r), Complex.exp (s * L w) / w ^ (n + 1))
    (∀ s, AnalyticAt ℂ I s) ∧ ∀ (k : ℕ) (s : ℂ), iteratedDeriv k I s =
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ w in C(0, r), L w ^ k * Complex.exp (s * L w) / w ^ (n + 1)) := by
  intro L I
  let F := fun (k : ℕ) (s w : ℂ) => L w ^ k * Complex.exp (s * L w) / w ^ (n + 1)
  let J := fun (k : ℕ) (s : ℂ) => (2 * Real.pi * Complex.I)⁻¹ * (∮ w in C(0, r), F k s w)
  have hnorm {w : ℂ} (h : w ∈ sphere (0 : ℂ) |r|) : ‖w‖ = r := by
    simpa [mem_sphere, dist_zero_right, abs_of_pos hr] using h
  have hcont (k : ℕ) (s w : ℂ) (hw : w ∈ sphere (0 : ℂ) |r|) :
      ContinuousAt (fun p : ℂ × ℂ => F k p.1 p.2) (s, w) := by
    have slit : 1 - w ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      rw [Complex.sub_re, Complex.one_re]
      exact sub_pos.mpr ((Complex.re_le_norm w).trans_lt ((hnorm hw).trans_lt h1))
    have hL : ContinuousAt (fun p : ℂ × ℂ => L p.2) (s, w) :=
      ((continuousAt_const.sub continuousAt_snd).clog slit).neg
    have hn : w ≠ 0 := norm_pos_iff.mp ((hnorm hw).symm ▸ hr)
    exact ((hL.pow k).mul (continuousAt_fst.mul hL).cexp).div
      (continuousAt_snd.pow (n + 1)) (pow_ne_zero _ hn)
  have hc (k s) : ContinuousOn (F k s) (sphere (0 : ℂ) |r|) := fun w hw =>
    ((hcont k s w hw).comp (f := fun z => (s, z))
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have meas (k s) : Continuous (fun θ => F k s (circleMap 0 r θ)) :=
    (hc k s).comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
  have step (k s) : HasDerivAt (J k) (J (k + 1) s) s := by
    obtain ⟨B, hb⟩ := ((isCompact_closedBall s 1).prod (isCompact_sphere (0 : ℂ) |r|))
      |>.exists_bound_of_continuousOn (f := fun p => F (k + 1) p.1 p.2)
        (fun p hp => (hcont _ _ _ hp.2).continuousWithinAt)
    have der (w z : ℂ) : HasDerivAt (fun t => F k t w) (F (k + 1) z w) z := by
      have h := (((hasDerivAt_id' z).mul_const (L w)).cexp.const_mul (L w ^ k)).div_const
        (w ^ (n + 1))
      convert h using 1
      unfold F
      rw [pow_succ]
      ring
    have h := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le (F := F k)
      (F' := F (k + 1)) (x₀ := s) (c := 0) (R := r) (bound := fun _ => B)
      (closedBall_mem_nhds s zero_lt_one) (Eventually.of_forall fun z =>
        (meas k z).aestronglyMeasurable) (hc k s).circleIntegrable'
      (meas (k + 1) s).aestronglyMeasurable (fun w hw z hz => hb (z, w) ⟨hz, hw⟩)
      continuousOn_const.circleIntegrable' (fun w _ z _ => der w z)
    exact h.2.const_mul _
  have base : I = J 0 := by simp [J, I, F]
  have all (k : ℕ) : iteratedDeriv k I = J k := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun s => (step k s).deriv
  have hd : Differentiable ℂ I := base.symm ▸ (show Differentiable ℂ (J 0) from
    fun s => (step 0 s).differentiableAt)
  exact ⟨hd.analyticAt, fun k s => congrFun (all k) s⟩

end MathlibExt.Analysis.Complex
