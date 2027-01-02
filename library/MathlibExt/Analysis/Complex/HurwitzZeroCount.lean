/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import MathlibExt.Analysis.PotentialTheory.LittlewoodHarmonicDiscs
public import MathlibExt.Analysis.TuranThreeValueBoundedDistribution
public import MathlibExt.Geometry.Euclidean.ApollonianCirclePacking
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import MathlibExt.Analysis.Complex.Rouche

/-!
# Hurwitz's theorem on zeros in a disc

If holomorphic functions `F n` on an open set `U ⊆ ℂ` converge to `f` uniformly on every compact
subset of `U`, and `f` has no zero on a circle whose closed disc lies in `U`, then from some index
on each `F n` has as many zeros in the open disc as `f`, counted with multiplicity.

The closed disc is `MathlibExt.Analysis.AMR22Problem7040Wanted.closedDisc` from
`MathlibExt.Analysis.PotentialTheory.LittlewoodHarmonicDiscs`.

## Main results

* `MathlibExt.Analysis.Complex.Hurwitz.exists_forall_ge_finsum_rootMult_eq`: Hurwitz's theorem
  on zeros in a disc.

## References

* [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*, version 1.10
  (November 5, 2026) (§5.4.3, Theorem 5.4.6, p. 142, specialized to a positively oriented
  circle; the disc formulation is discussed on p. 143)][lebl2026gcca] (not read; unverified).
* The repository page
  `graph/roadmap/Analysis/complex-analysis/cauchy-theory/normal-families/hurwitz-zero-count.md`
  states this theorem.
-/

public section

namespace MathlibExt.Analysis.Complex.Hurwitz

open Filter Metric Set
open MathlibExt.Analysis.AMR22Problem7040Wanted (closedDisc)
open MathlibExt.Geometry.Euclidean.ApollonianCirclePacking (PlaneCircle)
open MathlibExt.Analysis.TuranThreeValueBoundedDistributionWanted (rootMult)

private theorem closedDisc_eq_closedBall (z : ℂ) (r : ℝ) : closedDisc z r = closedBall z r := by
  ext w
  simp [closedDisc, mem_closedBall, dist_eq_norm]

-- On the open ball, the multiplicity of a root of `h = 0` is the value of the divisor of `h`.
private theorem indicator_rootMult_eq {h : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hh : AnalyticOnNhd ℂ h (closedBall c R)) {w : ℂ} (hw : w ∈ closedBall c R)
    (hw0 : h w ≠ 0) (z : ℂ) :
    (ball c R).indicator (fun z => rootMult h 0 z) z =
      (((MeromorphicOn.divisor h (ball c R) z).toNat : ℕ) : ℕ∞) := by
  by_cases hz : z ∈ ball c R
  · rw [indicator_of_mem hz]
    have hzc : z ∈ closedBall c R := ball_subset_closedBall hz
    have hA : AnalyticOnNhd ℂ h (ball c R) := hh.mono ball_subset_closedBall
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1
      (hh.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected hw hzc
        (by rw [(hh w hw).analyticOrderAt_eq_zero.2 hw0]; exact ENat.zero_ne_top))
    have hsub : (fun t => h t - 0) = h := funext fun t => sub_zero (h t)
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hz, ← hk]
    simp only [rootMult, hsub, (hh z hzc).meromorphicOrderAt_eq, ← hk]
    simp only [ENat.map_natCast, WithTop.coe_ne_top, ite_false, Int.toNat_natCast,
      WithTop.untop₀_coe, WithTop.untopD_coe]
  · rw [indicator_of_notMem hz]
    simp [hz]

-- Casting a finite sum of nonnegative integers to `ℕ∞` through `ℕ`.
private theorem finsum_natCast_toNat {α : Type*} (d : α → ℤ) (hd : ∀ z, 0 ≤ d z) :
    ∑ᶠ z, (((d z).toNat : ℕ) : ℕ∞) = (((∑ᶠ z, d z).toNat : ℕ) : ℕ∞) := by
  have hsupp : Function.support (fun z => (((d z).toNat : ℕ) : ℕ∞)) = Function.support d := by
    ext z
    simp only [Function.mem_support, ne_eq, Nat.cast_eq_zero, Int.toNat_eq_zero, not_le]
    constructor
    · intro h h0
      omega
    · intro h
      exact lt_of_le_of_ne (hd z) (Ne.symm h)
  by_cases hs : (Function.support d).Finite
  · have hs' : (Function.support fun z => (d z).toNat).Finite := by
      refine hs.subset fun z hz => ?_
      simp only [Function.mem_support, ne_eq, Int.toNat_eq_zero, not_le] at hz ⊢
      omega
    have e1 : ∑ᶠ z, d z = ((∑ᶠ z, (d z).toNat : ℕ) : ℤ) := by
      have := (Nat.castAddMonoidHom ℤ).map_finsum hs'
      simp only [Nat.coe_castAddMonoidHom] at this
      rw [this]
      exact finsum_congr fun z => (Int.toNat_of_nonneg (hd z)).symm
    have e2 := (Nat.castAddMonoidHom ℕ∞).map_finsum hs'
    simp only [Nat.coe_castAddMonoidHom] at e2
    rw [e1, Int.toNat_natCast, e2]
  · rw [finsum_of_infinite_support hs, finsum_of_infinite_support (by rwa [hsupp])]
    simp

-- The zero count of `h` in the open ball is the total of its divisor there.
private theorem finsum_mem_rootMult_eq {h : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hh : AnalyticOnNhd ℂ h (closedBall c R)) {w : ℂ} (hw : w ∈ closedBall c R)
    (hw0 : h w ≠ 0) :
    ∑ᶠ z ∈ ball c R, rootMult h 0 z =
      (((∑ᶠ z, MeromorphicOn.divisor h (ball c R) z).toNat : ℕ) : ℕ∞) := by
  rw [finsum_mem_def, finsum_congr (indicator_rootMult_eq hh hw hw0)]
  exact finsum_natCast_toNat _ fun z =>
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hh.mono ball_subset_closedBall) z

/-- **Hurwitz's theorem on zeros in a disc.** Let $U \subseteq \mathbb{C}$ be open, and let
$f_n : U \to \mathbb{C}$ ($n \in \mathbb{N}$) be holomorphic functions, each with a complex
derivative at every point of $U$, that converge to a function $f$ uniformly on every compact
subset of $U$. Let $C$ be a circle in the plane, with center $a$ and radius $r > 0$, whose closed
disc $\{z : |z - a| \le r\}$ lies in $U$. If $f$ is nonzero everywhere on $C$, that is, on
$|z - a| = r$, then there is an $N \ge 1$ such that, for each $n \ge N$, the zero counts of
$f_n$ and $f$ in the open disc $|z - a| < r$ agree, counting each zero with its multiplicity:
$\sum_{|z - a| < r} m_{f_n}(z) = \sum_{|z - a| < r} m_f(z)$, where $m_g(z)$ is the multiplicity of
$z$ as a root of the equation $g = 0$. The Lean proof is written here: it applies Rouché's
theorem on a disc, `MathlibExt.Analysis.Complex.Rouche.rouche_closedBall`, to $f$ and $f_n - f$.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*, version 1.10
(November 5, 2026) (§5.4.3, Theorem 5.4.6, p. 142, specialized to a positively oriented circle;
the disc formulation is discussed on p. 143)][lebl2026gcca] (not read; unverified). -/
theorem exists_forall_ge_finsum_rootMult_eq {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℂ → ℂ}
    {f : ℂ → ℂ} (hF : ∀ n, ∀ z ∈ U, ∃ F' : ℂ →L[ℂ] ℂ, HasFDerivAt (F n) F' z)
    (hlim : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn F f atTop K)
    (C : PlaneCircle) (hC : closedDisc C.center C.radius ⊆ U)
    (hf : ∀ z ∈ C.toSphere, f z ≠ 0) :
    ∃ N ≥ 1, ∀ n ≥ N,
      ∑ᶠ z ∈ ball C.center C.radius, rootMult (F n) 0 z =
        ∑ᶠ z ∈ ball C.center C.radius, rootMult f 0 z := by
  set c := C.center
  set R := C.radius
  have hR : 0 < R := C.radius_pos
  have hball : closedBall c R ⊆ U := by
    rw [← closedDisc_eq_closedBall]
    exact hC
  have hsph : sphere c R ⊆ U := sphere_subset_closedBall.trans hball
  have hf' : ∀ z ∈ sphere c R, f z ≠ 0 := fun z hz =>
    hf z (EuclideanGeometry.mem_sphere.2 (mem_sphere.1 hz))
  have hFd : ∀ n, DifferentiableOn ℂ (F n) U := fun n z hz => by
    obtain ⟨F', hF'⟩ := hF n z hz
    exact hF'.differentiableAt.differentiableWithinAt
  have hloc : TendstoLocallyUniformlyOn F f atTop U :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 hlim
  have hfd : DifferentiableOn ℂ f U := hloc.differentiableOn (Eventually.of_forall hFd) hU
  have hfA : AnalyticOnNhd ℂ f (closedBall c R) := (hfd.analyticOnNhd hU).mono hball
  have hFA : ∀ n, AnalyticOnNhd ℂ (F n) (closedBall c R) := fun n =>
    ((hFd n).analyticOnNhd hU).mono hball
  have hw : c + R ∈ sphere c R := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
  have hwc : c + R ∈ closedBall c R := sphere_subset_closedBall hw
  -- The modulus of `f` has a positive minimum `m` on the circle.
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere c R).exists_isMinOn ⟨_, hw⟩
    (hfd.continuousOn.mono hsph).norm
  have hm : 0 < ‖f z₀‖ := norm_pos_iff.2 (hf' z₀ hz₀)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.1 (hlim _ hsph (isCompact_sphere c R)) _ hm)
  refine ⟨max N 1, le_max_right _ _, fun n hn => ?_⟩
  -- Uniform convergence on the circle eventually gives `‖F n - f‖ < ‖f‖` there, so Rouché's
  -- theorem on a disc, `MathlibExt.Analysis.Complex.Rouche.rouche_closedBall`, applied to `f`
  -- and `F n - f`, equates the divisor totals of `f` and `F n` on the open disc.
  have hn' : ∀ z ∈ sphere c R, ‖F n z - f z‖ < ‖f z‖ := fun z hz => by
    have h1 := hN n (le_of_max_le_left hn) z hz
    rw [dist_eq_norm, norm_sub_rev] at h1
    exact h1.trans_le (isMinOn_iff.1 hmin z hz)
  have hrou := MathlibExt.Analysis.Complex.Rouche.rouche_closedBall (g := fun z => F n z - f z)
    hR hfA ((hFA n).sub hfA) hn'
  simp only [add_sub_cancel] at hrou
  have hFn0 : F n (c + R) ≠ 0 := by
    intro h0
    have h2 := hn' _ hw
    rw [h0, zero_sub, norm_neg] at h2
    exact lt_irrefl _ h2
  rw [finsum_mem_rootMult_eq (hFA n) hwc hFn0, finsum_mem_rootMult_eq hfA hwc (hf' _ hw), hrou]

end MathlibExt.Analysis.Complex.Hurwitz
