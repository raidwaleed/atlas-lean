/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import MathlibExt.Analysis.Calculus.IterateLipschitzNullFixedPoint

/-!
# Weissinger's fixed-point theorem

Summability gives a fixed point via the null-iterate theorem. Bounds on successive
steps of each orbit then control the distance to its limit.
-/

namespace MathlibExt.Analysis.ODE

open Filter Function Topology
open scoped NNReal

open MathlibExt.Analysis.Calculus.IterateLipschitzNullFixedPointWanted in
/-- Weissinger's theorem in a nonempty complete metric space. No vector space is assumed.

A summable sequence of Lipschitz bounds for the positive iterates tends to zero. This gives a
fixed point by the null-bound fixed-point theorem. To estimate the error after the `n`-th iterate,
sum the distances between successive points of the orbit starting at that iterate. -/
private theorem metric_tail_bound {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (K : X → X) (θ : ℕ → ℝ≥0) (hs : Summable fun i : ℕ ↦ (θ (i + 1) : ℝ))
    (hl : ∀ n ≥ 1, ∀ x y : X, dist (K^[n] x) (K^[n] y) ≤ θ n * dist x y) :
    ∃ p : X, K p = p ∧ (∀ y, K y = y → y = p) ∧ ∀ x : X, ∀ n ≥ 1,
      dist (K^[n] x) p ≤ (∑' j : ℕ, (θ (n + j) : ℝ)) * dist (K x) x := by
  have hs' : Summable (fun i : ℕ ↦ (θ i : ℝ)) := (summable_nat_add_iff 1).mp hs
  obtain ⟨p, hp⟩ := exists_fixedPoint_of_iterate_lipschitz_tendsto_zero X K (fun i ↦ (θ i : ℝ))
    (fun i ↦ hl i i.2) hs'.tendsto_atTop_zero
  have hfix (i : ℕ) : K^[i] p = p := (show IsFixedPt K p from hp).iterate i
  have hlim (x : X) : Tendsto (fun i : ℕ ↦ K^[i] x) atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) _
      (by simpa using hs'.tendsto_atTop_zero.mul_const (dist x p))
    filter_upwards [eventually_ge_atTop 1] with i hi
    simpa only [hfix] using hl i hi x p
  refine ⟨p, hp, ?_, ?_⟩
  · intro y hy
    exact tendsto_nhds_unique (f := fun i : ℕ ↦ K^[i] y)
      (tendsto_const_nhds.congr fun i ↦ ((show IsFixedPt K y from hy).iterate i).symm) (hlim y)
  · intro x n hn
    let v (j : ℕ) := K^[n + j] x
    have hd (j : ℕ) : dist (v j) (v j.succ) ≤ θ (n + j) * dist (K x) x := by
      simpa only [v, Nat.add_succ, iterate_succ_apply, dist_comm (K x) x] using
        hl (n + j) (by omega) x (K x)
    have hsN : Summable (fun j : ℕ ↦ (θ (n + j) : ℝ)) := hs'.comp_injective (add_right_injective n)
    have hv : Tendsto v atTop (𝓝 p) := by
      simpa only [v, Nat.add_comm n, comp_def] using (hlim x).comp (tendsto_add_atTop_nat n)
    have h := dist_le_tsum_of_dist_le_of_tendsto₀ _ hd (hsN.mul_right _) hv
    simpa only [v, Nat.add_zero, tsum_mul_right] using h

/-- **Weissinger's fixed-point theorem.** Let `X` be a vector space over a normed field,
complete for the metric induced by the normed-space core `core`. Let `K` map a nonempty
closed subset `C` of `X` into itself. Suppose that for each `n ≥ 1`, the iterate `K^[n]`
is Lipschitz with nonnegative constant `q n`, and that the real sequence `q` is summable.
The value of `q 0` is arbitrary.

There is a unique fixed point `p` in `C`. For every `x` in `C` and `n ≥ 1`, the distance
from `K^[n] x` to `p` is at most the sum of the constants from index `n` onward times
the distance from `K x` to `x`.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, §2.3, Theorem 2.4,
p. 39, https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf, states the closed-subset theorem
and its series-tail estimate. The Banach-space setting matches
that statement; the proof only needs a complete metric space. Jiří Lebl, *Basic Analysis I*, v6.3,
§7.6, Exercise 7.6.11, p. 300, https://www.jirka.org/ra/, poses existence and uniqueness for
strictly positive summable iterate bounds in a complete metric space. -/
public theorem weissinger {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
    (core : NormedSpace.Core 𝕜 X) :
    letI := NormedAddCommGroup.ofCore core
    ∀ [CompleteSpace X] (C : Set X), IsClosed C → C.Nonempty →
    ∀ (K : C → C) (q : ℕ → ℝ), (∀ n, 0 < n → 0 ≤ q n) → Summable q →
    (∀ n : ℕ, 0 < n → ∀ x y, ‖(K^[n] x : C).val - (K^[n] y : C).val‖ ≤ q n * ‖x.val - y.val‖) →
    ∃ p, K p = p ∧ (∀ z, K z = z → z = p) ∧
      ∀ x n, 0 < n →
        ‖(K^[n] x : C).val - p.val‖ ≤ (∑' k : ℕ, q (n + k)) * ‖(K x).val - x.val‖ := by
  let := NormedAddCommGroup.ofCore core
  intro _ C hC hne K q hq hsum hLip
  let : Nonempty C := hne.to_subtype
  -- Only positive indices occur, and there `q n` is its own nonnegative part.
  have hcoe (n : ℕ) (hn : 0 < n) : ((q n).toNNReal : ℝ) = q n := Real.coe_toNNReal _ (hq n hn)
  obtain ⟨p, hp, huniq, htail⟩ := metric_tail_bound K (fun n => (q n).toNNReal)
    (by simpa only [hcoe _ (Nat.succ_pos _)] using (summable_nat_add_iff 1).mpr hsum)
    (fun n hn x y => by
      simpa only [hcoe n hn, Subtype.dist_eq, dist_eq_norm] using hLip n hn x y)
  refine ⟨p, hp, huniq, fun x n hn => ?_⟩
  simpa only [hcoe _ (Nat.add_pos_left hn _), Subtype.dist_eq, dist_eq_norm] using htail x n hn

end MathlibExt.Analysis.ODE
