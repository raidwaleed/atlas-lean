/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.IdealFreeDistribution
public import MathlibExt.Analysis.Convex.ConstrainedOptimization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cumulative patch payoffs and ideal free distributions

The derivative of the cumulative payoff in a feasible direction compares the two
allocations at the current patch payoffs. This comparison also applies at empty patches.
-/

open Set
open MathlibExt.Analysis.Convex.ConstrainedOptimization
open MathlibExt.Biology.Dynamics.AsymmetricESS (IsMixed isMixed_single)

namespace Domains.Biology.Ecology.IdealFreeDistribution

private theorem payoff_calculus {H : ℕ} {M : ℝ} (hM : 0 < M) {V : Fin H → ℝ → ℝ}
    (hV : ∀ i, ContinuousOn (V i) (Ici 0) ∧ StrictAntiOn (V i) (Ici 0)) :
    let Φ := fun p : Fin H → ℝ ↦ ∑ i, ∫ s in (0 : ℝ)..p i, V i (M * s)
    StrictConcaveOn ℝ (simplex H) Φ ∧ ContinuousOn Φ (simplex H) ∧
      ∀ p ∈ simplex H, IsMaxOn Φ (simplex H) p → ∀ q ∈ simplex H,
        (∑ i, q i * V i (M * p i)) ≤ ∑ i, p i * V i (M * p i) := by
  intro Φ
  let F := fun i x ↦ ∫ s in (0 : ℝ)..x, V i (M * s)
  have hmem {p : Fin H → ℝ} (hp : p ∈ simplex H) (i) : p i ∈ Icc (0 : ℝ) 1 :=
    ⟨hp.1 i, (simplex_subset_Icc H hp).2 i⟩
  -- Use derivatives within the closed interval, since shares can be zero or one.
  have hd (i) (x) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (F i) (V i (M * x)) (Icc 0 1) x := by
    have h : ContinuousOn (fun s ↦ V i (M * s)) (Icc (0 : ℝ) 1) :=
      (hV i).1.comp' (continuous_const.mul continuous_id).continuousOn
        (fun _ hs ↦ mul_nonneg hM.le hs.1)
    have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
    refine intervalIntegral.integral_hasDerivWithinAt_right (t := Icc 0 1) ?_
      (h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (h x hx)
    exact (h.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable
  have hΦ (p) (hp : p ∈ simplex H) : HasFDerivWithinAt Φ
      (∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (V i (M * p i))).comp
        (ContinuousLinearMap.proj i)) (simplex H) p := by
    refine HasFDerivWithinAt.fun_sum (A := fun i (q : Fin H → ℝ) ↦ F i (q i)) fun i _ ↦ ?_
    exact (hd i _ (hmem hp i)).hasFDerivWithinAt.comp p
      (hasFDerivAt_apply i p).hasFDerivWithinAt (fun _ hq ↦ hmem hq i)
  refine ⟨?_, fun p hp ↦ (hΦ p hp).continuousWithinAt, ?_⟩
  · have hstrict (i) : StrictConcaveOn ℝ (Icc 0 1) (F i) := by
      refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _)
        (fun x hx ↦ (hd i x hx).continuousWithinAt) ?_
      intro x hx y hy hxy
      have hdx := (hd i x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
      have hdy := (hd i y (interior_subset hy)).hasDerivAt (mem_interior_iff_mem_nhds.mp hy)
      rw [hdx.deriv, hdy.deriv]
      exact (hV i).2 (mul_nonneg hM.le (interior_subset hx).1)
        (mul_nonneg hM.le (interior_subset hy).1) (mul_lt_mul_of_pos_left hxy hM)
    refine ⟨convex_simplex H, ?_⟩
    intro p hp q hq hne a b ha hb hab
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    dsimp only [Φ]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · exact (hstrict i).concaveOn.2 (hmem hp i) (hmem hq i) ha.le hb.le hab
    · exact (hstrict j).2 (hmem hp j) (hmem hq j) hj ha hb hab
  · intro p hp hmax q hq
    have ht := sub_mem_posTangentConeAt_of_segment_subset ((convex_simplex H).segment_subset hp hq)
    have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos (hΦ p hp) ht
    simpa only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib, sub_nonpos] using h

/-- **Cumulative payoff maximization characterizes ideal free states.** Let there be $H \ge 1$
patches, total density $M>0$, and continuous strictly decreasing payoffs $V_i$ on $[0,\infty)$.
For nonnegative shares with sum one, patch $i$ pays $V_i(Mp_i)$. The cumulative payoff
$$\Phi(p) = \sum_i \int_0^{p_i} V_i(Ms)\,ds$$
is strictly concave on the simplex and has a unique maximizer there. A distribution maximizes
$\Phi$ exactly when each occupied patch earns the maximum of all the patch payoffs. There is
exactly one ideal free distribution. No differentiability or zeros of the payoffs are required.

The criterion, existence and uniqueness are derived here using `ifd_isESS`.

Source: [R. Cressman and V. Křivan, *Migration dynamics for the ideal free distribution*
(The IFD Is an ESS, p. 386, and online Appendix A,
inequality (A1))][cressman2006migration] (not read; unverified), for the convention and
stability inequality.

Source: [S. D. Fretwell and H. L. Lucas, *On territorial behavior and other factors influencing
habitat distribution in birds* (pp. 16–36)][fretwell1969territorial] (not read; unverified),
for historical context. -/
public theorem cumulative_payoff_maximization (H : ℕ) (hH : 1 ≤ H) (M : ℝ) (hM : 0 < M)
    (V : Fin H → ℝ → ℝ) (hV : ∀ i, ContinuousOn (V i) (Ici 0) ∧ StrictAntiOn (V i) (Ici 0)) :
    let Φ := fun p : Fin H → ℝ ↦ ∑ i, ∫ s in (0 : ℝ)..p i, V i (M * s)
    let best := fun p : Fin H → ℝ ↦ Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hH)) (fun j ↦ V j (M * p j))
    StrictConcaveOn ℝ (simplex H) Φ ∧ (∃! p, p ∈ simplex H ∧ IsMaxOn Φ (simplex H) p) ∧
      (∀ p ∈ simplex H, IsMaxOn Φ (simplex H) p ↔ ∀ i, 0 < p i → V i (M * p i) = best p) ∧
      ∃! p, IsIFD M V p := by
  intro Φ best
  obtain ⟨hstrict, hcont, hlin⟩ := payoff_calculus hM hV
  obtain ⟨p, hp, hmax⟩ := (isCompact_simplex H).exists_isMaxOn
    ⟨_, simplexCenter_mem_simplex (Nat.ne_of_gt hH)⟩ hcont
  have hle (q : Fin H → ℝ) (i : Fin H) : V i (M * q i) ≤ best q :=
    Finset.le_sup' (fun j ↦ V j (M * q j)) (Finset.mem_univ i)
  -- At the maximizer the average dominates every vertex, so it equals the best payoff.
  have havg : (∑ i, p i * V i (M * p i)) = best p := by
    refine le_antisymm (IsMixed.dotProduct_le hp (hle p)) (Finset.sup'_le _ _ fun j _ ↦ ?_)
    have hv := hlin p hp hmax _ (isMixed_single j)
    change Pi.single j (1 : ℝ) ⬝ᵥ (fun i ↦ V i (M * p i)) ≤ _ at hv
    rwa [single_dotProduct, one_mul] at hv
  have hpaid (i : Fin H) (hi : 0 < p i) : V i (M * p i) = best p := by
    have heq : (∑ i, p i * V i (M * p i)) = ∑ i, p i * best p := by
      rw [havg, ← Finset.sum_mul, hp.2, one_mul]
    have hcoord := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun j _ ↦ mul_le_mul_of_nonneg_left (hle p j) (hp.1 j))).mp heq
    exact mul_left_cancel₀ hi.ne' (hcoord i (Finset.mem_univ i))
  have hifd (q) (hq : q ∈ simplex H) (h : ∀ i, 0 < q i → V i (M * q i) = best q) :
      IsIFD M V q := by
    refine ⟨hq, best q, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
    · rw [mul_comm, h i hi]
    · simpa only [hi, mul_zero] using hle q i
  -- A different ideal free distribution would strictly improve the linear comparison at p.
  have hunique (q) (hq : IsIFD M V q) : q = p := by
    by_contra hne
    have hlt := ifd_isESS M hM V (fun i ↦ (hV i).2) q hq p hp (Ne.symm hne)
    simp only [mul_comm _ M] at hlt
    exact (hlin p hp hmax q hq.1).not_gt hlt
  have hsingle (q) (hq : q ∈ simplex H ∧ IsMaxOn Φ (simplex H) q) : q = p :=
    hstrict.eq_of_isMaxOn hq.2 hmax hq.1 hp
  refine ⟨hstrict, ⟨p, ⟨hp, hmax⟩, hsingle⟩, ?_, ⟨p, hifd p hp hpaid, hunique⟩⟩
  intro q hq
  constructor
  · intro hm
    rwa [hsingle q ⟨hq, hm⟩]
  · intro h
    rwa [hunique q (hifd q hq h)]

/-- **The exact occupied prefix at an ideal free distribution.** Let there be $H \ge 1$ patches,
total density $M>0$, and continuous strictly decreasing payoffs $V_i$ on $[0,\infty)$, ordered
by nonincreasing $r_i = V_i(0)$, allowing ties. At the unique ideal free distribution, the
patches with positive shares are exactly those with $r_i$ strictly above the common occupied
payoff $c$. These form the first $k$ patches for some $1 \le k \le H$. Ties at $c$ are empty.
Numbering patches from one, if $k<H$ then $r_k>c\ge r_{k+1}$, and if $k=H$ then $r_H>c$,
including for $H=1$. In `Fin H` the first $k$ patches have indices less than $k$.

The support criterion is derived here.

Source: [R. Cressman and V. Křivan, *Migration dynamics for the ideal free distribution*
(The IFD Is an ESS, p. 386)][cressman2006migration] (not read; unverified), for the convention. -/
public theorem ideal_free_occupied_prefix (H : ℕ) (hH : 1 ≤ H) (M : ℝ) (hM : 0 < M)
    (V : Fin H → ℝ → ℝ) (hV : ∀ i, ContinuousOn (V i) (Ici 0) ∧ StrictAntiOn (V i) (Ici 0))
    (hsort : Antitone (fun i ↦ V i 0)) :
    (∃! p, IsIFD M V p) ∧ ∀ p, IsIFD M V p → ∃ c : ℝ,
      (∀ i, 0 < p i → V i (M * p i) = c) ∧
      ∃ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ H),
        {i | 0 < p i} = {i | c < V i 0} ∧ {i | c < V i 0} = {i : Fin H | i.val < k} ∧
        (∀ i, V i 0 = c → p i = 0) ∧
        (∀ h : k < H, c < V ⟨k - 1, by omega⟩ 0 ∧ V ⟨k, h⟩ 0 ≤ c) ∧
        (k = H → c < V ⟨H - 1, by omega⟩ 0) := by
  refine ⟨(cumulative_payoff_maximization H hH M hM V hV).2.2.2, ?_⟩
  rintro p ⟨hp, c, hc⟩
  have hpos (i : Fin H) : 0 < p i ↔ c < V i 0 := by
    constructor
    · intro hi
      rw [← (hc i).1 hi]
      exact (hV i).2 le_rfl (mul_pos hi hM).le (mul_pos hi hM)
    · intro hi
      exact (hp.1 i).lt_of_ne (fun he ↦ hi.not_ge ((hc i).2 he.symm))
  -- Take the last occupied patch. Sorting makes every earlier patch exceed the threshold.
  let A := Finset.univ.filter (fun i ↦ 0 < p i)
  have hA : A.Nonempty := by
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hp.2.trans_ne one_ne_zero)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, (hp.1 i).lt_of_ne hne.symm⟩⟩
  let m := A.max' hA
  have hm : c < V m 0 := (hpos m).mp (Finset.mem_filter.mp (A.max'_mem hA)).2
  have hfront (i : Fin H) : c < V i 0 ↔ i.val < m.val + 1 := by
    rw [Nat.lt_succ_iff, ← Fin.le_def]
    exact ⟨fun hi ↦ A.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpos i).mpr hi⟩),
      fun hi ↦ hm.trans_le (hsort hi)⟩
  refine ⟨c, fun i hi ↦ ?_, m.val + 1, ⟨Nat.succ_pos _, m.isLt⟩, Set.ext hpos,
    Set.ext hfront, ?_, ?_, ?_⟩
  · rw [mul_comm, (hc i).1 hi]
  · intro i hi
    exact le_antisymm (not_lt.mp fun h ↦ ((hpos i).mp h).ne hi.symm) (hp.1 i)
  · intro h
    exact ⟨hm, not_lt.mp fun hi ↦ (lt_irrefl _) ((hfront ⟨_, h⟩).mp hi)⟩
  · intro h
    apply (hfront _).mpr
    change H - 1 < m.val + 1
    omega

end Domains.Biology.Ecology.IdealFreeDistribution
