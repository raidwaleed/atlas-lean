/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRAssociatedPermEGFFirstPointsQIterateDerivative
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFixedPointsPermEGFQIterateDerivative
import MathlibExt.RingTheory.MvPowerSeries.Exponential

/-!
# Derangements with distinguished points in separate cycles

With no distinguished points, `fixedPointsPermEGF_q_iterate_derivative` excludes all
fixed points. This gives the logarithm required by the length-one cutoff in
`rAssociatedPermEGF_firstPoints_q_iterate_derivative`.
-/

namespace MetaMathlibExt

open PowerSeries

/-- **Derangements whose first $s$ points lie in distinct cycles.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$ and $s \ge 0$. For a permutation $\sigma$ let $e(\sigma)$ be
its number of excedances (indices $i$ with $\sigma(i) > i$) and $c(\sigma)$ its number of
cycles, fixed points included. Let $A(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n!$,
summed over all permutations $\sigma$ of $n$ objects, and let $L \in R[[u]]$ have constant term
$0$ and satisfy $\exp L = A(x,u)$. Let
$D_s(q,x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n!$, the inner sum
over the derangements $\sigma$ of $n$ objects (permutations without fixed points) in which the
first $s$ points (all points, if $n < s$) lie in pairwise distinct cycles. Then the $s$-th
derivative of $D_s$ with respect to $u$ equals $q^s x^s (A(x,u) - 1)^s \exp\big(q\,(L - u)\big)$,
which is the paper's $q^s x^s (A(x,u) - 1)^s (A(x,u) e^{-u})^q$ with the power read through $L$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 51 (`jis-2025-25.5.7-cor-51`). -/
public theorem derangementEGF_firstPoints_q_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x q : R) (s : ℕ) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles s n σ) x q) =
      PowerSeries.C (q ^ s * x ^ s) * (permExcedanceCycleEGF (fun _ _ => True) x 1 - 1) ^ s *
        PowerSeries.subst (PowerSeries.C q * (L - PowerSeries.X)) (PowerSeries.exp R) := by
  have hd : subst (L - X) (exp R) = permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) x 1 := by
    have hneg : MvPowerSeries.constantCoeff (-(X : PowerSeries R)) = 0 := by
      rw [← constantCoeff_eq]; simp
    have hz : MvPowerSeries.constantCoeff L = 0 := by rwa [← constantCoeff_eq]
    have hsum := MvPowerSeries.expOfConstantCoeffZero_add hz hneg
    simp only [MvPowerSeries.expOfConstantCoeffZero_eq_subst] at hsum
    rw [sub_eq_add_neg, hsum]
    have h := fixedPointsPermEGF_q_iterate_derivative x 1 0 L hL0 hL
    simp only [Function.iterate_zero_apply, pow_zero, map_one, one_mul] at h
    rw [← h]
    ext n
    rw [coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF]
    congr 1
    refine Finset.sum_congr (Finset.filter_congr fun σ _ => ?_) fun _ _ => rfl
    have hcycle : ∀ m ∈ σ.cycleType.toFinset, 1 < m :=
      fun _ hm => Equiv.Perm.one_lt_of_mem_cycleType (Multiset.mem_toFinset.mp hm)
    rw [IsRAssociatedCyclePerm, and_iff_left hcycle]
    simp [FirstPointsInDistinctCycles]
  rw [rAssociatedPermEGF_firstPoints_q_iterate_derivative x q 1 s le_rfl (L - X)
    (by simp [hL0]) hd]
  simp [excedanceCount]

end MetaMathlibExt
