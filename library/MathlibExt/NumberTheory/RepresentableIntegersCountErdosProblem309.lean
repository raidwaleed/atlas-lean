/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RepresentableIntegerCount
import MathlibExt.NumberTheory.DisjointUnitSums.Asymptotic

/-!
# The number of integers that are sums of distinct unit fractions up to `1/N`

Let `F(N)` be the number of positive integers that are sums of distinct unit fractions with
denominators in `{1, …, N}`. We prove `F(N) / log N → 1`.

* Upper bound: each such integer is at most the harmonic number `H_N ≤ 1 + log N`.
* Lower bound: take `k` pairwise disjoint subsets of `{1, …, N}`, each with reciprocal sum one.
  The union of any `m` of them has reciprocal sum `m`, so `1, …, k` are all representable. The
  largest such `k` is asymptotic to `log N` by
  `DisjointUnitSumsCountErdosProblem296Wanted.maxDisjointUnitSumsAsymptotic_holds`.

This derives the limit from the count of disjoint unit sums, not from the arguments of Yokota
and Croot, and gives no rate of convergence.

Statement provenance: UnsolvedMath record UM-30006820 (`EP-309`), dataset ulamai/UnsolvedMath
v1.8.0, CC BY 4.0. Compared with the formal-conjectures statement `ErdosProblems/309.lean`, which
also counts `0`; no code imported.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.RepresentableIntegersCountErdosProblem309Wanted

open Filter Topology Asymptotics

/-- Erdős Problem 309, first question: `F(N) = (1 + o(1)) log N`. -/
def representableCountAsymptotic : Prop :=
  Tendsto (fun N : ℕ => (representableCount N : ℝ) / Real.log N) atTop (𝓝 1)

private lemma representableIntegers_subset (N : ℕ) :
    representableIntegers N ⊆ Set.Icc 1 ⌊harmonic N⌋₊ := by
  rintro m ⟨hm, S, hS, hsum⟩
  refine ⟨hm, Nat.le_floor ?_⟩
  rw [← hsum, harmonic_eq_sum_Icc]
  simp only [one_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity

private lemma representableCount_le (N : ℕ) : (representableCount N : ℝ) ≤ 1 + Real.log N := by
  have hcard : representableCount N ≤ ⌊harmonic N⌋₊ := by
    have h := Set.ncard_le_ncard (representableIntegers_subset N) (Set.finite_Icc _ _)
    rwa [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel] at h
  have hfloor : (⌊harmonic N⌋₊ : ℚ) ≤ harmonic N :=
    Nat.floor_le (by unfold harmonic; positivity)
  have hreal : (representableCount N : ℝ) ≤ harmonic N := by
    exact_mod_cast (Nat.cast_le (α := ℚ).mpr hcard).trans hfloor
  exact hreal.trans (harmonic_le_one_add_log N)

open DisjointUnitSumsCountErdosProblem296Wanted in
private lemma le_representableCount (N : ℕ) : maxDisjointUnitSums N ≤ representableCount N := by
  obtain ⟨A, hA, hsum, hdisj⟩ := DisjointUnitSums.maximum_feasible N
  have hsub : Set.Icc 1 (maxDisjointUnitSums N) ⊆ representableIntegers N := by
    intro m hm
    refine ⟨hm.1, Finset.univ.biUnion fun i : Fin m => A (Fin.castLE hm.2 i),
      Finset.biUnion_subset.mpr fun i _ => hA _, ?_⟩
    rw [Finset.sum_biUnion fun i _ j _ hij => hdisj ((Fin.castLE_injective hm.2).ne hij)]
    rw [Finset.sum_congr rfl fun i _ => hsum _]
    simp
  have h := Set.ncard_le_ncard hsub ((Set.finite_Icc _ _).subset (representableIntegers_subset N))
  rwa [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel] at h

/--
Resolved true: `F(N) ≤ ∑_{n ≤ N} 1/n = log N + O(1)` trivially, and Yokota proved `F(N) ≥ log N -
O(log log N)`, so `F(N) = (1 + o(1)) log N`. erdosproblems.com/309 lists the problem as disproved.
Source: T. F. Bloom, Erdős Problems, Problem #309, https://www.erdosproblems.com/309 (status
DISPROVED (LEAN)); P. Erdős and R. L. Graham, Old and new problems and results in combinatorial
number theory (1980); resolution: H. Yokota, On number of integers representable as a sum of unit
fractions. II, J. Number Theory (1997), 162-169; E. S. Croot III, On some questions of Erdős and
Graham about Egyptian fractions, Mathematika (1999), 359-372, erdosproblems.com/309: trivially F(N)
≤ log N + O(1); Yokota proved F(N) ≥ log N - O(log log N); Croot showed every integer up to ∑_{n≤N}
1/n - (9/2 + o(1))(log log N)^2/log N is representable, https://www.erdosproblems.com/309.
-/
public theorem representableCountAsymptotic_holds : representableCountAsymptotic := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun N : ℕ => (1 + Real.log N) / Real.log N) atTop (𝓝 1) := by
    have h : Tendsto (fun N : ℕ => (Real.log N)⁻¹ + 1) atTop (𝓝 1) := by
      simpa using hlog.inv_tendsto_atTop.add_const 1
    refine h.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with N hN
    rw [add_div, div_self hN.ne', one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    DisjointUnitSumsCountErdosProblem296Wanted.maxDisjointUnitSumsAsymptotic_holds hupper ?_ ?_
  · intro N
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_representableCount N))
      (Real.log_natCast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right (representableCount_le N) (Real.log_natCast_nonneg N)

end MathlibExt.NumberTheory.RepresentableIntegersCountErdosProblem309Wanted
