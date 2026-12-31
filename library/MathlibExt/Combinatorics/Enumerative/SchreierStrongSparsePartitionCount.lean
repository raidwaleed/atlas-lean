/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SchreierSparseCount
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Strongly sparse strong Schreier sets and restricted partitions

Multiplying the generating function for distinct parts greater than `l` by the product of
`1 - X^j` over `j > l` leaves exactly the factors with even exponents greater than `2 * l`.
For `1 ≤ l`, the same multiplication cancels the geometric factors for the allowed parts
greater than `l` in the restricted partitions. The only extra factor is the one for parts of
size one, so coefficients of the restricted series are partial sums of the distinct-part counts.

## References

* Kevin Beanland and Hùng Việt Chu, *On Schreier-Type Sets, Partitions, and Compositions*,
  Journal of Integer Sequences 27 (2024), Article 24.4.4, Theorem 7, equation (6), p. 4,
  proof p. 9. <https://cs.uwaterloo.ca/journals/JIS/VOL27/Beanland/bean4.pdf>
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted

/-- **Partitions avoiding parts from 2 up to a bound and large even parts.** For natural numbers
$n$ and $\ell$, $|H_{n,\ell}|$ is the number of partitions of $n$ none of whose parts lies in
$\{2, \dots, \ell\}$ and none of whose parts is an even number greater than $2\ell$. -/
@[expose] public def partitionNoSmallNoEvenCount (n l : ℕ) : ℕ :=
  (Nat.Partition.restricted n
    (fun x => ¬ (2 ≤ x ∧ x ≤ l) ∧ (Even x → x ≤ 2 * l))).card

section GeneratingFunctions

open Finset PowerSeries PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology

local instance : TopologicalSpace ℤ := ⊥
local instance : DiscreteTopology ℤ := ⟨rfl⟩

-- Index these products by `i + 1`, so no factor uses exponent zero.
private noncomputable def restrictedFactor (l i : ℕ) : ℤ⟦X⟧ :=
  if ¬ (2 ≤ i + 1 ∧ i + 1 ≤ l) ∧ (Even (i + 1) → i + 1 ≤ 2 * l) then
    ∑' j : ℕ, X ^ ((i + 1) * j)
  else 1

private noncomputable def distinctFactor (l i : ℕ) : ℤ⟦X⟧ :=
  if l < i + 1 then 1 + X ^ (i + 1) else 1

private noncomputable def subFactor (p : ℕ → Prop) [DecidablePred p] (i : ℕ) : ℤ⟦X⟧ :=
  if p i then 1 - X ^ (i + 1) else 1

private theorem multipliable_subFactor (p : ℕ → Prop) [DecidablePred p] :
    Multipliable (subFactor p) := by
  have h : Filter.Tendsto
      (fun i : ℕ => (if p i then -((X : ℤ⟦X⟧) ^ (i + 1)) else 0).order)
      Filter.atTop (nhds ⊤) := by
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr (fun n =>
      Filter.eventually_atTop.mpr ⟨n, fun i hi => ?_⟩)
    by_cases hp : p i
    · rw [ite_eq_left hp, order_neg, order_X_pow]
      exact_mod_cast Nat.lt_succ_of_le hi
    · simp [hp]
  convert multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ h using 1
  funext i
  by_cases hp : p i <;> simp [subFactor, hp, sub_eq_add_neg]

private theorem hasProd_distinctFactor (l : ℕ) :
    HasProd (distinctFactor l)
      (PowerSeries.mk fun m => (partitionDistinctMinPartCount m (l + 1) : ℤ)) := by
  convert Nat.Partition.hasProd_genFun
    (fun i c => if l < i ∧ c = 1 then (1 : ℤ) else 0) using 1
  · funext i
    by_cases hi : l < i + 1
    · rw [distinctFactor, ite_eq_left hi, tsum_eq_single 0]
      · simp [hi, smul_eq_C_mul]
      · intro j hj
        simp [hi, hj, smul_eq_C_mul]
    · simp [distinctFactor, hi, smul_eq_C_mul]
  · ext m
    simp only [coeff_mk, Nat.Partition.coeff_genFun, partitionDistinctMinPartCount,
      Nat.Partition.restricted, Nat.Partition.distincts, ← Finset.filter_and, Finset.card_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Finsupp.prod, Multiset.toFinsupp_support]
    rw [Finset.prod_boole]
    simp only [Multiset.mem_toFinset, Multiset.toFinsupp_apply, Multiset.nodup_iff_count_eq_one,
      Nat.succ_le_iff, forall_and]

private theorem restrictedFactor_mul (l i : ℕ) (hl : 1 ≤ l) :
    restrictedFactor l i * subFactor (fun j => l < j + 1) i * subFactor (· = 0) i =
      subFactor (fun j => Even (j + 1) ∧ 2 * l < j + 1) i := by
  have geom : (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) * (1 - X ^ (i + 1)) = 1 := by
    simpa only [pow_mul] using
      tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
        (show constantCoeff ((X : ℤ⟦X⟧) ^ (i + 1)) = 0 by simp)
  simp only [restrictedFactor, subFactor, Nat.even_iff]
  split_ifs <;> first | omega | simp only [one_mul, mul_one, geom]

private theorem tprod_evenFactor (l : ℕ) :
    (∏' i, subFactor (fun j => Even (j + 1) ∧ 2 * l < j + 1) i) =
      ∏' i, distinctFactor l i * subFactor (fun j => l < j + 1) i := by
  have hinj : Function.Injective (fun i : ℕ => 2 * i + 1) := by
    intro a b h
    simpa using h
  rw [← hinj.tprod_eq (f := subFactor (fun j => Even (j + 1) ∧ 2 * l < j + 1))]
  · refine tprod_congr fun i => ?_
    rw [subFactor, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
    by_cases h : l < i + 1 <;>
      simp [distinctFactor, subFactor, h, pow_mul', pow_two, ← mul_self_sub_mul_self]
  · intro i hi
    by_cases he : Even (i + 1)
    · obtain ⟨k, hk⟩ := he
      exact ⟨k - 1, by dsimp; omega⟩
    · exact (hi (ite_eq_right fun h => he h.1)).elim

private theorem restrictedSeries_mul_one_sub_X (l : ℕ) (hl : 1 ≤ l) :
    (PowerSeries.mk fun m => (partitionNoSmallNoEvenCount m l : ℤ)) * (1 - X) =
      PowerSeries.mk fun m => (partitionDistinctMinPartCount m (l + 1) : ℤ) := by
  let d := subFactor (fun j => l < j + 1)
  have hd : Multipliable d := multipliable_subFactor _
  have hd0 : (∏' i, d i) ≠ 0 := by
    intro h
    have hc := congrArg (constantCoeff (R := ℤ)) h
    rw [hd.map_tprod _ (continuous_constantCoeff ℤ), map_zero] at hc
    have hconst (i : ℕ) : constantCoeff (d i) = 1 := by
      by_cases hi : l < i + 1 <;> simp [d, subFactor, hi]
    exact one_ne_zero (by simpa only [hconst, tprod_one] using hc)
  have hr := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ
    (fun x => ¬ (2 ≤ x ∧ x ≤ l) ∧ (Even x → x ≤ 2 * l))
  change HasProd (restrictedFactor l)
    (PowerSeries.mk fun m => (partitionNoSmallNoEvenCount m l : ℤ)) at hr
  have hdist := hasProd_distinctFactor l
  have hone : Multipliable (subFactor (· = 0)) := multipliable_subFactor _
  have hone' : (∏' i, subFactor (· = 0) i) = 1 - (X : ℤ⟦X⟧) := by
    simp [subFactor]
  have hprod := (hr.multipliable.mul hd).tprod_mul hone
  have heven : (∏' i, restrictedFactor l i * d i * subFactor (· = 0) i) =
      ∏' i, subFactor (fun j => Even (j + 1) ∧ 2 * l < j + 1) i :=
    tprod_congr fun i => restrictedFactor_mul l i hl
  rw [heven, tprod_evenFactor, hdist.multipliable.tprod_mul hd, hdist.tprod_eq,
    hr.multipliable.tprod_mul hd, hr.tprod_eq, hone'] at hprod
  rw [mul_right_comm] at hprod
  exact mul_right_cancel₀ hd0 hprod.symm

private theorem restrictedCount_eq_sum (m l : ℕ) (hl : 1 ≤ l) :
    partitionNoSmallNoEvenCount m l =
      ∑ i ∈ range (m + 1), partitionDistinctMinPartCount i (l + 1) := by
  have hs := restrictedSeries_mul_one_sub_X l hl
  have hc (k : ℕ) : (partitionNoSmallNoEvenCount k l : ℤ) =
      ∑ i ∈ range (k + 1), (partitionDistinctMinPartCount i (l + 1) : ℤ) := by
    induction k with
    | zero =>
      have h := congrArg (coeff 0) hs
      simpa [mul_sub] using h
    | succ k ih =>
      have h := congrArg (coeff (k + 1)) hs
      rw [Finset.sum_range_succ, ← ih]
      simp only [mul_sub, mul_one, map_sub, coeff_succ_mul_X, coeff_mk] at h
      omega
  exact_mod_cast hc m

end GeneratingFunctions

/-- **Strongly sparse strong Schreier sets and partitions with restricted parts.** For all natural
numbers $n \ge 1$ and $\ell \ge 1$, the number $|A^s_{n,\ell}|$ of strongly sparse $\ell$-strong
Schreier sets $A \subseteq \{1, \dots, n\}$ with $n \in A$ equals $|H_{n-1,\ell}|$, the number of
partitions of $n - 1$ with no part in $\{2, \dots, \ell\}$ and no even part greater than $2\ell$.
Here $A$ is strongly sparse when the differences between consecutive elements of $A$, listed in
increasing order, are strictly increasing, and $\ell$-strong Schreier when every element of $A$ is
at least $\ell|A| - \ell + 1$.

Source: Kevin Beanland and Hùng Việt Chu, "On Schreier-Type
Sets, Partitions, and Compositions", Theorem 7. -/
public theorem stronglySparseStrongCount_eq_noSmallNoEven (n l : ℕ)
    (hn : 1 ≤ n) (hl : 1 ≤ l) :
    stronglySparseStrongCount n l =
      partitionNoSmallNoEvenCount (n - 1) l := by
  rw [stronglySparseStrongCount_eq_sum n l hn, restrictedCount_eq_sum _ _ hl,
    Nat.sub_add_cancel hn]

end MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted
