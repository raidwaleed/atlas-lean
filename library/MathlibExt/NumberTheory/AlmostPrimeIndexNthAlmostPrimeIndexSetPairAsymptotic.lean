/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.AlmostPrimeIndex
import MathlibExt.NumberTheory.AlmostPrimeIndexNthAlmostPrimeIndexSetAsymptotic

/-!
# Size of the nth almost prime of almost prime index

Derives `MetaMathlibExt.nth_almostPrimeIndexSet_pair_asymptotic` (Kinlaw, Triplett and Tripp,
INTEGERS 24 (2024), Article A99, Corollary 2) as the `m = 2` specialization (`k := j`, `ks := [k]`)
of `MetaMathlibExt.nth_almostPrimeIndexSet_asymptotic` (Corollary 3).
-/

namespace MetaMathlibExt

open Filter Asymptotics

/-- **Size of the nth almost prime of almost prime index.** Let $j, k \ge 1$ be integers and, for
$n \ge 1$, let $p_{j,k,n}$ be the $n$th element, in increasing order, of the set $N_{jk}$ of
$j$-almost primes whose index in the increasing enumeration of the $j$-almost primes, counted
from $1$, is a $k$-almost prime. Writing
$P(n) = \frac{n (\log n)^2 \, (j-1)! \, (k-1)!}{(\log \log n)^{j+k-2}}$, we have
$p_{j,k,n} - P(n) = O(P(n) / \log \log n)$ as $n \to \infty$ through the integers.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Corollary 2 (`integers-2024-A99-cor-2`). -/
public theorem nth_almostPrimeIndexSet_pair_asymptotic {j k : ℕ} (hj : 1 ≤ j)
    (hk : 1 ≤ k) :
    (fun n : ℕ => (Nat.nth (· ∈ almostPrimeIndexSet j [k]) (n - 1) : ℝ) -
        n * Real.log n ^ 2 * ((j - 1).factorial * (k - 1).factorial) /
          Real.log (Real.log n) ^ (j + k - 2))
      =O[atTop] fun n : ℕ => n * Real.log n ^ 2 * ((j - 1).factorial * (k - 1).factorial) /
          Real.log (Real.log n) ^ (j + k - 2) / Real.log (Real.log n) := by
  have h := nth_almostPrimeIndexSet_asymptotic (k := j) (ks := [k]) (by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption)
  have hprod : ∀ n : ℕ,
      (n : ℝ) * Real.log n ^ (([k] : List ℕ).length + 1) *
        (([j, k] : List ℕ).map fun i =>
          ((i - 1).factorial : ℝ) / Real.log (Real.log n) ^ (i - 1)).prod =
      (n : ℝ) * Real.log n ^ 2 *
        (((j - 1).factorial : ℝ) * ((k - 1).factorial : ℝ)) /
        Real.log (Real.log n) ^ (j + k - 2) := by
    intro n
    simp only [List.length_singleton, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    rw [div_mul_div_comm, ← pow_add, show (j - 1) + (k - 1) = j + k - 2 by omega]
    ring
  simpa only [hprod] using h

end MetaMathlibExt
