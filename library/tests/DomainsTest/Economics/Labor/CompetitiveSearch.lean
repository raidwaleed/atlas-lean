/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.CompetitiveSearch

/-!
# Tests for competitive search with adverse selection

* In a competitive search equilibrium no contract earns gross revenue above the posting cost, and
  every posted contract earns exactly the posting cost.
* In a solution of the recursive problem, every inactive type has payoff zero.
-/

namespace DomainsTest.Economics.Labor.CompetitiveSearch

open MathlibExt.Economics.CompetitiveSearchWanted

variable {n : ℕ} [NeZero n] {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
  [MeasurableSpace Y] [BorelSpace Y] {E : Economy n Y} (hstanding : standingAssumptions E)

include hstanding

theorem free_entry {e : SearchCandidate E}
    (he : (competitiveSearchEquilibrium_and_recursiveProblem n Y E hstanding).1.1 e) :
    (∀ C, grossRevenue E e C ≤ E.cost) ∧ ∀ C ∈ e.postings.support, grossRevenue E e C = E.cost :=
  let h := ((competitiveSearchEquilibrium_and_recursiveProblem n Y E hstanding).2.1 e).1 he
  ⟨h.1, h.2.1⟩

theorem payoff_eq_zero_of_not_mem {U : Fin n → ℝ} {active : Set (Fin n)}
    {choice : active → ENNReal × Y}
    (h : (competitiveSearchEquilibrium_and_recursiveProblem n Y E hstanding).1.2 U active choice)
    {i : Fin n} (hi : i ∉ active) : U i = 0 :=
  (((competitiveSearchEquilibrium_and_recursiveProblem n Y E hstanding).2.2 U active choice).1
    h).2.2 i hi

end DomainsTest.Economics.Labor.CompetitiveSearch
