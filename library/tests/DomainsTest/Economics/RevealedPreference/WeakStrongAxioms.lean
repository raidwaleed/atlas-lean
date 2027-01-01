/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.RevealedPreference.WeakStrongAxioms
import DomainsTest.Economics.RevealedPreference.GARP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.Economics MathlibExt.Economics.RevealedPreference
open MathlibExt.Economics.SecondWelfareTheorem (consumptionSet)
open MathlibExtTest.Economics.RevealedPreference.GARP

/-- Different bundles on the same budget line pass GARP but fail WARP. -/
example : ties.GARP ∧ ¬ ties.weakAxiom := by
  refine ⟨ties_garp, fun h => h 0 1 ?_ ties_directlyRevealedPreferred.1
    ties_directlyRevealedPreferred.2⟩
  intro e
  simpa [ties] using congrFun e 0

/-- A candidate not among the two observations costs strictly less than the chosen bundle. -/
example : ties.strictlyAffordable 0 ![0, 0] := by
  simp [DemandData.strictlyAffordable, ties, dotProduct, Fin.sum_univ_two]

/-- A pair of strictly cheaper alternatives violates even WARP. -/
example : ¬ twoCycle.weakAxiom := by
  intro h
  refine h 0 1 ?_ ?_ ?_
  · intro e
    simpa [twoCycle] using congrFun e 0
  all_goals simp [DemandData.DirectlyRevealedPreferred, twoCycle, dotProduct, Fin.sum_univ_two]

/-- The three direct comparisons form a cycle but no two form a reversal. -/
example : threeCycle.weakAxiom ∧ ¬ threeCycle.strongAxiom := by
  refine ⟨?_, fun h => threeCycle_not_garp h.garp⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [DemandData.DirectlyRevealedPreferred, threeCycle, dotProduct, Fin.sum_univ_three]

/-- A strict reversal rules out locally nonsatiated utility maximization on the orthant. -/
example (u : (Fin 2 → ℝ) → ℝ) (w : Fin 2 → ℝ)
    (hu : Consumer.LocallyNonsatiated u (consumptionSet (Fin 2))) :
    ¬ ∀ k, Consumer.IsMarshallianDemand u (consumptionSet (Fin 2)) (twoCycle.price k) (w k)
      (twoCycle.bundle k) :=
  fun h => twoCycle_not_garp (DemandData.garp_of_isMarshallianDemand h hu)

/-- A demand function choosing one fixed bundle at every positive price and income passes
both axioms even though different observations can afford one another's choices. -/
example :
    let D := DemandData.ofDemandFunction (G := Unit) fun _ _ => ⟨0, fun _ => le_rfl⟩
    D.strongAxiom ∧ D.weakAxiom := by
  intro D
  have hs : D.strongAxiom := fun _ _ hne => (hne rfl).elim
  exact ⟨hs, hs.weakAxiom⟩

/-- At unit price, the quantities zero, one and two uniquely maximize quantity at the
corresponding incomes. This acyclic sample satisfies SARP and hence GARP. -/
example :
    let D : DemandData (Fin 3) Unit := ⟨fun _ _ => 1, fun i _ => i.val⟩
    D.strongAxiom ∧ D.GARP := by
  intro D
  have hmax (i : Fin 3) : Consumer.IsMarshallianDemand (fun y => y ()) (consumptionSet Unit)
      (D.price i) (D.bundle i ()) (D.bundle i) := by
    refine ⟨⟨fun _ => Nat.cast_nonneg _, by simp [D, dotProduct]⟩, fun y hy => ?_⟩
    simpa [D, dotProduct] using hy.2
  have hs : D.strongAxiom := by
    apply DemandData.strongAxiom_of_unique_maximizers hmax
    intro i y hy
    funext g
    cases g
    exact le_antisymm ((hmax i).2 y hy.1) (hy.2 _ (hmax i).1)
  exact ⟨hs, hs.garp⟩
