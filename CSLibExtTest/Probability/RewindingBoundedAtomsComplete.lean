/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Probability.RewindingBoundedAtomsComplete
import Mathlib.Tactic.NormNum

namespace CSLibExtTest.Probability.RewindingBoundedAtomsComplete

open Cslib.Crypto.Framework Cslib.Probability.PMF
open WantedExt.Probability.RewindingBoundedAtoms

/-- Positive nonzero test: uniform challenge on `Fin 2` (`κ = 1 / 2`) with always-succeeding
answer gives `ε = 1`, `δ = 1 / 2`, matching `ε ^ 2 - κ * ε ≤ δ` tightly and `ε ≤ κ + √δ`. -/
theorem test_uniform_fin2_tight :
    let X : PMF Unit := PMF.pure ()
    let C : Unit → PMF (Fin 2) := fun _ => uniformOfFintype (Fin 2)
    let answer : Unit → Fin 2 → PMF Unit := fun _ _ => PMF.pure ()
    let ok : Unit → Fin 2 → Unit → Bool := fun _ _ _ => true
    let ε := winProb (X.bind fun s => (C s).bind fun t => (answer s t).map (ok s t))
    let δ := winProb (X.bind fun s => (C s).bind fun t => (C s).bind fun t' =>
      (answer s t).bind fun a => (answer s t').map fun a' =>
        ok s t a && ok s t' a' && decide (t ≠ t'))
    ε ^ 2 - (1 / 2 : ℝ) * ε ≤ δ ∧ ε ≤ (1 / 2 : ℝ) + Real.sqrt δ := by
  refine sq_sub_mul_le_winProb_rewind (PMF.pure ()) (fun _ => uniformOfFintype (Fin 2))
    (fun _ _ => PMF.pure ()) (fun _ _ _ => true) (1 / 2) ?_
  intro _ t
  simp [uniformOfFintype]

/-- Genuine negative boundary test: dropping the atom bound `hκ` by taking `κ = 1 / 4` for a
uniform challenge on `Fin 2` (which has atom mass `1 / 2 > 1 / 4`) with `ok = true` gives
`ε = 1` and `δ = 1 / 2`, violating `ε ^ 2 - κ * ε ≤ δ` (`3 / 4 > 1 / 2`). -/
theorem test_violating_atom_bound_fails :
    let X : PMF Unit := PMF.pure ()
    let C : Unit → PMF (Fin 2) := fun _ => uniformOfFintype (Fin 2)
    let answer : Unit → Fin 2 → PMF Unit := fun _ _ => PMF.pure ()
    let ok : Unit → Fin 2 → Unit → Bool := fun _ _ _ => true
    let ε := winProb (X.bind fun s => (C s).bind fun t => (answer s t).map (ok s t))
    let δ := winProb (X.bind fun s => (C s).bind fun t => (C s).bind fun t' =>
      (answer s t).bind fun a => (answer s t').map fun a' =>
        ok s t a && ok s t' a' && decide (t ≠ t'))
    ε = 1 ∧ δ = 1 / 2 ∧ ¬ (ε ^ 2 - (1 / 4 : ℝ) * ε ≤ δ) := by
  have hε : winProb ((PMF.pure ()).bind fun _ =>
      (uniformOfFintype (Fin 2)).bind fun _ => (PMF.pure ()).map fun _ => true) = 1 := by
    simp [winProb, PMF.pure_apply, PMF.map_apply, uniformOfFintype]
  have hδ : winProb ((PMF.pure ()).bind fun _ =>
      (uniformOfFintype (Fin 2)).bind fun t =>
        (uniformOfFintype (Fin 2)).bind fun t' =>
          (PMF.pure ()).bind fun _ => (PMF.pure ()).map fun _ =>
            true && true && decide (t ≠ t')) = 1 / 2 := by
    simp [winProb, PMF.pure_apply, PMF.map_apply, uniformOfFintype, Fin.sum_univ_two]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (by simp))
      (ENNReal.mul_ne_top (by simp) (by simp)), ENNReal.toReal_mul]
    norm_num
  refine ⟨hε, hδ, ?_⟩
  rw [hε, hδ]
  norm_num

end CSLibExtTest.Probability.RewindingBoundedAtomsComplete
