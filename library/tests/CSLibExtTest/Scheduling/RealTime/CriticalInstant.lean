/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.RealTime.CriticalInstant

namespace Cslib.Scheduling.RealTime.Test

/-- Two tasks `(1, 2)` and `(1, 3)` with phases `0`. -/
private def T1 : TaskSet (Fin 2) :=
  ![⟨1, 2, 0, by decide, by decide⟩, ⟨1, 3, 0, by decide, by decide⟩]

/-- The tasks `(2, 5)`, `(1, 2)` and `(1, 5)` with phases `0`. -/
private def A3 : TaskSet (Fin 3) :=
  ![⟨2, 5, 0, by decide, by decide⟩, ⟨1, 2, 0, by decide, by decide⟩,
    ⟨1, 5, 0, by decide, by decide⟩]

private abbrev idx2 : PriorityRule (Fin 2) (Fin 2) := fun i _ ↦ i

private abbrev idx3 : PriorityRule (Fin 3) (Fin 3) := fun i _ ↦ i

/-- Positive test for `critical_instant_theorem` (feasibility part): the first requests of
`(1, 2), (1, 3)` at the all-zero phase vector are fulfilled, so the fixed-priority schedule is
feasible at the phase vector `(3, 7)`. -/
example : Feasible (fun i ↦ { T1 i with phase := ![3, 7] i })
    (produceSchedule (fun i ↦ { T1 i with phase := ![3, 7] i }) idx2) := by
  have h := critical_instant_theorem T1 idx2 (fun _ _ _ ↦ rfl)
  simp only at h
  exact h.2 (by decide) ![3, 7]

/-- Positive test for `critical_instant_theorem` (response-time part): at the all-zero phase
vector, the first request of the second task of `(1, 2), (1, 3)` is released with the first
request of the first task, so its response time, which is `2`, bounds the response time of
every request of that task at every phase vector. -/
example : responseTime (fun i ↦ { T1 i with phase := 0 })
      (produceSchedule (fun i ↦ { T1 i with phase := 0 }) idx2) 1 0 = some 2 ∧
    ∀ (ψ : Fin 2 → ℕ) l r', responseTime (fun i ↦ { T1 i with phase := ψ i })
      (produceSchedule (fun i ↦ { T1 i with phase := ψ i }) idx2) 1 l = some r' → r' ≤ 2 := by
  have h := critical_instant_theorem T1 idx2 (fun _ _ _ ↦ rfl)
  simp only at h
  have h2 : responseTime (fun i ↦ { T1 i with phase := 0 })
      (produceSchedule (fun i ↦ { T1 i with phase := 0 }) idx2) 1 0 = some 2 :=
    responseTime_of_fulfilled _ _ 1 0 2 (by decide) (by decide)
  obtain ⟨r, hr, hmax⟩ := h.1 (h.2 (by decide)) (fun _ ↦ 0) 1 0
    (fun _ _ ↦ ⟨0, by simp [release]⟩)
  have hr2 : r = 2 := Option.some_inj.1 (hr.symm.trans h2)
  subst hr2
  exact ⟨h2, hmax⟩

/-- Positive test for `critical_instant_feasibility_examples`: for `(2,5,0),(1,2,0),(1,5,0)`
the third task's first request has response time `4`, and for `(3,6,φ₀),(1,3,φ₁),(1,6,φ₂)`
with `φ = (0, 0, 2)` the second task's first request overflows. -/
example : responseTime A3 (produceSchedule A3 idx3) 2 0 = some 4 ∧
    RequestOverflow
      ![⟨3, 6, 0, by decide, by decide⟩, ⟨1, 3, 0, by decide, by decide⟩,
        ⟨1, 6, 2, by decide, by decide⟩]
      (produceSchedule
        ![⟨3, 6, 0, by decide, by decide⟩, ⟨1, 3, 0, by decide, by decide⟩,
          ⟨1, 6, 2, by decide, by decide⟩] idx3) 1 0 := by
  have h := critical_instant_feasibility_examples
  simp only at h
  exact ⟨h.2.1, h.2.2.2.2 ![0, 0, 2] 0 0 rfl⟩

/-- Negative boundary test for `critical_instant_theorem` (feasibility part): for the fixed
priorities of `(2, 5), (1, 2), (1, 5)`, the first request of the second task overflows at the
all-zero phase vector, and the conclusion `∀ φ, Feasible` fails there, so the hypothesis on the
first requests cannot be dropped. -/
example : ¬ ∀ φ : Fin 3 → ℕ, Feasible (fun i ↦ { A3 i with phase := φ i })
    (produceSchedule (fun i ↦ { A3 i with phase := φ i }) idx3) := by
  intro h
  exact h (fun _ ↦ 0) 1 0 (by decide)

end Cslib.Scheduling.RealTime.Test
