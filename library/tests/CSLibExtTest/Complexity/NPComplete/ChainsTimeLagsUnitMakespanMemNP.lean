/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespanMemNP

/-!
# Tests of NP membership for unit jobs with time lags

Check that two encodings of time two collide and that the lag test uses the sum of the
predecessor's start and the lag. Extract one verifier for a noncanonical deadline, a repeated
arc and a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChainsTimeLagsUnitMakespanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan
open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
  (IsOneProcessorSchedule)

-- Both payloads denote time two. Distinct bit strings must not allow a collision.
example : (bitDecode (α := List ℕ) (delimit [false] ++ delimit [false, true])).map
    (fun s => (s, check (([1, 1], [], 3), s))) = some ([2, 2], false) := by decide

-- The verifier computes the offset rather than reading it from the certificate.
example (t l : ℕ) : check (([1, 1], [(0, 1, l)], 4), [t, 3]) = true ↔ t + l < 3 := by
  simp [check, Valid, respects, offset]
  omega

-- Two unit jobs, no arcs, deadline two written with an implicit high bit.
private def tight := delimit (bitEncode ([1, 1] : List ℕ)) ++ [false, false]

private theorem tight_yes : chainsTimeLagsUnitMakespanDec tight = true := by
  have hd : bitDecode (α := ChainsTimeLagsUnitMakespanInstance) tight =
      some ([1, 1], [], 2) := by decide
  simp only [chainsTimeLagsUnitMakespanDec, hd, decide_eq_true_eq]
  refine ⟨⟨by decide, by decide, by decide, by decide, ?_⟩, fun j => j.val,
    by unfold IsOneProcessorSchedule; decide, by simp, by decide⟩
  intro j h
  cases h with
  | single h => simp [Arc] at h
  | tail _ h => simp [Arc] at h

-- Both copies of the arc admit the same schedule, but their source occurs twice.
private def repeated : ChainsTimeLagsUnitMakespanInstance := ([1, 1], [(0, 1, 0), (0, 1, 0)], 2)

private theorem repeated_no : chainsTimeLagsUnitMakespanDec (bitEncode repeated) = false := by
  have bad : ¬ WellFormed repeated := fun h => absurd h.2.2.1 (by decide)
  simp [chainsTimeLagsUnitMakespanDec, bad]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval tight.length ∧ R (tight, w) = true) ∧
    ∀ x ∈ [bitEncode repeated, [true]], ∀ w : List Bool,
      w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := chainsTimeLagsUnitMakespan_mem_NP
  refine ⟨p, R, hR, (h _).mp tight_yes, ?_⟩
  intro x hx w hw
  have no : chainsTimeLagsUnitMakespanDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact repeated_no
    · have hd : bitDecode (α := ChainsTimeLagsUnitMakespanInstance) [true] = none := rfl
      simp [chainsTimeLagsUnitMakespanDec, hd]
  exact Bool.eq_false_iff.mpr fun hw' => Bool.false_ne_true (no ▸ (h x).mpr ⟨w, hw, hw'⟩)

end CSLibExtTest.Complexity.NPComplete.ChainsTimeLagsUnitMakespanMemNP
