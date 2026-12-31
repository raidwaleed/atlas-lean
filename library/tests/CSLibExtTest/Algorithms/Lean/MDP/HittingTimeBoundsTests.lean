/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.Lean.MDP.HittingTimeBounds

/-!
# Tests for the bounds on hitting times and on the diameter

The examples assume the numbers they state; every other hypothesis is proved.

* With two states, from the first state one action reaches the second with probability $q > 0$ and
  otherwise stays, and the second returns to the first: the expected hitting time of the second
  state from the first is at most $1/q$, and the diameter is at most $\max(1/q, 1) = 1/q$ for
  $q \le 1$.
* The process with states $0, \dots, m - 1$, $m \ge 1$, and $B \ge 2$ actions moving $i$ to
  $(B i + b) \bmod m$ has diameter at most $\lceil \log_B m \rceil$.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.HittingTimeBounds

open Finset
open Cslib.Algorithms.Lean.MarkovDecision
open scoped ENNReal

/-! ### A geometric waiting time -/

-- from `false` the action reaches `true` with probability `q` and otherwise stays; from `true`
-- it returns to `false`
private def waitMDP (q : ℝ) : MDP Bool Unit ℝ where
  reward _ _ := 0
  prob x _ y := if x then (if y then 0 else 1) else (if y then q else 1 - q)

-- the process is stochastic for `0 ≤ q ≤ 1`
private theorem waitMDP_stochastic {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (waitMDP q).Stochastic :=
  ⟨fun x _ y ↦ by cases x <;> cases y <;> simp [waitMDP, hq0, hq1],
    fun x _ ↦ by cases x <;> simp [waitMDP]⟩

-- the supersolution for the target `true`
private theorem waitMDP_supersolution {q : ℝ} (hq0 : 0 < q) (x : Bool) :
    1 + ∑ y ∈ univ.erase true, (waitMDP q).prob x ((fun _ ↦ ()) x) y *
        (if y then 1 + 1 / q else 1 / q) ≤ if x then 1 + 1 / q else 1 / q := by
  have he : (univ.erase true : Finset Bool) = {false} := by decide
  rw [he, sum_singleton]
  cases x <;> simp [waitMDP]
  field_simp
  linarith

/-- With two states, where from the first state the action reaches the second with probability
$0 < q \le 1$ and otherwise stays, and the second returns to the first, the expected hitting time of
the second state from the first is at most $1/q$. -/
example {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    MDP.expectedHittingTime (waitMDP q) (waitMDP_stochastic hq0.le hq1) (fun _ ↦ ()) false true ≤
      ENNReal.ofReal (1 / q) :=
  MDP.expectedHittingTime_le_of_supersolution _ _ (fun _ ↦ ()) false true
    (w := fun y ↦ if y then 1 + 1 / q else 1 / q)
    (fun y ↦ by cases y <;> simp [hq0.le]; positivity) (waitMDP_supersolution hq0)

/-- The diameter of the same process is at most $1/q$. -/
example {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    MDP.diameter (waitMDP q) (waitMDP_stochastic hq0.le hq1) ≤ ENNReal.ofReal (1 / q) := by
  have h1q : 1 ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
  refine MDP.diameter_le_of_supersolution _ _ fun s s' hss' ↦ ?_
  cases s' with
  | true =>
    have hs : s = false := by cases s <;> simp_all
    subst hs
    exact ⟨fun _ ↦ (), fun y ↦ if y then 1 + 1 / q else 1 / q,
      fun y ↦ by cases y <;> simp [hq0.le]; positivity, waitMDP_supersolution hq0, by simp⟩
  | false =>
    have hs : s = true := by cases s <;> simp_all
    subst hs
    refine ⟨fun _ ↦ (), fun y ↦ if y then 1 else 1 + 1 / q, fun y ↦ by
      cases y <;> simp; positivity, fun x ↦ ?_, by simpa using h1q⟩
    have he : (univ.erase false : Finset Bool) = {true} := by decide
    rw [he, sum_singleton]
    rw [one_div] at h1q
    cases x <;> simp [waitMDP]
    linarith

/-! ### The shift graph -/

-- the process on `0, …, m - 1` whose action `b` moves `i` to `(B i + b) mod m`
private def shiftMDP (B m : ℕ) [NeZero m] : MDP (Fin m) (Fin B) ℝ where
  reward _ _ := 0
  prob i b j := if j = shiftMove B i b then 1 else 0

/-- The process on $0, \dots, m - 1$, $m \ge 1$, whose $B \ge 2$ actions move $i$ to
$(B i + b) \bmod m$ has diameter at most $\lceil \log_B m \rceil$. -/
example (B m : ℕ) [NeZero m] (hB : 2 ≤ B) :
    ∃ hM : (shiftMDP B m).Stochastic, MDP.diameter (shiftMDP B m) hM ≤ Nat.clog B m := by
  have hM : (shiftMDP B m).Stochastic :=
    ⟨fun _ _ _ ↦ by simp only [shiftMDP]; split_ifs <;> norm_num, fun _ _ ↦ by simp [shiftMDP]⟩
  have : Nonempty (Fin B) := ⟨⟨0, by omega⟩⟩
  refine ⟨hM, MDP.diameter_le_of_paths _ hM (shiftMove B) (fun _ _ _ ↦ rfl) fun i j ↦ ?_⟩
  obtain ⟨w, hwl, hw⟩ := exists_shiftMove_word B (Nat.le_pow_clog (by omega) m) i j
  exact ⟨w, hwl.le, hw⟩

end CSLibExtTest.Algorithms.Lean.MDP.HittingTimeBounds
