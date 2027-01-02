/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.MonotonicValuePropagation.Algorithm

/-!
# Tests for modified Monotonic Value Propagation

The examples hold for every sequence of episodes:

* before the first episode no triple has been visited, so its latest batch is empty, its batch
  count is $1$, its reward estimate is $0$ and its transition estimate is uniform;
* after $5$ visits the latest closed batch holds the visits numbered $3$ and $4$;
* the optimistic value at a state is the optimistic action value of the policy;
* with $S, A, H, K \ge 1$, $0 < \delta \le 1$ and nonnegative rewards, every optimistic action
  value before the first episode is $H$;
* over $K = 2^m$ episodes the estimates of a triple change at most $m + 1$ times.
-/

namespace Cslib.MachineLearning.MonotonicValuePropagation.AlgorithmTest

open Cslib.MachineLearning.MonotonicValuePropagation

variable {S A H : ℕ}

/-- Before the first episode the latest batch of every triple is empty. -/
example (d : ℕ → Episode S A H) (h : Fin H) (s : Fin S) (a : Fin A) :
    latestBatch d 0 h s a = ∅ := by
  simp [latestBatch]

/-- Before the first episode the batch count of every triple is $1$. -/
example (d : ℕ → Episode S A H) (h : Fin H) (s : Fin S) (a : Fin A) :
    batchCount d 0 h s a = 1 := by
  simp [batchCount, latestBatch]

/-- Before the first episode the reward estimate of every triple is $0$. -/
example (d : ℕ → Episode S A H) (h : Fin H) (s : Fin S) (a : Fin A) :
    rewardEstimate d 0 h s a = 0 := by
  simp [rewardEstimate, latestBatch]

/-- Before the first episode the transition estimate of every triple is the uniform value $1/S$. -/
example (d : ℕ → Episode S A H) (h : Fin H) (s : Fin S) (a : Fin A) (s' : Fin S) :
    transitionEstimate d 0 h s a s' = 1 / S := by
  simp [transitionEstimate, latestBatch]

/-- After $5$ visits, the latest closed batch closed at the visit numbered $4$ and holds the visits
numbered $3$ and $4$. -/
example : batchStart 5 = 2 ∧ batchEnd 5 = 4 := by
  have h : Nat.log 2 5 = 2 := by decide
  simp [batchStart, batchEnd, h]

/-- The optimistic value at a state is the optimistic action value of the policy at that state. -/
example [NeZero A] (K : ℕ) (δ : ℝ) (d : ℕ → Episode S A H) (k : ℕ) (h : Fin H) (s : Fin S) :
    value K δ d k h.castSucc s = actionValue K δ d k h s (policy K δ d k h s) :=
  value_castSucc_eq K δ d k h s

/-- With $S, A, H, K \ge 1$, $0 < \delta \le 1$ and nonnegative rewards, the optimistic action
values before the first episode are $H$. -/
example [NeZero A] (hS : 0 < S) (hH : 0 < H) {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (d : ℕ → Episode S A H) (hrew : ∀ k' j, 0 ≤ (d k').reward j) (h : Fin H)
    (s : Fin S) (a : Fin A) : actionValue K δ d 0 h s a = H :=
  actionValue_eq_of_latestBatch_eq_empty hS (NeZero.pos A) hH hK hδ0 hδ1 hrew
    (by simp [latestBatch])

/-- Over $K = 2^m$ episodes, the estimates of a triple change after at most $m + 1$ episodes. -/
example (d : ℕ → Episode S A H) (h : Fin H) (s : Fin S) (a : Fin A) (m : ℕ) :
    ((Finset.range (2 ^ m)).filter fun k ↦ (rewardEstimate d (k + 1) h s a,
        secondMomentEstimate d (k + 1) h s a, transitionEstimate d (k + 1) h s a) ≠
      (rewardEstimate d k h s a, secondMomentEstimate d k h s a,
        transitionEstimate d k h s a)).card ≤ m + 1 := by
  have h := card_estimateChanges_le d h s a (2 ^ m)
  rwa [Nat.log_pow (by norm_num : 1 < 2)] at h

end Cslib.MachineLearning.MonotonicValuePropagation.AlgorithmTest
