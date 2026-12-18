/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Greedy.CircularQueueCacheAmortized

/-! # Tests for amortized cache misses of circular queues -/

namespace Cslib.Algorithms.Lean.CircularQueueCache.Tests

/-- Positive test: applying `cacheMisses_amortized` to a concrete 2-line cache (`cacheWords = 4`,
`lineWords = 2`), unaligned buffer (`base = 1`, `slots = 5`), and a 4-operation wraparound trace. -/
example : ∃ K : ℕ,
    let cache : IdealCache.Config := ⟨4, 2, by decide, by decide⟩
    let start : State 5 := ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩
    let ops : List Op := [.enqueue, .enqueue, .dequeue, .enqueue]
    ∃ xs : List ℕ, addresses 1 start ops = some xs ∧
      0 < ops.length ∧
      cache.cacheMisses xs ≤ K * (1 + ops.length / cache.lineWords) := by
  obtain ⟨K, hK⟩ := cacheMisses_amortized
  refine ⟨K, ?_⟩
  let cache : IdealCache.Config := ⟨4, 2, by decide, by decide⟩
  let start : State 5 := ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩
  let ops : List Op := [.enqueue, .enqueue, .dequeue, .enqueue]
  refine ⟨[1, 2, 5, 3], ?_, by decide, ?_⟩
  · decide
  · exact hK cache (by decide) 1 5 start ops [1, 2, 5, 3] (by decide)

private lemma tr_cap_one {c c' : List ℕ} {e : OfflineCaching.CacheEvent ℕ} {r : ℕ}
    (ht : (OfflineCaching.cacheLTS 1).Tr c e c') (hr : e.request = r) (hnot : r ∉ c) :
    (∃ v, e = .miss r v) ∧ c' = [r] := by
  cases e with
  | hit x =>
    simp only [OfflineCaching.CacheEvent.request] at hr
    subst x
    exact absurd ht.1 hnot
  | miss x v =>
    simp only [OfflineCaching.CacheEvent.request] at hr
    subst x
    refine ⟨⟨v, rfl⟩, ?_⟩
    cases v with
    | none =>
      rcases ht with ⟨_, ⟨h0, _⟩ | ⟨hlt, hperm⟩⟩
      · omega
      · have hc : c = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hc
        exact List.perm_singleton.mp hperm
    | some y =>
      rcases ht with ⟨_, _, hlen, hy, hperm⟩
      have her : (c.erase y).length = 0 := by
        rw [List.length_erase_of_mem hy, hlen]
      rw [List.eq_nil_of_length_eq_zero her] at hperm
      exact List.perm_singleton.mp hperm

/-- Negative boundary test: when `cache.lineCapacity = 1` (violating `2 ≤ cache.lineCapacity`),
an alternating trace across two cache lines incurs a miss on every access (`4` misses on `4`
operations, exceeding `1 * (1 + 4 / 2) = 3`). -/
example :
    let cache : IdealCache.Config := ⟨2, 2, by decide, by decide⟩
    let start : State 4 := ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩
    let ops : List Op := [.enqueue, .dequeue, .enqueue, .dequeue]
    cache.lineCapacity = 1 ∧
      addresses 0 start ops = some [2, 0, 3, 1] ∧
      cache.cacheMisses [2, 0, 3, 1] = 4 ∧
      1 * (1 + ops.length / cache.lineWords) < cache.cacheMisses [2, 0, 3, 1] := by
  let cache : IdealCache.Config := ⟨2, 2, by decide, by decide⟩
  have hmiss4 : cache.cacheMisses [2, 0, 3, 1] = 4 := by
    obtain ⟨htr, hreq⟩ := cache.run_legal [2, 0, 3, 1]
    have hline : cache.lineRequests [2, 0, 3, 1] = [1, 0, 1, 0] := by decide
    have hcap1 : cache.lineCapacity = 1 := by decide
    rw [hline] at hreq
    rw [hcap1] at htr
    change cache.cacheMisses [2, 0, 3, 1] = 4
    unfold IdealCache.Config.cacheMisses
    generalize (cache.run [2, 0, 3, 1]).1 = ev at htr hreq ⊢
    generalize (cache.run [2, 0, 3, 1]).2 = cf at htr
    rcases htr with _ | ⟨ht1, htr1⟩; · simp at hreq
    rcases htr1 with _ | ⟨ht2, htr2⟩; · simp at hreq
    rcases htr2 with _ | ⟨ht3, htr3⟩; · simp at hreq
    rcases htr3 with _ | ⟨ht4, htr4⟩; · simp at hreq
    rcases htr4 with _ | ⟨_, _⟩
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hreq
      rcases hreq with ⟨r1, r2, r3, r4⟩
      obtain ⟨⟨v1, hv1⟩, hc1⟩ := tr_cap_one ht1 r1 (by simp)
      subst hc1
      obtain ⟨⟨v2, hv2⟩, hc2⟩ := tr_cap_one ht2 r2 (by simp)
      subst hc2
      obtain ⟨⟨v3, hv3⟩, hc3⟩ := tr_cap_one ht3 r3 (by simp)
      subst hc3
      obtain ⟨⟨v4, hv4⟩, _⟩ := tr_cap_one ht4 r4 (by simp)
      rw [hv1, hv2, hv3, hv4]
      simp [OfflineCaching.misses, List.countP_cons]
    · simp at hreq
  refine ⟨by decide, by decide, hmiss4, ?_⟩
  rw [hmiss4]
  decide

end Cslib.Algorithms.Lean.CircularQueueCache.Tests
