/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.MarkingPaging

/-!
# Paging miss-count API

One counting vocabulary across the paging modules: a miss is a request outside
the cache before the step; any online pager whose steps are legal transitions
has a cache-system trace with the same requests and miss count; FIFO has such a
trace from every cache of at most `k` pages; at capacity one every legal trace
from a cache of at most one page has the LRU miss count.

Sources: Sleator and Tarjan 1985 (LRU/FIFO competitiveness); Borodin and
El-Yaniv, *Online Computation and Competitive Analysis*, chapter 3.

Note: `optTrace` is deliberately not part of this API (it disagrees with the
trace semantics at zero capacity; see the test file).

## Cost model

The cost is the number of misses; there is no computation to charge.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Online.PagingMissAPI

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.Paging
  Cslib.Algorithms.Lean.Online.FifoPaging Cslib.Algorithms.Lean.Online.MarkingPaging

variable {α : Type*} [DecidableEq α]

/-- A transition's event is a miss exactly when its request misses the cache. -/
theorem isMiss_eq_of_tr {k : ℕ} {before after : List α} {e : CacheEvent α}
    (h : (cacheLTS k).Tr before e after) : e.isMiss = !decide (e.request ∈ before) := by
  rcases e with r | ⟨r, _ | v⟩ <;> cases h <;> simp_all [CacheEvent.request, CacheEvent.isMiss]

/-- For pages with decidable equality, prepending the event of a legal cache transition to any
list of events adds zero misses if the requested page was in the cache before the step and one
otherwise. -/
private theorem misses_cons_of_tr {k : ℕ} {before after : List α} {e : CacheEvent α}
    (h : (cacheLTS k).Tr before e after) (events : List (CacheEvent α)) :
    misses (e :: events) = (if e.request ∈ before then 0 else 1) + misses events := by
  simp only [misses, List.countP_cons, isMiss_eq_of_tr h]
  by_cases hp : e.request ∈ before <;> simp [hp, Nat.add_comm]

/-- Any legal online pager has a cache-system trace matching requests and misses. -/
theorem exists_trace_of_tr {k : ℕ} (A : OnlinePager α k)
    (hstep : ∀ (q : A.State) (p : α), ∃ e : CacheEvent α, e.request = p ∧
      (cacheLTS k).Tr (A.cache q) e (A.cache (A.step q p))) :
    ∀ (q : A.State) (σ : List α), ∃ events : List (CacheEvent α),
      (cacheLTS k).MTr (A.cache q) events (A.cache (σ.foldl A.step q)) ∧
      events.map CacheEvent.request = σ ∧ misses events = A.misses q σ := by
  intro q σ
  induction σ generalizing q with
  | nil => exact ⟨[], .refl, rfl, rfl⟩
  | cons p σ ih =>
      obtain ⟨e, rfl, htr⟩ := hstep q p
      obtain ⟨events, hMTr, rfl, hmiss⟩ := ih (A.step q e.request)
      refine ⟨e :: events, .stepL htr hMTr, rfl, ?_⟩
      rw [OnlinePager.misses, misses_cons_of_tr htr, hmiss]

/-- Every FIFO step from a cache of at most `k` pages is justified by a cache-system
transition for the request. -/
theorem exists_tr_fifoStep {k : ℕ} {c : List α} (hck : c.length ≤ k) (p : α) :
    ∃ e : CacheEvent α, e.request = p ∧ (cacheLTS k).Tr c e (fifoStep k c p) := by
  by_cases hp : p ∈ c
  · exact ⟨.hit p, rfl, hp, by simp [fifoStep, hp]⟩
  · by_cases hlt : c.length < k
    · exact ⟨.miss p none, rfl, hp, .inr ⟨hlt, by simp [fifoStep, hp, hlt]⟩⟩
    · rcases c with _ | ⟨hd, tl⟩
      · have hk : k = 0 := by simpa using hlt
        subst k
        exact ⟨.miss p none, rfl, hp, .inl ⟨rfl, rfl, by simp [fifoStep]⟩⟩
      · have hfull : (hd :: tl).length = k := by omega
        refine ⟨.miss p (some hd), rfl, ?_, hp, hfull, List.mem_cons_self, ?_⟩
        · rw [← hfull]; simp
        · rw [fifoStep, ite_eq_right hp, ite_eq_right hlt]; simp

/-- From a cache of at most `k` pages, FIFO has a cache-system trace with the same
requests and miss count. -/
theorem exists_trace_fifoStep {k : ℕ} {c : List α} (hck : c.length ≤ k) (σ : List α) :
    ∃ events : List (CacheEvent α), (cacheLTS k).MTr c events (σ.foldl (fifoStep k) c) ∧
      events.map CacheEvent.request = σ ∧ misses events = policyMisses (fifoStep k) c σ := by
  induction σ generalizing c with
  | nil => exact ⟨[], .refl, rfl, rfl⟩
  | cons p σ ih =>
      obtain ⟨e, rfl, htr⟩ := exists_tr_fifoStep hck p
      have hck' : (fifoStep k c e.request).length ≤ k := by
        unfold fifoStep
        split_ifs with _ hlt
        · exact hck
        · simpa [Nat.add_one_le_iff] using hlt
        · simpa using hck
      obtain ⟨events, hMTr, rfl, hmiss⟩ := ih hck'
      refine ⟨e :: events, .stepL htr hMTr, rfl, ?_⟩
      rw [policyMisses, misses_cons_of_tr htr, hmiss]

/-- At capacity one, every legal trace from a cache of at most one page has the LRU miss count. -/
theorem misses_eq_lruMisses_one {c c' : List α} {events : List (CacheEvent α)}
    (h : (cacheLTS 1).MTr c events c') (hck : c.length ≤ 1) :
    misses events = lruMisses 1 c (events.map CacheEvent.request) := by
  induction h with
  | refl => rfl
  | @stepL s1 e s2 es s3 htr _ ih =>
      have hforce : s2 = lruStep 1 s1 e.request := by
        rcases s1 with _ | ⟨x, _ | _⟩ <;> rcases e with r | ⟨r, _ | v⟩ <;>
          obtain ⟨h, hrest⟩ := htr <;> simp_all [lruStep, CacheEvent.request]
        -- A miss with eviction must evict the only cached page.
        obtain ⟨-, rfl, hperm⟩ := hrest
        simpa using hperm
      subst hforce
      rw [misses_cons_of_tr htr, ih (List.length_take_le _ _), List.map_cons, lruMisses]

end Cslib.Algorithms.Lean.Online.PagingMissAPI
