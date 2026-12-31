/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.InductiveInvariant
public import Mathlib.Data.Set.Basic
public import Mathlib.Basic.Finite.Defs

/-!
# Frame invariants of IC3

`Cslib.LTS.ic3FramesInv` specifies the frame invariants. `Cslib.LTS.ic3Strengthen`,
`Cslib.LTS.ic3Propagate`, and `Cslib.LTS.ic3NewFrame` specify the three frame rules.
`Cslib.LTS.ic3FramesInv_iff`, `Cslib.LTS.ic3Strengthen_iff`, `Cslib.LTS.ic3Propagate_iff`,
and `Cslib.LTS.ic3NewFrame_iff` unfold those predicates for importers.

## Main results

`Cslib.LTS.ic3_frameInvariants_preservation_convergence` gives the two initial
counterexample checks, preservation by all three rules, and safety at convergence.
The `Cslib.LTS.ic3FramesInv_iff`, `Cslib.LTS.ic3Strengthen_iff`,
`Cslib.LTS.ic3Propagate_iff`, and `Cslib.LTS.ic3NewFrame_iff` lemmas expose the
predicate bodies.

Source: A. R. Bradley, *SAT-based model checking without unrolling*, VMCAI 2011, LNCS 6538,
Springer, 2011, §4 and §6 (Listing 1.1, assertion A), for finite propositional transition
systems whose rules add clauses and which test clause-set equality of adjacent frames; the
statement here allows any set of states `c` and equality of frames as sets.
-/

public section

namespace Cslib.LTS

def ic3FramesInv {State Label : Type*} (lts : Cslib.LTS State Label)
    (initial safe : Set State) (k : ℕ) (F : ℕ → Set State) : Prop :=
  F 0 = initial ∧
  (∀ (i : ℕ), i < k → F i ⊆ F (i + 1)) ∧
  (∀ (i : ℕ), i < k → F i ⊆ safe) ∧
  (∀ (i : ℕ), i < k → ∀ s a t, s ∈ F i → lts.Tr s a t → t ∈ F (i + 1))

def ic3Strengthen {State Label : Type*} (lts : Cslib.LTS State Label)
    (initial safe : Set State) (k : ℕ) (F F' : ℕ → Set State) : Prop :=
  ∃ (i : ℕ) (c : Set State),
    1 ≤ i ∧ i ≤ k ∧
    (∃ s a t, s ∈ F i ∧ lts.Tr s a t ∧ t ∉ safe ∧ s ∉ c) ∧
    initial ⊆ c ∧
    (∀ s a t, s ∈ (F (i - 1) ∩ c) → lts.Tr s a t → t ∈ c) ∧
    (∀ (j : ℕ), 1 ≤ j → j ≤ i → F' j = F j ∩ c) ∧
    (∀ (j : ℕ), ¬(1 ≤ j ∧ j ≤ i) → F' j = F j)

def ic3Propagate {State Label : Type*} (lts : Cslib.LTS State Label)
    (k : ℕ) (F F' : ℕ → Set State) : Prop :=
  ∃ (i : ℕ) (c : Set State),
    i < k ∧ F i ⊆ c ∧
    (∀ s a t, s ∈ F i → lts.Tr s a t → t ∈ c) ∧
    F' (i + 1) = F (i + 1) ∩ c ∧
    (∀ (j : ℕ), j ≠ i + 1 → F' j = F j)

def ic3NewFrame {State Label : Type*} (lts : Cslib.LTS State Label)
    (safe : Set State) (k : ℕ) (F F' : ℕ → Set State) : Prop :=
  F k ⊆ safe ∧
  (∀ s a t, s ∈ F k → lts.Tr s a t → t ∈ safe) ∧
  F' (k + 1) = safe ∧
  (∀ (j : ℕ), j ≤ k → F' j = F j)

public theorem ic3FramesInv_iff {State Label : Type*} (lts : Cslib.LTS State Label)
    (initial safe : Set State) (k : ℕ) (F : ℕ → Set State) :
    lts.ic3FramesInv initial safe k F ↔
      (F 0 = initial ∧
      (∀ (i : ℕ), i < k → F i ⊆ F (i + 1)) ∧
      (∀ (i : ℕ), i < k → F i ⊆ safe) ∧
      (∀ (i : ℕ), i < k → ∀ s a t, s ∈ F i → lts.Tr s a t → t ∈ F (i + 1))) :=
  Iff.rfl

public theorem ic3Strengthen_iff {State Label : Type*} (lts : Cslib.LTS State Label)
    (initial safe : Set State) (k : ℕ) (F F' : ℕ → Set State) :
    lts.ic3Strengthen initial safe k F F' ↔
      ∃ (i : ℕ) (c : Set State),
        1 ≤ i ∧ i ≤ k ∧
        (∃ s a t, s ∈ F i ∧ lts.Tr s a t ∧ t ∉ safe ∧ s ∉ c) ∧
        initial ⊆ c ∧
        (∀ s a t, s ∈ (F (i - 1) ∩ c) → lts.Tr s a t → t ∈ c) ∧
        (∀ (j : ℕ), 1 ≤ j → j ≤ i → F' j = F j ∩ c) ∧
        (∀ (j : ℕ), ¬(1 ≤ j ∧ j ≤ i) → F' j = F j) :=
  Iff.rfl

public theorem ic3Propagate_iff {State Label : Type*} (lts : Cslib.LTS State Label)
    (k : ℕ) (F F' : ℕ → Set State) :
    lts.ic3Propagate k F F' ↔
      ∃ (i : ℕ) (c : Set State),
        i < k ∧ F i ⊆ c ∧
        (∀ s a t, s ∈ F i → lts.Tr s a t → t ∈ c) ∧
        F' (i + 1) = F (i + 1) ∩ c ∧
        (∀ (j : ℕ), j ≠ i + 1 → F' j = F j) :=
  Iff.rfl

public theorem ic3NewFrame_iff {State Label : Type*} (lts : Cslib.LTS State Label)
    (safe : Set State) (k : ℕ) (F F' : ℕ → Set State) :
    lts.ic3NewFrame safe k F F' ↔
      (F k ⊆ safe ∧
      (∀ s a t, s ∈ F k → lts.Tr s a t → t ∈ safe) ∧
      F' (k + 1) = safe ∧
      (∀ (j : ℕ), j ≤ k → F' j = F j)) :=
  Iff.rfl

private theorem ic3FramesInv_mono {State : Type*} (k : ℕ) (F : ℕ → Set State)
    (hchain : ∀ (i : ℕ), i < k → F i ⊆ F (i + 1)) {a b : ℕ} (hab : a ≤ b)
    (hbk : b ≤ k) : F a ⊆ F b := by
  induction b, hab using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ b hab ih => exact (ih (by omega)).trans (hchain b (by omega))

section

variable {State Label : Type*} (lts : Cslib.LTS State Label) (initial safe : Set State)
  (k : ℕ) (F F' : ℕ → Set State) (hF : lts.ic3FramesInv initial safe k F)

include hF

-- Shared by strengthening and propagation. Suppose `F` satisfies the frame invariants,
-- `F' 0 = F 0`, and `F' (j + 1)` is `F (j + 1) ∩ c` if `cut j` holds and `F (j + 1)` otherwise.
-- If, whenever `cut j` holds, every state of `F' j` and all its successors lie in `c`, then `F'`
-- satisfies the frame invariants.
private theorem ic3FramesInv_cut (c : Set State) (cut : ℕ → Prop) (hz : F' 0 = F 0)
    (hcut : ∀ j, cut j → F' (j + 1) = F (j + 1) ∩ c)
    (hkeep : ∀ j, ¬cut j → F' (j + 1) = F (j + 1))
    (hclosed : ∀ j, cut j → ∀ s ∈ F' j, s ∈ c ∧ ∀ a t, lts.Tr s a t → t ∈ c) :
    lts.ic3FramesInv initial safe k F' := by
  have hsub (j : ℕ) : F' j ⊆ F j := by
    cases j with
    | zero => rw [hz]
    | succ j =>
      by_cases h : cut j
      · rw [hcut j h]; exact Set.inter_subset_left
      · rw [hkeep j h]
  refine ⟨hz.trans hF.1, ?_, fun j hj => (hsub j).trans (hF.2.2.1 j hj), ?_⟩
  · intro j hj s hs
    have ht := hF.2.1 j hj (hsub j hs)
    by_cases h : cut j
    · rw [hcut j h]; exact ⟨ht, (hclosed j h s hs).1⟩
    · rwa [hkeep j h]
  · intro j hj s a t hs hst
    have ht := hF.2.2.2 j hj s a t (hsub j hs) hst
    by_cases h : cut j
    · rw [hcut j h]; exact ⟨ht, (hclosed j h s hs).2 a t hst⟩
    · rwa [hkeep j h]

private theorem ic3FramesInv_strengthen (h : lts.ic3Strengthen initial safe k F F') :
    lts.ic3FramesInv initial safe k F' := by
  rcases h with ⟨i, c, hi, hik, _, hinit, hclosed, hcut, hkeep⟩
  refine ic3FramesInv_cut lts initial safe k F F' hF c (· < i) (hkeep 0 (by omega))
    (fun j hj => hcut _ (by omega) hj) (fun j hj => hkeep _ (by omega)) ?_
  intro j hj s hs
  have hs' : s ∈ F j ∩ c := by
    by_cases hz : j = 0
    · subst j
      rw [hkeep 0 (by omega), hF.1] at hs
      exact ⟨hF.1.symm ▸ hs, hinit hs⟩
    · rwa [hcut j (by omega) (by omega)] at hs
  exact ⟨hs'.2, fun a t => hclosed s a t
    ⟨ic3FramesInv_mono k F hF.2.1 (by omega) (by omega) hs'.1, hs'.2⟩⟩

private theorem ic3FramesInv_propagate (h : lts.ic3Propagate k F F') :
    lts.ic3FramesInv initial safe k F' := by
  rcases h with ⟨i, c, _, hinc, hclosed, hcut, hkeep⟩
  refine ic3FramesInv_cut lts initial safe k F F' hF c (· = i) (hkeep 0 (by omega))
    (by rintro _ rfl; exact hcut) (fun j hj => hkeep _ (by omega)) ?_
  rintro _ rfl s hs
  rw [hkeep _ (by omega)] at hs
  exact ⟨hinc hs, fun a t => hclosed s a t hs⟩

private theorem ic3FramesInv_newFrame (h : lts.ic3NewFrame safe k F F') :
    lts.ic3FramesInv initial safe (k + 1) F' := by
  rcases hF with ⟨hzero, hchain, hsafe, hstep⟩
  rcases h with ⟨hksafe, hkstep, hnew, hkeep⟩
  refine ⟨(hkeep 0 (by omega)).trans hzero, ?_, ?_, ?_⟩ <;> intro j hj <;>
    rw [hkeep j (by omega)] <;> rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
  · rw [hkeep _ h]; exact hchain j h
  · rwa [hnew]
  · exact hsafe j h
  · exact hksafe
  · rw [hkeep _ h]; exact hstep j h
  · rwa [hnew]

end

/-- **Frame invariants of IC3.** Let `lts` be a labelled transition system with initial states
`initial` and safe states `safe` (transition images are over all labels).
Either some `initial` state lies outside `safe` (counterexample of length `0`), or some one-step
successor of `initial` lies outside `safe` (counterexample of length `1`), or both length-`0` and
length-`1` checks succeed. When both succeed and frames `F 0, …, F k` satisfy the frame
invariants (`ic3FramesInv`: `F 0 = initial`, `F i ⊆ F (i + 1)`, `F i ⊆ safe`, and successors of
`F i` in `F (i + 1)`, all for `i < k`), each IC3 rule preserves them: strengthening
(`ic3Strengthen`) intersects `F 1, …, F i`, for some `1 ≤ i ≤ k`, with a set of states `c` that
contains `initial`, contains every successor of a state of `F (i - 1) ∩ c`, and excludes some
state of `F i` that has a successor outside `safe`; propagation (`ic3Propagate`) intersects
`F (i + 1)`, for some `i < k`, with a set of states `c` that contains `F i` and every successor
of a state of `F i`; adding a frame (`ic3NewFrame`) keeps `F 0, …, F k` and sets
`F (k + 1) = safe` once `F k` and its successors lie in `safe`, after which the invariants hold
for `F 0, …, F (k + 1)`. Moreover, if `F i = F (i + 1)` for some `i < k`, then `F i` is inductive
from `initial` (`Cslib.LTS.InductiveFrom`), `F i ⊆ safe`, and every state reachable from
`initial` (`Cslib.LTS.reachableFrom`) lies in `safe`.

Source: A. R. Bradley, *SAT-based model checking without unrolling*, VMCAI 2011, LNCS 6538,
Springer, 2011, §4 and §6 (Listing 1.1, assertion A), for finite propositional transition
systems whose rules add clauses and which test clause-set equality of adjacent frames; the
statement here allows any set of states `c` and equality of frames as sets. -/
public theorem ic3_frameInvariants_preservation_convergence
    {State Label : Type*} (lts : Cslib.LTS State Label)
    (initial safe : Set State) (k : ℕ) (F : ℕ → Set State) :
    (∃ s, s ∈ initial ∧ s ∉ safe) ∨
    (∃ s a t, s ∈ initial ∧ lts.Tr s a t ∧ t ∉ safe) ∨
    ((initial ⊆ safe) ∧
     (∀ s a t, s ∈ initial → lts.Tr s a t → t ∈ safe) ∧
     (lts.ic3FramesInv initial safe k F →
       (∀ (F' : ℕ → Set State),
         lts.ic3Strengthen initial safe k F F' → lts.ic3FramesInv initial safe k F') ∧
       (∀ (F' : ℕ → Set State),
         lts.ic3Propagate k F F' → lts.ic3FramesInv initial safe k F') ∧
       (∀ (F' : ℕ → Set State),
         lts.ic3NewFrame safe k F F' → lts.ic3FramesInv initial safe (k + 1) F') ∧
       (∀ (i : ℕ), i < k → F i = F (i + 1) →
         lts.InductiveFrom initial (F i) ∧ F i ⊆ safe ∧ lts.reachableFrom initial ⊆ safe)))
    := by
  refine or_iff_not_imp_left.mpr fun hzero => or_iff_not_imp_left.mpr fun hone => ?_
  refine ⟨fun s hs => Classical.byContradiction fun hn => hzero ⟨s, hs, hn⟩,
    fun s a t hs hst => Classical.byContradiction fun hn => hone ⟨s, a, t, hs, hst, hn⟩, ?_⟩
  intro hF
  refine ⟨fun F' => ic3FramesInv_strengthen lts initial safe k F F' hF,
    fun F' => ic3FramesInv_propagate lts initial safe k F F' hF,
    fun F' => ic3FramesInv_newFrame lts initial safe k F F' hF, ?_⟩
  intro i hi heq
  have hJ : lts.InductiveFrom initial (F i) := by
    refine ⟨?_, ?_⟩
    · rw [← hF.1]
      exact ic3FramesInv_mono k F hF.2.1 (Nat.zero_le i) (by omega)
    · intro s a t hst hs
      rw [heq]
      exact hF.2.2.2 i hi s a t hs hst
  exact ⟨hJ, hF.2.2.1 i hi,
    (lts.reachableFrom_subset_of_inductive hJ).trans (hF.2.2.1 i hi)⟩

end Cslib.LTS
