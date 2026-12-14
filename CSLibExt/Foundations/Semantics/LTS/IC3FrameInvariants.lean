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
# IC3/PDR Frame Invariants Preservation and Convergence

This module proves Bradley's (VMCAI 2011) IC3/PDR frame-invariant preservation under
strengthening (`ic3Strengthen`), clause propagation (`ic3Propagate`), and frame creation
(`ic3NewFrame`), together with inductive safety upon adjacent-frame convergence ($F_i = F_{i+1}$).
-/

@[expose] public section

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

section Helpers

private lemma ic3FramesInv_mono {State Label : Type*} {lts : Cslib.LTS State Label}
    {initial safe : Set State} {k : ℕ} {F : ℕ → Set State}
    (hinv : lts.ic3FramesInv initial safe k F) {a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    F a ⊆ F b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    exact Set.Subset.rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hbk)).trans
        (hinv.2.1 b (Nat.succ_le_iff.mp hbk))

private lemma ic3FramesInv_strengthen {State Label : Type*} {lts : Cslib.LTS State Label}
    {initial safe : Set State} {k : ℕ} {F F' : ℕ → Set State}
    (hinv : lts.ic3FramesInv initial safe k F)
    (hstr : lts.ic3Strengthen initial safe k F F') :
    lts.ic3FramesInv initial safe k F' := by
  rcases hinv with ⟨hF0, hmono, hsafe, himg⟩
  have hinv_full : lts.ic3FramesInv initial safe k F := ⟨hF0, hmono, hsafe, himg⟩
  rcases hstr with ⟨i, c, hi1, hik, _, hinit_c, hrel, hF'_in, hF'_out⟩
  have hF'0 : F' 0 = initial := by
    rw [hF'_out 0 (by omega), hF0]
  refine ⟨hF'0, ?_, ?_, ?_⟩
  · intro j hjk
    by_cases hj0 : j = 0
    · subst hj0
      rw [hF'0, hF'_in 1 (by omega) hi1]
      intro s hs
      exact ⟨hmono 0 hjk (hF0.symm ▸ hs), hinit_c hs⟩
    · by_cases hji : j + 1 ≤ i
      · rw [hF'_in j (by omega) (by omega), hF'_in (j + 1) (by omega) hji]
        intro s ⟨hsF, hsc⟩
        exact ⟨hmono j hjk hsF, hsc⟩
      · by_cases hjeq : j = i
        · subst hjeq
          rw [hF'_in j hi1 (le_refl j), hF'_out (j + 1) (by omega)]
          intro s ⟨hsF, _⟩
          exact hmono j hjk hsF
        · rw [hF'_out j (by omega), hF'_out (j + 1) (by omega)]
          exact hmono j hjk
  · intro j hjk
    by_cases hj : 1 ≤ j ∧ j ≤ i
    · rw [hF'_in j hj.1 hj.2]
      exact Set.inter_subset_left.trans (hsafe j hjk)
    · rw [hF'_out j hj]
      exact hsafe j hjk
  · intro j hjk s a t hs htr
    by_cases hj0 : j = 0
    · subst hj0
      rw [hF'0] at hs
      rw [hF'_in 1 (by omega) hi1]
      have hs_im1 : s ∈ F (i - 1) :=
        ic3FramesInv_mono hinv_full (Nat.zero_le (i - 1)) (by omega) (hF0.symm ▸ hs)
      exact ⟨himg 0 hjk s a t (hF0.symm ▸ hs) htr, hrel s a t ⟨hs_im1, hinit_c hs⟩ htr⟩
    · by_cases hji : j + 1 ≤ i
      · rw [hF'_in j (by omega) (by omega)] at hs
        rw [hF'_in (j + 1) (by omega) hji]
        have hs_im1 : s ∈ F (i - 1) :=
          ic3FramesInv_mono hinv_full (by omega) (by omega) hs.1
        exact ⟨himg j hjk s a t hs.1 htr, hrel s a t ⟨hs_im1, hs.2⟩ htr⟩
      · by_cases hjeq : j = i
        · subst hjeq
          rw [hF'_in j hi1 (le_refl j)] at hs
          rw [hF'_out (j + 1) (by omega)]
          exact himg j hjk s a t hs.1 htr
        · rw [hF'_out j (by omega)] at hs
          rw [hF'_out (j + 1) (by omega)]
          exact himg j hjk s a t hs htr

private lemma ic3FramesInv_propagate {State Label : Type*} {lts : Cslib.LTS State Label}
    {initial safe : Set State} {k : ℕ} {F F' : ℕ → Set State}
    (hinv : lts.ic3FramesInv initial safe k F)
    (hprop : lts.ic3Propagate k F F') :
    lts.ic3FramesInv initial safe k F' := by
  rcases hinv with ⟨hF0, hmono, hsafe, himg⟩
  rcases hprop with ⟨i, c, hik, hFic, himg_c, hF'_ip1, hF'_other⟩
  have hF'0 : F' 0 = initial := by
    rw [hF'_other 0 (by omega), hF0]
  refine ⟨hF'0, ?_, ?_, ?_⟩
  · intro j hjk
    by_cases hji : j = i
    · subst hji
      rw [hF'_other j (by omega), hF'_ip1]
      intro s hs
      exact ⟨hmono j hjk hs, hFic hs⟩
    · by_cases hjip1 : j = i + 1
      · subst hjip1
        rw [hF'_ip1, hF'_other (i + 2) (by omega)]
        exact Set.inter_subset_left.trans (hmono (i + 1) hjk)
      · rw [hF'_other j hjip1, hF'_other (j + 1) (by omega)]
        exact hmono j hjk
  · intro j hjk
    by_cases hjip1 : j = i + 1
    · subst hjip1
      rw [hF'_ip1]
      exact Set.inter_subset_left.trans (hsafe (i + 1) hjk)
    · rw [hF'_other j hjip1]
      exact hsafe j hjk
  · intro j hjk s a t hs htr
    by_cases hji : j = i
    · subst hji
      rw [hF'_other j (by omega)] at hs
      rw [hF'_ip1]
      exact ⟨himg j hjk s a t hs htr, himg_c s a t hs htr⟩
    · by_cases hjip1 : j = i + 1
      · subst hjip1
        rw [hF'_ip1] at hs
        rw [hF'_other (i + 2) (by omega)]
        exact himg (i + 1) hjk s a t hs.1 htr
      · rw [hF'_other j hjip1] at hs
        rw [hF'_other (j + 1) (by omega)]
        exact himg j hjk s a t hs htr

private lemma ic3FramesInv_newFrame {State Label : Type*} {lts : Cslib.LTS State Label}
    {initial safe : Set State} {k : ℕ} {F F' : ℕ → Set State}
    (hinv : lts.ic3FramesInv initial safe k F)
    (hnew : lts.ic3NewFrame safe k F F') :
    lts.ic3FramesInv initial safe (k + 1) F' := by
  rcases hinv with ⟨hF0, hmono, hsafe, himg⟩
  rcases hnew with ⟨hFksafe, hFkimg, hF'_kp1, hF'_le⟩
  refine ⟨by rw [hF'_le 0 (Nat.zero_le k), hF0], ?_, ?_, ?_⟩
  · intro j hjk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | hjeq
    · rw [hF'_le j (Nat.le_of_lt hlt), hF'_le (j + 1) hlt]
      exact hmono j hlt
    · rw [hjeq, hF'_le k (le_refl k), hF'_kp1]
      exact hFksafe
  · intro j hjk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | hjeq
    · rw [hF'_le j (Nat.le_of_lt hlt)]
      exact hsafe j hlt
    · rw [hjeq, hF'_le k (le_refl k)]
      exact hFksafe
  · intro j hjk s a t hs htr
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | hjeq
    · rw [hF'_le j (Nat.le_of_lt hlt)] at hs
      rw [hF'_le (j + 1) hlt]
      exact himg j hlt s a t hs htr
    · rw [hjeq, hF'_le k (le_refl k)] at hs
      rw [hjeq, hF'_kp1]
      exact hFkimg s a t hs htr

private lemma ic3FramesInv_converged {State Label : Type*} {lts : Cslib.LTS State Label}
    {initial safe : Set State} {k : ℕ} {F : ℕ → Set State}
    (hinv : lts.ic3FramesInv initial safe k F) {i : ℕ} (hik : i < k) (heq : F i = F (i + 1)) :
    lts.InductiveFrom initial (F i) ∧ F i ⊆ safe ∧ lts.reachableFrom initial ⊆ safe := by
  have hinit_Fi : initial ⊆ F i := by
    rw [← hinv.1]
    exact ic3FramesInv_mono hinv (Nat.zero_le i) (Nat.le_of_lt hik)
  have htrInv : lts.TrInv (· ∈ F i) := by
    intro s a t htr hs
    rw [heq]
    exact hinv.2.2.2 i hik s a t hs htr
  have hind : lts.InductiveFrom initial (F i) := ⟨hinit_Fi, htrInv⟩
  have hFi_safe : F i ⊆ safe := hinv.2.2.1 i hik
  exact ⟨hind, hFi_safe, (lts.reachableFrom_subset_of_inductive hind).trans hFi_safe⟩

end Helpers

/-- **Frame invariants of IC3.** Let `lts` be a labelled transition system with finitely many
states, initial states `initial` and safe states `safe` (transition images are over all labels).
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
theorem ic3_frameInvariants_preservation_convergence
    {State Label : Type*} (lts : Cslib.LTS State Label) [Finite State]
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
         lts.InductiveFrom initial (F i) ∧ F i ⊆ safe ∧ lts.reachableFrom initial ⊆ safe))) := by
  by_cases h0 : ∃ s, s ∈ initial ∧ s ∉ safe
  · exact Or.inl h0
  · by_cases h1 : ∃ s a t, s ∈ initial ∧ lts.Tr s a t ∧ t ∉ safe
    · exact Or.inr (Or.inl h1)
    · right; right
      have hinit_safe : initial ⊆ safe := by
        intro s hs
        by_contra hns
        exact h0 ⟨s, hs, hns⟩
      have hstep_safe : ∀ s a t, s ∈ initial → lts.Tr s a t → t ∈ safe := by
        intro s a t hs htr
        by_contra hnt
        exact h1 ⟨s, a, t, hs, htr, hnt⟩
      refine ⟨hinit_safe, hstep_safe, fun hinv => ?_⟩
      exact ⟨fun _ hstr => ic3FramesInv_strengthen hinv hstr,
        fun _ hprop => ic3FramesInv_propagate hinv hprop,
        fun _ hnew => ic3FramesInv_newFrame hinv hnew,
        fun _ hik heq => ic3FramesInv_converged hinv hik heq⟩

end Cslib.LTS
