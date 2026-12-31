/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TailRectangles
import Mathlib.Tactic.Ring

/-!
# A finite cover of the periodic tail

Each trial removes a product of two sets of residues. It suffices that every pair is
removed. No assertion about independence of the two moduli is needed.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

/- Local and auxiliary masks for one coordinate, with a common lower bound on the target. -/
def cut (B : LocalBlock) (A : Extension) (r : List ℤ) (L top : ℕ)
    (rs : List Rect) (w : ℤ) : List Rect :=
  if startAt A w ≤ top then
    let a := B.localMask A w L
    let b := rotate r (-2 * Receiver.det A.T) (disc A * w ^ 2)
    rs.flatMap fun R => R.cut a b
  else rs

/- The empty remainder is stable, so no subsequent coordinate has to be evaluated. -/
def clear (B : LocalBlock) (A : Extension) (r : List ℤ) (L top : ℕ) :
    List ℤ → List Rect → Bool
  | [], rs => rs.isEmpty
  | w :: ws, rs => rs.isEmpty || clear B A r L top ws (cut B A r L top rs w)

def check (B : LocalBlock) (A : Extension) (r : List ℤ) (L top : ℕ) (ws : List ℤ) : Bool :=
  decide (0 < L ∧ 0 < period r) &&
    clear B A r L top ws [⟨recurring L B.primes, Mask.interval (period r)⟩]

variable {B : LocalBlock} {A : Extension} {r : List ℤ} {L top m : ℕ}

theorem find_trial {B : LocalBlock} {A : Extension} {r : List ℤ} {m L top : ℕ}
    {ws : List ℤ} {rs : List Rect} (hc : clear B A r L top ws rs = true) {R : Rect}
    (hR : R ∈ rs) (h : R.holds (m % L) (m % period r)) :
    ∃ w ∈ ws, startAt A w ≤ top ∧ (B.localMask A w L).testBit (m % L) = true ∧
      (rotate r (-2 * Receiver.det A.T) (disc A * w ^ 2)).testBit (m % period r) = true := by
  induction ws generalizing rs R with
  | nil =>
    rw [clear, List.isEmpty_iff] at hc
    simp [hc] at hR
  | cons w ws ih =>
    rw [clear, Bool.or_eq_true, List.isEmpty_iff] at hc
    rcases hc with rfl | hc
    · exact (List.not_mem_nil hR).elim
    unfold cut at hc
    split at hc
    next hw =>
      rcases Rect.cut_sound h (B.localMask A w L)
          (rotate r (-2 * Receiver.det A.T) (disc A * w ^ 2)) with ⟨hl, ht⟩ | ⟨Q, hQ, hq⟩
      · exact ⟨w, List.mem_cons_self, hw, hl, ht⟩
      obtain ⟨u, hu, h'⟩ := ih hc (List.mem_flatMap.mpr ⟨R, hR, hQ⟩) hq
      exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩
    next =>
      obtain ⟨u, hu, h'⟩ := ih hc hR h
      exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩

private theorem clear_sound (hb : B.valid) (ha : A.T = B.keys.stage.T)
    (hr : r ∈ B.keys.stage.rules) (hm : top ≤ m) {ws : List ℤ} {rs : List Rect}
    (hc : clear B A r L top ws rs = true) {R : Rect} (hR : R ∈ rs)
    (h : R.holds (m % L) (m % period r)) : Extension.covered B.keys.stage A m := by
  obtain ⟨w, _, hw, hl, ht⟩ := find_trial hc hR h
  have haux := rotate_sound hr ht A.T.det
  rw [disc_eq, Receiver.det_eq, neg_mul, neg_mul, ← sub_eq_add_neg] at haux
  have hd := (LocalBlock.basic_sound hb.1 ha).1
  exact Or.inr ⟨w, LocalBlock.admissible hb ha hl (neg_of_start hd (hw.trans hm)) haux⟩

theorem check_sound (hb : B.valid) (ha : A.T = B.keys.stage.T)
    (hr : r ∈ B.keys.stage.rules) {ws : List ℤ} (h : check B A r L top ws = true)
    (hs : Squarefree m) (hm : top ≤ m) : Extension.covered B.keys.stage A m := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact clear_sound hb ha hr hm h.2 List.mem_cons_self
    ⟨recurring_bit hs h.1.1 _, Mask.interval_iff.mpr (Nat.mod_lt _ h.1.2)⟩

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
