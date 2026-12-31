/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.QSATKComplete.Defs

/-!
# Quantifying a whole block

A run of equal quantifiers is a single choice of a word of the run length. Assignments
are updated in prefix order. This description works even before testing label uniqueness.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.QSATKComplete

open Cslib.Complexity.Classes

/-- Quantify over the words satisfying `D`, existentially for `true` and universally for
`false`. -/
def chooseWord (e : Bool) (D F : List Bool → Prop) : Prop :=
  if e then ∃ w, D w ∧ F w else ∀ w, D w → F w

/-- Changing a word domain by a surjection preserves both quantifiers if the predicates
agree on corresponding words. -/
theorem chooseWord_onto {e : Bool} {D D' F F' : List Bool → Prop} (u : List Bool → List Bool)
    (hm : ∀ w, D w → D' (u w)) (hs : ∀ v, D' v → ∃ w, D w ∧ u w = v)
    (hf : ∀ w, D w → (F w ↔ F' (u w))) : chooseWord e D F ↔ chooseWord e D' F' := by
  cases e <;> simp only [chooseWord, Bool.false_eq_true, ↓reduceIte]
  · constructor
    · intro h v hv
      obtain ⟨w, hw, rfl⟩ := hs v hv
      exact (hf w hw).mp (h w hw)
    · exact fun h w hw => (hf w hw).mpr (h _ (hm w hw))
  · constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨_, hm w hw, (hf w hw).mp h⟩
    · rintro ⟨v, hv, h⟩
      obtain ⟨w, hw, rfl⟩ := hs v hv
      exact ⟨w, hw, (hf w hw).mpr h⟩

/-- The leading bounded word quantifier of `AltQuant`, with the rest of the words in order. -/
theorem alt_succ (b : ℕ → ℕ) (k : ℕ) (e : Bool) (R : List Bool × List (List Bool) → Bool)
    (x : List Bool) : AltQuant b (k + 1) e R x ↔
      chooseWord e (fun w => w.length ≤ b x.length)
        (fun w => AltQuant b k (!e) (fun p => R (p.1, w :: p.2)) x) := by
  cases e <;> simp [AltQuant, chooseWord]

/-- Apply the simultaneous list of label and bit pairs from left to right. Labels beyond the
end of the shorter list are not assigned. -/
def putBits (vs : List ℕ) (w : List Bool) (a : ℕ → Bool) : ℕ → Bool :=
  (vs.zip w).foldl (fun f p => Function.update f p.1 p.2) a

private theorem choose_cons (e : Bool) (n : ℕ) (F : List Bool → Prop) :
    chooseWord e (fun w => w.length = n + 1) F ↔
      if e then chooseWord e (fun w => w.length = n) (fun w => F (true :: w)) ∨
        chooseWord e (fun w => w.length = n) (fun w => F (false :: w))
      else chooseWord e (fun w => w.length = n) (fun w => F (true :: w)) ∧
        chooseWord e (fun w => w.length = n) (fun w => F (false :: w)) := by
  cases e <;> simp only [chooseWord, Bool.false_eq_true, ↓reduceIte]
  · constructor
    · exact fun h => ⟨fun w hw => h _ (by simp [hw]), fun w hw => h _ (by simp [hw])⟩
    · rintro ⟨ht, hf⟩ (_ | ⟨b, w⟩) hw
      · simp at hw
      · cases b
        · exact hf w (Nat.succ.inj hw)
        · exact ht w (Nat.succ.inj hw)
  · constructor
    · rintro ⟨(_ | ⟨b, w⟩), hw, h⟩
      · simp at hw
      · cases b
        · exact Or.inr ⟨w, Nat.succ.inj hw, h⟩
        · exact Or.inl ⟨w, Nat.succ.inj hw, h⟩
    · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩)
      · exact ⟨true :: w, by simp [hw], h⟩
      · exact ⟨false :: w, by simp [hw], h⟩

/-- A constant-sign segment of the prefix quantifies exactly the words of its length,
writing the chosen bits to its labels in order. -/
theorem eval_run (e : Bool) (vs : List ℕ) (p : List (Bool × ℕ)) (A : List QBFMatrixGate)
    (a : ℕ → Bool) : EvalQBFK (vs.map (Prod.mk e) ++ p) A a ↔
      chooseWord e (fun w => w.length = vs.length) (fun w => EvalQBFK p A (putBits vs w a)) := by
  induction vs generalizing a with
  | nil => cases e <;> simp [chooseWord, putBits]
  | cons v vs ih =>
    rw [List.length_cons, choose_cons, List.map_cons, List.cons_append, EvalQBFK]
    simp only [ih]
    rfl

/-- Inserting a nonempty sign block at the front increases the count by one provided the
remainder is empty or starts with the opposite sign. -/
theorem count_run (e : Bool) (vs : List ℕ) (p : List (Bool × ℕ)) (hv : vs ≠ [])
    (hp : p.head?.map Prod.fst ≠ some e) :
    blockCount (vs.map (Prod.mk e) ++ p) = 1 + blockCount p := by
  have h : blockCountAux e p = blockCount p := by
    cases p with
    | nil => rfl
    | cons y p =>
      obtain ⟨b, v⟩ := y
      simp only [List.head?_cons, Option.map_some, ne_eq, Option.some.injEq] at hp
      simp [blockCountAux, blockCount, hp]
  cases vs with
  | nil => contradiction
  | cons v vs =>
    simp only [List.map_cons, List.cons_append, blockCount]
    congr 1
    induction vs with
    | nil => exact h
    | cons w vs ih =>
      simp only [List.map_cons, List.cons_append, blockCountAux, ↓reduceIte, zero_add]
      exact ih (by simp)

end MetaMathlibExt.Complexity.KeyTheorems.QSATKComplete
