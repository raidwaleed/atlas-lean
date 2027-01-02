/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Local obstructions to unique majority ancestry

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance between finite words. The
ancestry criterion for a three-site smoother on an integer-indexed tape is local.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RigidMajorityTapePreimages

private def vote (a b c : Bool) := (a && b) || (a && c) || (b && c)

/-- **Parallel majority update on a two-sided bit tape.**
At every integer site read the previous bits at that site and its immediate neighbors.
The new bit is true precisely when at least two of the three reads are true.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan's relative distance concerns finite words. This smoothing
map on integer sites is defined here. -/
def smooth (x : ℤ → Bool) (i : ℤ) := (x (i-1) && x i) || (x (i-1) && x (i+1)) || (x i && x (i+1))

private theorem val (x : ℤ → Bool) (i : ℤ) : smooth x i = vote (x (i-1)) (x i) (x (i+1)) := rfl

private theorem vote_offset {x y : ℤ → Bool} (h : smooth x = y) (c k : ℤ) :
    vote (x (c + (k - 1))) (x (c + k)) (x (c + (k + 1))) = y (c + k) := by
  simpa only [val, add_sub_assoc, add_assoc] using congrFun h (c + k)

private def block (y : ℤ → Bool) (c : ℤ) (v : Bool) (l u : ℤ) :=
  ∀ k : ℤ, l ≤ k → k ≤ u → y (c+k) = v

private theorem local_bits : ∀ (a b c d e f g h i : Bool),
    vote (vote b c d) (vote c d e) (vote d e f) = (vote c d e) →
    vote (vote c d e) (vote d e f) (vote e f g) = (vote d e f) →
    vote (vote d e f) (vote e f g) (vote f g h) = (vote e f g) →
    e ≠ (vote d e f) →
    ((vote b c d) = (vote d e f) ∧
      (vote c d e) = (vote d e f) ∧
      (vote e f g) = (vote d e f) ∧
      (vote f g h) = (vote d e f)) ∨
    ((vote b c d) = (vote d e f) ∧
      (vote c d e) = (vote d e f) ∧
      (vote e f g) = !(vote d e f) ∧
      (vote f g h) = !(vote d e f) ∧
      (vote g h i) = !(vote d e f)) ∨
    ((vote a b c) = !(vote d e f) ∧
      (vote b c d) = !(vote d e f) ∧
      (vote c d e) = !(vote d e f) ∧
      (vote e f g) = (vote d e f) ∧
      (vote f g h) = (vote d e f)) := by
  intro a b c d e f g h i
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> cases h <;> cases i <;> decide

private theorem neighborhood (x y : ℤ → Bool) (same : smooth x = y) (fixed : smooth y = y)
    (c : ℤ) (ne : x c ≠ y c) : (block y c (y c) (-2) 2) ∨
      (block y c (y c) (-2) 0 ∧ block y c (!(y c)) 1 3) ∨
      (block y c (!(y c)) (-3) (-1) ∧ block y c (y c) 0 2) := by
  have step := vote_offset same c
  have stable := vote_offset fixed c
  have z := local_bits (x (c+(-4))) (x (c+(-3))) (x (c+(-2))) (x (c+(-1)))
    (x (c+(0))) (x (c+(1))) (x (c+(2))) (x (c+(3))) (x (c+(4)))
  -- `erw` evaluates the neighboring offsets when matching the seven votes.
  erw [step (-3), step (-2), step (-1), step 0, step 1, step 2, step 3] at z
  have z := z (stable (-1)) (stable 0) (stable 1) (by simpa only [add_zero] using ne)
  simp only [add_zero] at z
  rcases z with z | z | z
  · left; intro k lo hi; interval_cases k <;> simp_all
  · right; left; constructor <;> intro k lo hi <;> interval_cases k <;> simp_all
  · right; right; constructor <;> intro k lo hi <;> interval_cases k <;> simp_all

private theorem bump (y : ℤ → Bool) (fixed : smooth y = y) (c : ℤ)
    (one : block y c (y c) (-2) 2 ∨ (block y c (y c) (-2) 0 ∧ block y c (!(y c)) 1 3)) :
    ∃ x, x ≠ y ∧ smooth x = y := by
  -- Copying the center to its right changes that site only at a block boundary.
  let x (i : ℤ) := if i = c then !(y c) else if i = c + 1 then y c else y i
  refine ⟨x, ?_, ?_⟩
  · intro eq
    simpa [x] using congrFun eq c
  funext i
  by_cases near : i = c - 1 ∨ i = c ∨ i = c + 1 ∨ i = c + 2
  · unfold block at one
    rcases near with rfl | rfl | rfl | rfl <;> rw [val]
    all_goals
      rcases one with h | ⟨h, h'⟩ <;>
        simp +contextual (disch := decide) [x, vote, sub_eq_add_neg, add_assoc, *]
  · rw [← congrFun fixed i, val, val]
    simp (disch := omega) only [x, ite_eq_right]

/-- **A one-site or two-site edit witnesses nonunique stable-tape ancestry.**
Suppose a two-sided bit tape is unchanged by synchronous majority. It has a different
one-step preimage exactly when it contains five consecutive equal bits, or three copies
of one bit immediately followed by three copies of its opposite. In these two cases,
respectively, flipping the central site or flipping the two sites straddling the change
gives such a preimage. No periodicity or finiteness of the competitor's disagreement
set is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines finite-word disagreement distance. The
characterization of a competing smooth-tape ancestor is proved here. -/
theorem ambiguity (y : ℤ → Bool) (fixed : smooth y = y) :
    (∃ x, x ≠ y ∧ smooth x = y) ↔ ∃ c : ℤ,
      (∀ k : ℤ, -2 ≤ k → k ≤ 2 → y (c+k) = y c) ∨
      ((∀ k : ℤ, -2 ≤ k → k ≤ 0 → y (c+k) = y c) ∧
       (∀ k : ℤ, 1 ≤ k → k ≤ 3 → y (c+k) = !(y c))) := by
  classical
  constructor
  · rintro ⟨x,ne,same⟩; obtain ⟨c,bad⟩ := Function.ne_iff.mp ne
    rcases neighborhood x y same fixed c bad with z | z | ⟨a,b⟩
    · exact ⟨c,Or.inl z⟩
    · exact ⟨c,Or.inr z⟩
    · refine ⟨c-1,Or.inr ⟨?_,?_⟩⟩
      · intro k lo hi; have h := a (k-1) (by omega) (by omega)
        have h' := a (-1) (by decide) (by decide)
        have e : c-1+k = c+(k-1) := by ring
        rw [e,h]; simpa only [sub_eq_add_neg] using h'.symm
      · intro k lo hi; have h := b (k-1) (by omega) (by omega)
        have h' := a (-1) (by decide) (by decide)
        have e : c-1+k = c+(k-1) := by ring
        rw [e,h,show c-1 = c+(-1) by ring,h',Bool.not_not]
  · rintro ⟨c,h⟩; exact bump y fixed c h

end MathlibExt.Combinatorics.RigidMajorityTapePreimages
