/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Ladder.Cut
public import MathlibExt.GroupTheory.FreeBurnside.Ladder.CommonPrefix
public import MathlibExt.GroupTheory.FreeBurnside.Canonical.Step
import Mathlib.Tactic

/-!
# The choice of winner sides on ladders

`LadderWin` is what IH 10–13 of rank `r` use about the choice `win` of winner sides: every
semicanonical word has a ladder with the local cut rule, and `win` turns the sites of a local rule
`st`. With it, a word is canonical of rank `r` exactly when no site of its ladder is turned
(`LadderWin.mem_Can_iff`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

/- **What IH 10–13 use about the choice of winner sides**: the thresholds satisfy the bounds of the
chain lemmas, `st` is a local rule, every `(κ₀ + 4 τ)`-semicanonical word has a ladder with the
local cut rule, and its winner form is the word of that ladder for the states `st`. -/
structure LadderWin (D : Data) (n r K₀ : ℕ) (κ₀ lam₁ lam₂ : ℚ) (win : Word → Word)
    (st : Ladder → ℕ → Bool) : Prop where
  thr : ThresholdOK (2 * τ + 1) (n + 2 * τ) lam₁ lam₂
  rule : Ladder.LocalRule lam₁ lam₂ st
  exists_cut : ∀ A ∈ D.Scan r (κ₀ + 4 * τ), ∃ Λ : Ladder, Λ.IsCut D n r K₀ A
  win_eq : ∀ A ∈ D.Scan r (κ₀ + 4 * τ), ∀ Λ : Ladder, Λ.IsCut D n r K₀ A →
    win A = Λ.word (st Λ)

namespace Ladder

variable {Λ : Ladder}

/- The last block does not depend on the state behind the last site. -/
theorem Valid.block_last (V : Λ.Valid D n r) (s a : Bool) : Λ.W Λ.t s a = Λ.W Λ.t s false := by
  cases a
  · rfl
  · exact V.last s

/- The word of a ladder only depends on the states of its sites. -/
theorem Valid.word_congr (V : Λ.Valid D n r) {s s' : ℕ → Bool}
    (h : ∀ j, 1 ≤ j → j ≤ Λ.t → s j = s' j) : Λ.word s = Λ.word s' := by
  have key : ∀ j, j < Λ.t → Λ.pre s j = Λ.pre s' j := by
    intro j
    induction j with
    | zero =>
      intro h0
      simp only [pre]
      rw [V.block_zero (s 0), V.block_zero (s' 0), h 1 le_rfl h0]
    | succ j ih =>
      intro hj
      simp only [pre]
      rw [ih (by omega), h (j + 1) (by omega) (by omega), h (j + 2) (by omega) hj]
  unfold word
  rcases Nat.eq_zero_or_pos Λ.t with ht | ht
  · have hl := V.block_last
    rw [ht] at hl
    rw [ht]
    simp only [pre]
    rw [V.block_zero (s 0), V.block_zero (s' 0), hl false (s 1), hl false (s' 1)]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ht
    have hl := V.block_last
    rw [hk] at hl ⊢
    simp only [pre]
    rw [key k (by omega), h (k + 1) (by omega) (by omega), hl (s' (k + 1)) (s (k + 1 + 1)),
      hl (s' (k + 1)) (s' (k + 1 + 1))]

/- The first site ignores its left neighbour: there is none. -/
theorem Valid.leftFree_one (V : Λ.Valid D n r) : RightFree (Λ.site 1).toSite.mirror := by
  intro l s r r'
  have key : ∀ l, (Λ.site 1).y l s = (Λ.site 1).y false s := by
    intro l
    change lext (sideRoot (Λ.b 1) s) (Λ.W (1 - 1) l s) =
      lext (sideRoot (Λ.b 1) s) (Λ.W (1 - 1) false s)
    rw [show (1 : ℕ) - 1 = 0 from rfl, V.block_zero l s]
  simp only [Site.mirror, SplitSite.toSite]
  rw [key r, key r']

/- The last site ignores its right neighbour: there is none. -/
theorem Valid.rightFree_last (V : Λ.Valid D n r) : RightFree (Λ.site Λ.t).toSite := by
  intro l s r r'
  have key : ∀ r, (Λ.site Λ.t).x s r = (Λ.site Λ.t).x s false := by
    intro r
    change rext (sideRoot (Λ.b Λ.t) s) (Λ.W Λ.t s r) =
      rext (sideRoot (Λ.b Λ.t) s) (Λ.W Λ.t s false)
    rw [V.block_last s r]
  simp only [SplitSite.toSite]
  rw [key r, key r']

end Ladder

variable {K₀ : ℕ} {κ₀ κ₁ μ lam₁ lam₂ : ℚ} {win : Word → Word} {st : Ladder → ℕ → Bool}

/- A word with `win A = A` has no turned site. -/
theorem LadderWin.st_eq_false (LW : D.LadderWin n r K₀ κ₀ lam₁ lam₂ win st) (H : D.RootData n r)
    (hr : 2 ≤ r) {A : Word} (hA : A ∈ D.Scan r (κ₀ + 4 * τ)) (hw : win A = A) {Λ : Ladder}
    (C : Λ.IsCut D n r K₀ A) : ∀ j, 1 ≤ j → j ≤ Λ.t → st Λ j = false := by
  have h1 := LW.win_eq A hA Λ C
  rw [hw, ← C.word] at h1
  intro j hj1 hj
  exact (C.good.toValid.word_injective H hr h1 j hj1 hj).symm

/- A word whose ladder has no turned site has `win A = A`. -/
theorem LadderWin.win_eq_self (LW : D.LadderWin n r K₀ κ₀ lam₁ lam₂ win st) {A : Word}
    (hA : A ∈ D.Scan r (κ₀ + 4 * τ)) {Λ : Ladder} (C : Λ.IsCut D n r K₀ A)
    (h : ∀ j, 1 ≤ j → j ≤ Λ.t → st Λ j = false) : win A = A := by
  rw [LW.win_eq A hA Λ C, ← C.word]
  exact C.good.toValid.word_congr h

/- **The canonical words of rank `r` are the semicanonical words whose ladder has no turned
site.** -/
theorem LadderWin.mem_Can_iff (LW : D.LadderWin n r K₀ κ₀ lam₁ lam₂ win st) (H : D.RootData n r)
    (hr : 2 ≤ r) (hc : WinnerConst n κ₀ κ₁ μ) (W : D.WinnerRule n r κ₀ κ₁ μ win) {A : Word}
    {Λ : Ladder} (C : Λ.IsCut D n r K₀ A) :
    A ∈ (D.withWinner n r κ₀ win).Can r ↔
      A ∈ D.Scan r κ₀ ∧ ∀ j, 1 ≤ j → j ≤ Λ.t → st Λ j = false := by
  have hτ0 : (0 : ℚ) ≤ τ := by positivity
  rw [H.mem_Can_iff hr hc W]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, LW.st_eq_false H hr (scan_mono (by linarith) h1) h2 C⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, LW.win_eq_self (scan_mono (by linarith) h1) C h2⟩

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
