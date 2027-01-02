/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Ladder.WinnerChoice
import Mathlib.Tactic

/-!
# The winner state of a site

The winner side of a site of a ladder: the side whose measure is smaller when the neighbours run
through their certified sides, and a rule for ties (compare Section 5 of Atkarskaya, Rips and Tent,
arXiv:2303.15997v5). Since the measure of a side splits into a part on the left of the cut, which
only depends on the left neighbour, and a part on the right, which only depends on the right
neighbour, the least measure of a side is the sum of the least parts.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

namespace Ladder

open Classical in
/- The least value of `f` on the states `l` with `C l`, or `f false` if there is none. -/
noncomputable def bmin (C : Bool → Prop) (f : Bool → ℕ) : ℕ :=
  if C false ∧ C true then min (f false) (f true) else if C true then f true else f false

private theorem bmin_le {C : Bool → Prop} {f : Bool → ℕ} {l : Bool} (hl : C l) :
    bmin C f ≤ f l := by
  unfold bmin
  cases l
  · by_cases h : C true
    · rw [ite_eq_left ⟨hl, h⟩]; exact min_le_left _ _
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]
  · by_cases h : C false
    · rw [ite_eq_left ⟨h, hl⟩]; exact min_le_right _ _
    · rw [ite_eq_right (fun h' => h h'.1), ite_eq_left hl]

private theorem exists_bmin {C : Bool → Prop} {f : Bool → ℕ} {l : Bool} (hl : C l) :
    ∃ l', C l' ∧ f l' = bmin C f := by
  unfold bmin
  by_cases h1 : C false ∧ C true
  · rw [ite_eq_left h1]
    rcases le_total (f false) (f true) with h | h
    · exact ⟨false, h1.1, (min_eq_left h).symm⟩
    · exact ⟨true, h1.2, (min_eq_right h).symm⟩
  · rw [ite_eq_right h1]
    by_cases h2 : C true
    · rw [ite_eq_left h2]; exact ⟨true, h2, rfl⟩
    · rw [ite_eq_right h2]
      cases l
      · exact ⟨false, hl, rfl⟩
      · exact absurd hl h2

/- `bmin C f` for a function `f` with equal values. -/
theorem bmin_const {C : Bool → Prop} {f : Bool → ℕ} (h : f false = f true) :
    bmin C f = f false := by
  unfold bmin
  split_ifs
  · rw [h, min_self]
  · exact h.symm
  · rfl

/- `bmin C f` depends on `C` only up to equivalence. -/
theorem bmin_congr {C C' : Bool → Prop} (h : ∀ s, C s ↔ C' s) (f : Bool → ℕ) :
    bmin C f = bmin C' f := by
  rw [show C = C' from funext fun s => propext (h s)]

/- A rule for ties: from the root and the cut of a site, the length of the root and the least
parts of the two sides on the left and on the right of the cut, a state. -/
abbrev TieRule := Word → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

open Classical in
/- The side of the site `q` with the root `b` and the cut `K` whose least measure is smaller, when
the left and right neighbours run through the states with `CL` and `CR`; on a tie, the rule `tie`
decides. A site with an empty root gets the side `false`. -/
noncomputable def chooseSide (tie : TieRule) (b : Word) (K : ℕ) (q : SplitSite)
    (CL CR : Bool → Prop) : Bool :=
  if q.p = 0 then false
  else if bmin CL (fun l => q.y l false) + bmin CR (fun r => q.x false r) <
      bmin CL (fun l => q.y l true) + bmin CR (fun r => q.x true r) then false
  else if bmin CL (fun l => q.y l true) + bmin CR (fun r => q.x true r) <
      bmin CL (fun l => q.y l false) + bmin CR (fun r => q.x false r) then true
  else tie b K q.p (bmin CL (fun l => q.y l false)) (bmin CR (fun r => q.x false r))
    (bmin CL (fun l => q.y l true)) (bmin CR (fun r => q.x true r))

/- The least measure of the chosen side is at most that of the other side. -/
private theorem chooseSide_spec (tie : TieRule) (b : Word) (K : ℕ) (q : SplitSite)
    (CL CR : Bool → Prop) : let s := chooseSide tie b K q CL CR
    q.p = 0 ∨ bmin CL (fun l => q.y l s) + bmin CR (fun r => q.x s r) ≤
      bmin CL (fun l => q.y l (!s)) + bmin CR (fun r => q.x (!s) r) := by
  intro s
  by_cases hp : q.p = 0
  · exact Or.inl hp
  right
  have hs : s = chooseSide tie b K q CL CR := rfl
  unfold chooseSide at hs
  rw [ite_eq_right hp] at hs
  split_ifs at hs with h1 h2
  · rw [hs]; exact h1.le
  · rw [hs]; exact h2.le
  · cases s <;> simp only [Bool.not_false, Bool.not_true] <;> omega

/- **The chosen side is not longer** than the other one. -/
private theorem notLonger_chooseSide {lam₁ lam₂ : ℚ} (tie : TieRule) (b : Word) (K : ℕ)
    (q : SplitSite) (ls rs : List Site) :
    NotLonger lam₁ lam₂ ls q.toSite rs
      (chooseSide tie b K q (Certified lam₁ lam₂ ls) (Certified lam₁ lam₂ rs)) := by
  have hspec := chooseSide_spec tie b K q (Certified lam₁ lam₂ ls) (Certified lam₁ lam₂ rs)
  simp only at hspec
  set s := chooseSide tie b K q (Certified lam₁ lam₂ ls) (Certified lam₁ lam₂ rs)
  intro l r hl hr
  rcases hspec with hp | hle
  · refine ⟨l, r, hl, hr, ?_⟩
    change ((q.y l s : ℚ) + q.x s r) / q.p ≤ ((q.y l (!s) : ℚ) + q.x (!s) r) / q.p
    rw [hp, Nat.cast_zero, div_zero, div_zero]
  · obtain ⟨l', hl', hyl⟩ := exists_bmin (f := fun l => q.y l s) hl
    obtain ⟨r', hr', hxr⟩ := exists_bmin (f := fun r => q.x s r) hr
    refine ⟨l', r', hl', hr', ?_⟩
    simp only [SplitSite.toSite]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := bmin_le (f := fun l => q.y l (!s)) hl
    have h2 := bmin_le (f := fun r => q.x (!s) r) hr
    have : q.y l' s + q.x s r' ≤ q.y l (!s) + q.x (!s) r := by omega
    exact_mod_cast this

/- The choice only depends on the certified states of the neighbours. -/
private theorem chooseSide_congr (tie : TieRule) (b : Word) (K : ℕ) (q : SplitSite)
    {CL CR CL' CR' : Bool → Prop} (hl : ∀ s, CL s ↔ CL' s) (hr : ∀ s, CR s ↔ CR' s) :
    chooseSide tie b K q CL CR = chooseSide tie b K q CL' CR' := by
  rw [show CL = CL' from funext fun s => propext (hl s),
    show CR = CR' from funext fun s => propext (hr s)]

private theorem x_const_of_rightFree {q : SplitSite} (hp : q.p ≠ 0) (h : RightFree q.toSite)
    (s : Bool) : q.x s false = q.x s true := by
  have h1 := h false s false true
  simp only [SplitSite.toSite] at h1
  have hp' : (q.p : ℚ) ≠ 0 := by exact_mod_cast hp
  have h2 := congrArg (· * (q.p : ℚ)) h1
  simp only [div_mul_cancel₀ _ hp'] at h2
  exact_mod_cast add_left_cancel h2

private theorem y_eq_of_leftFree {q : SplitSite} (hp : q.p ≠ 0) (h : RightFree q.toSite.mirror)
    (s : Bool) : q.y false s = q.y true s := by
  have h1 := h false s false true
  simp only [Site.mirror, SplitSite.toSite] at h1
  have hp' : (q.p : ℚ) ≠ 0 := by exact_mod_cast hp
  have h2 := congrArg (· * (q.p : ℚ)) h1
  simp only [div_mul_cancel₀ _ hp'] at h2
  exact_mod_cast add_right_cancel h2

/- **A site that ignores its right neighbour chooses without looking to the right.** -/
private theorem chooseSide_congr_rightFree (tie : TieRule) (b : Word) (K : ℕ) (q : SplitSite)
    (hq : RightFree q.toSite) {CL CR CL' CR' : Bool → Prop} (hl : ∀ s, CL s ↔ CL' s) :
    chooseSide tie b K q CL CR = chooseSide tie b K q CL' CR' := by
  by_cases hp : q.p = 0
  · simp only [chooseSide, hp, ite_true]
  have hx : ∀ s (C C' : Bool → Prop), bmin C (fun r => q.x s r) = bmin C' (fun r => q.x s r) :=
    fun s C C' => by rw [bmin_const (x_const_of_rightFree hp hq s),
      bmin_const (x_const_of_rightFree hp hq s)]
  rw [show CL = CL' from funext fun s => propext (hl s)]
  unfold chooseSide
  rw [hx false CR CR', hx true CR CR']

/- **A site that ignores its left neighbour chooses without looking to the left.** -/
private theorem chooseSide_congr_leftFree (tie : TieRule) (b : Word) (K : ℕ) (q : SplitSite)
    (hq : RightFree q.toSite.mirror) {CL CR CL' CR' : Bool → Prop} (hr : ∀ s, CR s ↔ CR' s) :
    chooseSide tie b K q CL CR = chooseSide tie b K q CL' CR' := by
  by_cases hp : q.p = 0
  · simp only [chooseSide, hp, ite_true]
  have hy : ∀ s (C C' : Bool → Prop), bmin C (fun l => q.y l s) = bmin C' (fun l => q.y l s) :=
    fun s C C' => by rw [bmin_const (y_eq_of_leftFree hp hq s),
      bmin_const (y_eq_of_leftFree hp hq s)]
  rw [show CR = CR' from funext fun s => propext (hr s)]
  unfold chooseSide
  rw [hy false CL CL', hy true CL CL']

/- **The winner state of site `j` of a ladder**, for the thresholds `lam₁`, `lam₂` and the rule
`tie` for ties. -/
noncomputable def winState (lam₁ lam₂ : ℚ) (tie : TieRule) (Λ : Ladder) (j : ℕ) : Bool :=
  chooseSide tie (Λ.b j) (Λ.K j) (Λ.site j) (Certified lam₁ lam₂ (Λ.lefts j))
    (Certified lam₁ lam₂ (Λ.rights j))

/- The winner state of a site that ignores its right neighbour does not depend on the sites to its
right. -/
private theorem winState_congr_rightFree {lam₁ lam₂ : ℚ} (tie : TieRule) {Λ Λ' : Ladder} {j j' : ℕ}
    (hq : RightFree (Λ.site j).toSite) (hb : Λ.b j = Λ'.b j') (hK : Λ.K j = Λ'.K j')
    (hs : Λ.site j = Λ'.site j')
    (hl : ∀ s, Certified lam₁ lam₂ (Λ.lefts j) s ↔ Certified lam₁ lam₂ (Λ'.lefts j') s) :
    winState lam₁ lam₂ tie Λ j = winState lam₁ lam₂ tie Λ' j' := by
  unfold winState
  rw [← hb, ← hK, ← hs]
  exact chooseSide_congr_rightFree tie _ _ _ hq hl

/- The winner state of a site that ignores its left neighbour does not depend on the sites to its
left. -/
private theorem winState_congr_leftFree {lam₁ lam₂ : ℚ} (tie : TieRule) {Λ Λ' : Ladder} {j j' : ℕ}
    (hq : RightFree (Λ.site j).toSite.mirror) (hb : Λ.b j = Λ'.b j') (hK : Λ.K j = Λ'.K j')
    (hs : Λ.site j = Λ'.site j')
    (hr : ∀ s, Certified lam₁ lam₂ (Λ.rights j) s ↔ Certified lam₁ lam₂ (Λ'.rights j') s) :
    winState lam₁ lam₂ tie Λ j = winState lam₁ lam₂ tie Λ' j' := by
  unfold winState
  rw [← hb, ← hK, ← hs]
  exact chooseSide_congr_leftFree tie _ _ _ hq hr

/- **The winner states form a local rule**, for every rule for ties. -/
theorem localRule_winState (lam₁ lam₂ : ℚ) (tie : TieRule) :
    LocalRule lam₁ lam₂ (winState lam₁ lam₂ tie) where
  notLonger Λ j := notLonger_chooseSide tie _ _ _ _ _
  congr Λ Λ' j j' hb hK hs hl hr := by
    unfold winState
    rw [hb, hK, hs]
    exact chooseSide_congr tie _ _ _ hl hr
  congr_rightFree Λ Λ' j j' hq hb hK hs hl := winState_congr_rightFree tie hq hb hK hs hl
  congr_leftFree Λ Λ' j j' hq hb hK hs hr := winState_congr_leftFree tie hq hb hK hs hr

end Ladder

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
