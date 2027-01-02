/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.InfiniteWord.ThueMorseOverlapFree
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-!
# Chains of neighbours

The combinatorics behind the choice of winner sides of Atkarskaya, Rips and Tent
(arXiv:2303.15997v5, Section 5), without words. A long fractional power in a word is a site with two
sides, called states here, and turning a site changes the measures of the sides of its two
neighbours a little. A side of a site is available if some available side of the next site makes it
short enough, where three thresholds alternate along the differences of the Thue–Morse sequence.
This replaces the certification sequences of the source. Since these differences form a square-free
sequence, the available sides never depend on `2 p + 1` consecutive sites of a sequence with period
`p`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

open MetaMathlibExt (thueMorse thueMorse_overlap_free)

/- A site: the measure of its side `s` when its left and right neighbours are in the states `l` and
`r`. -/
abbrev Site := Bool → Bool → Bool → ℚ

/- **The differences of the Thue–Morse sequence are square-free**: no block of `p` letters is
followed by itself. -/
theorem thueMorse_diff_square_free (s p : ℕ) (hp : 0 < p) :
    ¬ ∀ i < p, (thueMorse (s + i) = thueMorse (s + i + 1) ↔
        thueMorse (s + p + i) = thueMorse (s + p + i + 1)) ∧
      (thueMorse (s + i) ≠ thueMorse (s + i + 1) →
        thueMorse (s + i) = thueMorse (s + p + i)) := by
  intro h
  by_cases h0 : thueMorse s = thueMorse (s + p)
  · refine thueMorse_overlap_free s p hp fun i hi => ?_
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      have h1 := (h i (by omega)).1
      have h2 := ih (by omega)
      rw [show s + (i + 1) = s + i + 1 by omega, show s + p + (i + 1) = s + p + i + 1 by omega]
      cases e1 : thueMorse (s + i) <;> cases e2 : thueMorse (s + i + 1) <;>
        cases e3 : thueMorse (s + p + i) <;> cases e4 : thueMorse (s + p + i + 1) <;> simp_all
  · -- the two blocks are opposite, so the sequence is constant
    have h1 : ∀ i ≤ p, thueMorse (s + i) = thueMorse s ∧
        thueMorse (s + p + i) = thueMorse (s + p) := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        obtain ⟨h2, h3⟩ := ih (by omega)
        obtain ⟨h4, h5⟩ := h i (by omega)
        rw [show s + (i + 1) = s + i + 1 by omega, show s + p + (i + 1) = s + p + i + 1 by omega]
        have h6 : thueMorse (s + i) = thueMorse (s + i + 1) := by
          by_contra hc
          exact h0 (by rw [← h2, ← h3]; exact h5 hc)
        exact ⟨h6.symm.trans h2, (h4.mp h6).symm.trans h3⟩
    exact h0 (h1 p le_rfl).1.symm

/- The threshold at distance `j`: `lam₁`, `lam₂` or their mean, along the differences of the
Thue–Morse sequence. -/
def threshold (lam₁ lam₂ : ℚ) (j : ℕ) : ℚ :=
  if thueMorse j = thueMorse (j + 1) then (lam₁ + lam₂) / 2
  else if thueMorse j then lam₁ else lam₂

/- The side `s` of the first site of a list is available at distance `j` when the site before it is
in the state `l`: it is short enough together with some available side of the next site. -/
def Avail (lam₁ lam₂ : ℚ) : List Site → ℕ → Bool → Bool → Prop
  | [], _, _, _ => True
  | q :: qs, j, l, s => ∃ s', Avail lam₁ lam₂ qs (j + 1) s s' ∧ q l s s' ≤ threshold lam₁ lam₂ j

/- What is used about the measures of the sides of a site: a neighbour changes them by less than
`ε`, and two sides of a site have measures of sum less than `b` for the same neighbours. -/
structure SiteOK (ε b : ℚ) (q : Site) : Prop where
  left : ∀ l l' s r, q l s r < q l' s r + ε
  right : ∀ l s r r', q l s r < q l s r' + ε
  sum : ∀ l r, q l false r + q l true r < b

/- The inequalities between the thresholds that the chain lemmas use. -/
structure ThresholdOK (ε b lam₁ lam₂ : ℚ) : Prop where
  pos : 0 ≤ ε
  gap : lam₂ + 2 * ε ≤ lam₁
  low : b + 4 * ε ≤ 2 * lam₂

variable {ε b lam₁ lam₂ : ℚ}

/- Each threshold is at least `lam₂`. -/
theorem ThresholdOK.le_threshold (h : ThresholdOK ε b lam₁ lam₂) (j : ℕ) :
    lam₂ ≤ threshold lam₁ lam₂ j := by
  have := h.pos
  have := h.gap
  unfold threshold
  split_ifs <;> linarith

/- Each threshold is at most `lam₁`. -/
theorem ThresholdOK.threshold_le (h : ThresholdOK ε b lam₁ lam₂) (j : ℕ) :
    threshold lam₁ lam₂ j ≤ lam₁ := by
  have := h.pos
  have := h.gap
  unfold threshold
  split_ifs <;> linarith

/- If one side of a site is long for some neighbours, then the other side is short for all
neighbours. -/
private theorem SiteOK.short_of_long {q : Site} (hq : SiteOK ε b q) (h : ThresholdOK ε b lam₁ lam₂)
    {l s r : _} (hl : lam₂ < q l s r + ε) (l' r' : Bool) : q l' (!s) r' < lam₂ - ε := by
  have h1 := hq.sum l r
  have h2 := hq.left l' l (!s) r'
  have h3 := hq.right l (!s) r' r
  have h4 := h.low
  cases s <;> simp only [Bool.not_false, Bool.not_true] at * <;> linarith

/- **Some side is always available.** -/
theorem exists_avail (h : ThresholdOK ε b lam₁ lam₂) : ∀ (qs : List Site),
    (∀ q ∈ qs, SiteOK ε b q) → ∀ j l, ∃ s, Avail lam₁ lam₂ qs j l s := by
  intro qs
  induction qs with
  | nil => intro _ _ _; exact ⟨false, trivial⟩
  | cons q qs ih =>
    intro hq j l
    have hq0 := hq q (by simp)
    have hqs : ∀ q ∈ qs, SiteOK ε b q := fun q' hq' => hq q' (by simp [hq'])
    have key : ∃ s, ∀ r, q l s r ≤ lam₂ := by
      by_contra hcon
      push Not at hcon
      obtain ⟨r, hr⟩ := hcon false
      obtain ⟨r', hr'⟩ := hcon true
      have h1 := hq0.short_of_long h (l := l) (s := false) (r := r)
        (by have := h.pos; linarith) l r'
      have := h.pos
      simp only [Bool.not_false] at h1
      linarith
    obtain ⟨s, hs⟩ := key
    obtain ⟨s', hs'⟩ := ih hqs (j + 1) s
    exact ⟨s, s', hs', (hs s').trans (h.le_threshold j)⟩

/- The side `s` of a site is critical at distance `j`: whether it is short enough depends on the
next site. -/
def Critical (lam₁ lam₂ : ℚ) (q : Site) (j : ℕ) (l s : Bool) : Prop :=
  ∃ r, q l s r ≤ threshold lam₁ lam₂ j ∧ threshold lam₁ lam₂ j < q l s (!r)

/- If the availability of a side depends on what follows a list of sites, then a chain of critical
sides runs through the whole list. -/
theorem exists_chain (h : ThresholdOK ε b lam₁ lam₂) : ∀ (qs : List Site) {ps ps' : List Site},
    (∀ q ∈ qs ++ ps', SiteOK ε b q) → ∀ {j : ℕ} {l s : Bool},
    Avail lam₁ lam₂ (qs ++ ps) j l s → ¬ Avail lam₁ lam₂ (qs ++ ps') j l s →
    ∃ f : ℕ → Bool, f 0 = l ∧ f 1 = s ∧ ∀ i (hi : i < qs.length),
      Critical lam₁ lam₂ qs[i] (j + i) (f i) (f (i + 1)) := by
  intro qs
  induction qs with
  | nil =>
    intro _ _ _ _ l s _ _
    exact ⟨fun i => if i = 0 then l else s, by simp, by simp, fun i hi => absurd hi (by simp)⟩
  | cons q qs ih =>
    intro ps ps' hps' j l s h1 h2
    obtain ⟨s₁, hs₁, hq₁⟩ := h1
    have hns₁ : ¬ Avail lam₁ lam₂ (qs ++ ps') (j + 1) s s₁ := fun hc => h2 ⟨s₁, hc, hq₁⟩
    have hps'' : ∀ q' ∈ qs ++ ps', SiteOK ε b q' := fun q' hq' => hps' q' (by simp [hq'])
    obtain ⟨s₂, hs₂⟩ := exists_avail h (qs ++ ps') hps'' (j + 1) s
    have hs₂₁ : s₂ = !s₁ := by
      cases s₁ <;> cases s₂ <;> simp_all
    have hcrit : Critical lam₁ lam₂ q j l s :=
      ⟨s₁, hq₁, by
        rw [← hs₂₁]
        by_contra hc
        exact h2 ⟨s₂, hs₂, not_lt.mp hc⟩⟩
    obtain ⟨f, hf0, hf1, hf⟩ := ih hps'' hs₁ hns₁
    refine ⟨fun i => if i = 0 then l else f (i - 1), by simp, by simp [hf0], ?_⟩
    rintro (_ | i) hi
    · simpa [hf0] using hcrit
    · have := hf i (by simpa using hi)
      simpa [show j + (i + 1) = j + 1 + i by omega] using this

/- A site is critical for at most one of its sides. -/
private theorem Critical.state_eq {q : Site} (hq : SiteOK ε b q) (h : ThresholdOK ε b lam₁ lam₂)
    {j j' : ℕ} {l l' s s' : Bool} (hc : Critical lam₁ lam₂ q j l s)
    (hc' : Critical lam₁ lam₂ q j' l' s') : s = s' := by
  obtain ⟨r, -, h1⟩ := hc
  obtain ⟨r', -, h2⟩ := hc'
  have h3 := h.le_threshold j
  have h4 := h.le_threshold j'
  have h0 := h.pos
  by_contra hne
  have hs' : s' = !s := by cases s <;> cases s' <;> simp_all
  subst hs'
  have := hq.short_of_long h (l := l) (s := s) (r := !r) (by linarith) l' (!r')
  linarith

/- Different thresholds differ by at least `ε`. -/
private theorem ThresholdOK.threshold_gap (h : ThresholdOK ε b lam₁ lam₂) {j j' : ℕ}
    (hlt : threshold lam₁ lam₂ j < threshold lam₁ lam₂ j') :
    threshold lam₁ lam₂ j + ε ≤ threshold lam₁ lam₂ j' := by
  have := h.pos
  have := h.gap
  unfold threshold at hlt ⊢
  split_ifs at hlt ⊢ <;> linarith

/- A side is critical for at most one of the thresholds. -/
theorem Critical.threshold_eq {q : Site} (hq : SiteOK ε b q) (h : ThresholdOK ε b lam₁ lam₂)
    {j j' : ℕ} {l s : Bool} (hc : Critical lam₁ lam₂ q j l s)
    (hc' : Critical lam₁ lam₂ q j' l s) : threshold lam₁ lam₂ j = threshold lam₁ lam₂ j' := by
  obtain ⟨r, h1, h2⟩ := hc
  obtain ⟨r', h1', h2'⟩ := hc'
  have h3 := hq.right l s (!r) r'
  have h4 := hq.right l s (!r') r
  rcases lt_trichotomy (threshold lam₁ lam₂ j) (threshold lam₁ lam₂ j') with h5 | h5 | h5
  · have := h.threshold_gap h5; linarith
  · exact h5
  · have := h.threshold_gap h5; linarith

/- Equal thresholds come from equal differences of the Thue–Morse sequence. -/
theorem ThresholdOK.thueMorse_of_threshold_eq (h : ThresholdOK ε b lam₁ lam₂) (hε : 0 < ε)
    {j j' : ℕ} (heq : threshold lam₁ lam₂ j = threshold lam₁ lam₂ j') :
    (thueMorse j = thueMorse (j + 1) ↔ thueMorse j' = thueMorse (j' + 1)) ∧
      (thueMorse j ≠ thueMorse (j + 1) → thueMorse j = thueMorse j') := by
  have := h.gap
  unfold threshold at heq
  cases e1 : thueMorse j <;> cases e2 : thueMorse (j + 1) <;> cases e3 : thueMorse j' <;>
    cases e4 : thueMorse (j' + 1) <;> simp [e1, e2, e3, e4] at heq ⊢ <;> linarith

/- **No chain runs through `2 p + 1` consecutive sites of a sequence with period `p`.** -/
private theorem not_chain_of_periodic (h : ThresholdOK ε b lam₁ lam₂) {qs : List Site}
    (hqs : ∀ q ∈ qs, SiteOK ε b q) {c p N : ℕ} (hp : 0 < p) (hN : 2 * p + 1 ≤ N)
    (hc : c + N ≤ qs.length) (hper : ∀ i, c ≤ i → i + p < c + N → qs[i]? = qs[i + p]?) {j : ℕ}
    {f : ℕ → Bool} (hf : ∀ i (hi : i < qs.length),
      Critical lam₁ lam₂ qs[i] (j + i) (f i) (f (i + 1))) : False := by
  have hget : ∀ i (h1 : c ≤ i) (h2 : i + p < c + N),
      qs[i]'(by omega) = qs[i + p]'(by omega) := by
    intro i h1 h2
    have := hper i h1 h2
    rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.some_inj] at this
  have hOK : ∀ i (hi : i < qs.length), SiteOK ε b qs[i] := fun i hi => hqs _ (List.getElem_mem hi)
  -- the states are periodic
  have hstate : ∀ i, c ≤ i → i + p < c + N → f (i + 1) = f (i + p + 1) := by
    intro i h1 h2
    have c1 := hf i (by omega)
    have c2 := hf (i + p) (by omega)
    rw [← hget i h1 h2] at c2
    exact c1.state_eq (hOK i (by omega)) h c2
  -- so the thresholds are periodic
  have hε : 0 < ε := by
    have := (hOK c (by omega)).right false false false false
    linarith
  refine thueMorse_diff_square_free (j + c + 1) p hp fun i hi => ?_
  have c1 := hf (c + 1 + i) (by omega)
  have c2 := hf (c + 1 + i + p) (by omega)
  rw [← hget (c + 1 + i) (by omega) (by omega)] at c2
  have e1 : f (c + 1 + i) = f (c + 1 + i + p) := by
    have := hstate (c + i) (by omega) (by omega)
    rwa [show c + i + 1 = c + 1 + i by omega, show c + i + p + 1 = c + 1 + i + p by omega] at this
  have e2 := hstate (c + 1 + i) (by omega) (by omega)
  rw [← e1, ← e2] at c2
  have := h.thueMorse_of_threshold_eq hε (c1.threshold_eq (hOK _ (by omega)) h c2)
  rwa [show j + (c + 1 + i) = j + c + 1 + i by omega,
    show j + (c + 1 + i + p) = j + c + 1 + p + i by omega] at this

/- **Locality.** The available sides do not depend on what follows a list of sites with a periodic
block of `2 p + 1` sites. -/
theorem avail_append_iff (h : ThresholdOK ε b lam₁ lam₂) {qs ps ps' : List Site}
    (hps : ∀ q ∈ qs ++ ps, SiteOK ε b q) (hps' : ∀ q ∈ qs ++ ps', SiteOK ε b q) {c p N : ℕ}
    (hp : 0 < p) (hN : 2 * p + 1 ≤ N) (hc : c + N ≤ qs.length)
    (hper : ∀ i, c ≤ i → i + p < c + N → qs[i]? = qs[i + p]?) (j : ℕ) (l s : Bool) :
    Avail lam₁ lam₂ (qs ++ ps) j l s ↔ Avail lam₁ lam₂ (qs ++ ps') j l s := by
  have hqs : ∀ q ∈ qs, SiteOK ε b q := fun q hq => hps q (by simp [hq])
  constructor
  · intro h1
    by_contra h2
    obtain ⟨f, -, -, hf⟩ := exists_chain h qs hps' h1 h2
    exact not_chain_of_periodic h hqs hp hN hc hper hf
  · intro h1
    by_contra h2
    obtain ⟨f, -, -, hf⟩ := exists_chain h qs hps h1 h2
    exact not_chain_of_periodic h hqs hp hN hc hper hf

/- The certified sides of the first site of a list: those that are available at distance `1` for
some state of the site before it. -/
def Certified (lam₁ lam₂ : ℚ) (qs : List Site) (s : Bool) : Prop :=
  ∃ l, Avail lam₁ lam₂ qs 1 l s

/- A list of sites within the bounds has a certified side. -/
theorem exists_certified (h : ThresholdOK ε b lam₁ lam₂) {qs : List Site}
    (hqs : ∀ q ∈ qs, SiteOK ε b q) : ∃ s, Certified lam₁ lam₂ qs s :=
  (exists_avail h qs hqs 1 false).imp fun _ hs => ⟨false, hs⟩

/- The side `s` of the site `q` is not longer than the other one, when the neighbours run through
their certified sides. The sites of `ls` are to the left of `q`, the nearest one first and with the
roles of left and right exchanged. -/
def NotLonger (lam₁ lam₂ : ℚ) (ls : List Site) (q : Site) (rs : List Site) (s : Bool) : Prop :=
  ∀ l r, Certified lam₁ lam₂ ls l → Certified lam₁ lam₂ rs r →
    ∃ l' r', Certified lam₁ lam₂ ls l' ∧ Certified lam₁ lam₂ rs r' ∧ q l' s r' ≤ q l (!s) r

/- **A side that is not longer is certified** (Lemma 5.17 of the source): if the side `s` of the
site `q` is not certified for the site before it, then it is longer than the other side. -/
theorem certified_of_notLonger (h : ThresholdOK ε b lam₁ lam₂) {ls rs : List Site} {q : Site}
    (hq : SiteOK ε b q) (hls : ∀ q ∈ ls, SiteOK ε b q) (hrs : ∀ q ∈ rs, SiteOK ε b q) {s : Bool}
    (hs : NotLonger lam₁ lam₂ ls q rs s) : Certified lam₁ lam₂ (q :: rs) s := by
  by_contra hcon
  obtain ⟨r₀, hr₀⟩ := exists_avail h rs hrs 2 s
  have hlong : lam₂ < q false s r₀ := by
    by_contra hc
    exact hcon ⟨false, r₀, hr₀, (not_lt.mp hc).trans (h.le_threshold 1)⟩
  have hlong' : ∀ l r, lam₂ - ε < q l s r := by
    intro l r
    have h1 : lam₂ < q l s r₀ := by
      by_contra hc
      exact hcon ⟨l, r₀, hr₀, (not_lt.mp hc).trans (h.le_threshold 1)⟩
    have := hq.right l s r₀ r
    linarith
  obtain ⟨l, hl⟩ := exists_certified h hls
  obtain ⟨r, hr⟩ := exists_certified h hrs
  obtain ⟨l', r', -, -, h1⟩ := hs l r hl hr
  have h2 := hlong' l' r'
  have h3 := hq.short_of_long h (l := false) (s := s) (r := r₀) (by have := h.pos; linarith) l r
  linarith

/- **A side that is not longer is short** (Lemma 5.19 of the source): its measure is at most
`b / 2 + ε` whenever its neighbours have certified sides. -/
theorem measure_le_of_notLonger {ls rs : List Site} {q : Site} (hq : SiteOK ε b q) {s : Bool}
    (hs : NotLonger lam₁ lam₂ ls q rs s) {l r : Bool} (hl : Certified lam₁ lam₂ ls l)
    (hr : Certified lam₁ lam₂ rs r) : q l s r ≤ b / 2 + ε := by
  obtain ⟨l', r', -, -, h1⟩ := hs l r hl hr
  have h2 := hq.left l l' s r
  have h3 := hq.right l' s r r'
  have h4 := hq.sum l r
  cases s <;> simp only [Bool.not_false, Bool.not_true] at h1 <;> linarith

/- **A critical side is the longer one**: if a site is critical for its side `s`, for some
neighbour before it and some distance, then `s` is longer than the other side. -/
theorem Critical.not_notLonger (h : ThresholdOK ε b lam₁ lam₂) {ls rs : List Site} {q : Site}
    (hq : SiteOK ε b q) (hls : ∀ q ∈ ls, SiteOK ε b q) (hrs : ∀ q ∈ rs, SiteOK ε b q) {j : ℕ}
    {l₀ s : Bool} (hc : Critical lam₁ lam₂ q j l₀ s) : ¬ NotLonger lam₁ lam₂ ls q rs s := by
  intro hs
  obtain ⟨r₀, -, h1⟩ := hc
  have h2 := h.le_threshold j
  obtain ⟨l, hl⟩ := exists_certified h hls
  obtain ⟨r, hr⟩ := exists_certified h hrs
  obtain ⟨l', r', -, -, h3⟩ := hs l r hl hr
  have h4 := hq.left l₀ l' s (!r₀)
  have h5 := hq.right l' s (!r₀) r'
  have h6 := hq.left l₀ l s (!r₀)
  have h7 := hq.right l s (!r₀) r
  have h8 := hq.sum l r
  have h9 := h.low
  cases s <;> simp only [Bool.not_false, Bool.not_true] at * <;> linarith

/- A site that ignores its right neighbour. -/
def RightFree (q : Site) : Prop := ∀ l s r r', q l s r = q l s r'

/- The site with the roles of its left and right neighbour exchanged. -/
def Site.mirror (q : Site) : Site := fun l s r => q r s l

/- Two lists of sites with the same available sides have the same ones behind any list `qs`. -/
private theorem avail_append_congr {X X' : List Site}
    (h : ∀ e l s, Avail lam₁ lam₂ X e l s ↔ Avail lam₁ lam₂ X' e l s) :
    ∀ (qs : List Site) (e : ℕ) (l s : Bool),
      Avail lam₁ lam₂ (qs ++ X) e l s ↔ Avail lam₁ lam₂ (qs ++ X') e l s
  | [], e, l, s => h e l s
  | _ :: qs, e, _, s =>
    exists_congr fun s' => and_congr (avail_append_congr h qs (e + 1) s s') Iff.rfl

/- Two lists of sites with the same available sides have the same certified sides behind any
list `qs`. -/
theorem certified_append_congr {X X' : List Site}
    (h : ∀ e l s, Avail lam₁ lam₂ X e l s ↔ Avail lam₁ lam₂ X' e l s) (qs : List Site) (s : Bool) :
    Certified lam₁ lam₂ (qs ++ X) s ↔ Certified lam₁ lam₂ (qs ++ X') s :=
  exists_congr fun l => avail_append_congr h qs 1 l s

/- A site that ignores its right neighbour has the same available sides before all lists. -/
private theorem avail_cons_congr (h : ThresholdOK ε b lam₁ lam₂) {q : Site} (hq : RightFree q)
    {ps ps' : List Site} (hps : ∀ q ∈ ps, SiteOK ε b q) (hps' : ∀ q ∈ ps', SiteOK ε b q)
    (j : ℕ) (l s : Bool) :
    Avail lam₁ lam₂ (q :: ps) j l s ↔ Avail lam₁ lam₂ (q :: ps') j l s := by
  constructor
  · rintro ⟨r, -, h2⟩
    obtain ⟨r', hr'⟩ := exists_avail h ps' hps' (j + 1) s
    exact ⟨r', hr', (hq l s r' r).le.trans h2⟩
  · rintro ⟨r, -, h2⟩
    obtain ⟨r', hr'⟩ := exists_avail h ps hps (j + 1) s
    exact ⟨r', hr', (hq l s r' r).le.trans h2⟩

/- What lies behind a site that ignores its right neighbour does not matter for the
certified side. -/
theorem certified_cut (h : ThresholdOK ε b lam₁ lam₂) {q : Site} (hq : RightFree q)
    (qs : List Site) {ps ps' : List Site} (hps : ∀ q ∈ ps, SiteOK ε b q)
    (hps' : ∀ q ∈ ps', SiteOK ε b q) (s : Bool) :
    Certified lam₁ lam₂ (qs ++ q :: ps) s ↔ Certified lam₁ lam₂ (qs ++ q :: ps') s :=
  certified_append_congr (avail_cons_congr h hq hps hps') qs s

/- Exchanging left and right does not change which side of a site is not longer. -/
theorem notLonger_mirror (ls rs : List Site) (q : Site) (s : Bool) :
    NotLonger lam₁ lam₂ rs q.mirror ls s ↔ NotLonger lam₁ lam₂ ls q rs s := by
  unfold NotLonger Site.mirror
  constructor
  · intro h l r hl hr
    obtain ⟨r', l', h1, h2, h3⟩ := h r l hr hl
    exact ⟨l', r', h2, h1, h3⟩
  · intro h l r hl hr
    obtain ⟨r', l', h1, h2, h3⟩ := h r l hr hl
    exact ⟨l', r', h2, h1, h3⟩

/- The measures of a site in split form: `y l s` letters of the side `s` lie to the left of a cut
and `x s r` letters to the right of it, and `p` is the length of the root. -/
structure SplitSite where
  y : Bool → Bool → ℕ
  x : Bool → Bool → ℕ
  p : ℕ

/- The site of measures in split form. -/
def SplitSite.toSite (q : SplitSite) : Site := fun l s r => ((q.y l s : ℚ) + q.x s r) / q.p

/- The bounds on measures in split form, for `K` periods to the right of the cut and `n - K`
periods to the left of it. -/
structure SplitSite.Bounds (q : SplitSite) (n : ℕ) (t K : ℚ) : Prop where
  pos : 0 < q.p
  right_sum : ∀ r, |(q.x false r : ℚ) + q.x true r - K * q.p| < t * q.p
  left_sum : ∀ l, |(q.y l false : ℚ) + q.y l true - (n - K) * q.p| < t * q.p
  right_change : ∀ s, |(q.x s false : ℚ) - q.x s true| < (2 * t + 1) * q.p
  left_change : ∀ s, |(q.y false s : ℚ) - q.y true s| < (2 * t + 1) * q.p

/- A split site within the bounds satisfies the bounds of the chain lemmas. -/
theorem SplitSite.Bounds.siteOK {q : SplitSite} {n : ℕ} {t K : ℚ} (h : q.Bounds n t K)
    (ht : 0 ≤ t) : SiteOK (2 * t + 1) (n + 2 * t) q.toSite := by
  have hp : (0 : ℚ) < q.p := by exact_mod_cast h.pos
  have hx : ∀ s r r', (q.x s r : ℚ) < q.x s r' + (2 * t + 1) * q.p := by
    intro s r r'
    have h1 := abs_lt.mp (h.right_change s)
    have h2 : 0 < (2 * t + 1) * (q.p : ℚ) := by positivity
    cases r <;> cases r' <;> linarith [h1.1, h1.2]
  have hy : ∀ l l' s, (q.y l s : ℚ) < q.y l' s + (2 * t + 1) * q.p := by
    intro l l' s
    have h1 := abs_lt.mp (h.left_change s)
    have h2 : 0 < (2 * t + 1) * (q.p : ℚ) := by positivity
    cases l <;> cases l' <;> linarith [h1.1, h1.2]
  refine ⟨fun l l' s r => ?_, fun l s r r' => ?_, fun l r => ?_⟩
  · have := hy l l' s
    rw [SplitSite.toSite, SplitSite.toSite, div_add' _ _ _ hp.ne', div_lt_div_iff_of_pos_right hp]
    linarith
  · have := hx s r r'
    rw [SplitSite.toSite, SplitSite.toSite, div_add' _ _ _ hp.ne', div_lt_div_iff_of_pos_right hp]
    linarith
  · have h1 := (abs_lt.mp (h.right_sum r)).2
    have h2 := (abs_lt.mp (h.left_sum l)).2
    rw [SplitSite.toSite, SplitSite.toSite, ← add_div, div_lt_iff₀ hp]
    linarith

/- Constants that satisfy the conditions for `n ≥ 42 τ + 22`, that is `n ≥ 652` for `τ = 15`. -/
theorem thresholdOK_of_le {n : ℕ} {t : ℚ} (ht : 0 ≤ t) (hn : 42 * t + 22 ≤ n) :
    ThresholdOK (2 * t + 1) (n + 2 * t) (n - (12 * t + 7)) ((n : ℚ) / 2 + 5 * t + 2) :=
  ⟨by linarith, by linarith, by linarith⟩

end MathlibExt.GroupTheory.FreeBurnside.Internal
