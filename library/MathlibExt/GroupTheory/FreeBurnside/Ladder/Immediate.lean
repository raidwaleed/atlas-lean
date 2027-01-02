/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Ladder.WinnerForm
public import MathlibExt.GroupTheory.FreeBurnside.Ladder.Certified
import Mathlib.Tactic

/-!
# IH 4 for the winner form

A canonical word of rank `r - 1` without long fractional powers of rank `r` is its own winner form:
each of its sites is shorter than the other side, whatever the neighbours do (IH 4 of Atkarskaya,
Rips and Tent, arXiv:2303.15997v5).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r K₀ : ℕ}

namespace Ladder

/- The value `bmin C f` is taken at a state. -/
theorem exists_eq_bmin (C : Bool → Prop) (f : Bool → ℕ) : ∃ l, bmin C f = f l := by
  unfold bmin
  split_ifs
  · rcases le_total (f false) (f true) with h | h
    · exact ⟨false, min_eq_left h⟩
    · exact ⟨true, min_eq_right h⟩
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

private theorem lt_add_of_abs_sub_lt {a b c : ℕ} (h : |(a : ℚ) - b| < c) : a < b + c := by
  have := (abs_sub_lt_iff.mp h).1
  have : (a : ℚ) < b + c := by linarith
  exact_mod_cast this

private theorem lt_add_of_abs_sum {a b K p t : ℕ} (h : |(a : ℚ) + b - K * p| < t * p) :
    K * p < a + b + t * p := by
  have := (abs_sub_lt_iff.mp h).2
  have : ((K * p : ℕ) : ℚ) < ((a + b + t * p : ℕ) : ℚ) := by push_cast; linarith
  exact_mod_cast this

/- **A short site wins in its present state**: if the present occurrence of a site has measure at
most `n / 2 - 5 τ - 2`, its present side is shorter than the other one for all states of the
neighbours. -/
theorem chooseSide_eq_false_of_short (tie : TieRule) {b : Word} {K : ℕ} {q : SplitSite}
    (hq : q.Bounds n τ K) (hK : K ≤ n) (CL CR : Bool → Prop)
    (hshort : 2 * (q.y false false + q.x false false) + (10 * τ + 4) * q.p ≤ n * q.p) :
    chooseSide tie b K q CL CR = false := by
  have hp : 0 < q.p := by exact_mod_cast hq.pos
  have hτ2 : ∀ x : ℕ, ((2 * (τ : ℚ) + 1) * x : ℚ) = (((2 * τ + 1) * x : ℕ) : ℚ) := by
    intro x; push_cast; ring
  -- the bounds as natural numbers
  have hrc : ∀ s r, q.x s r < q.x s false + (2 * τ + 1) * q.p := by
    intro s r
    cases r
    · have : 0 < (2 * τ + 1) * q.p := Nat.mul_pos (by omega) hp
      omega
    · have h := hq.right_change s
      rw [abs_sub_comm, hτ2] at h
      exact lt_add_of_abs_sub_lt h
  have hlc : ∀ l s, q.y l s < q.y false s + (2 * τ + 1) * q.p := by
    intro l s
    cases l
    · have : 0 < (2 * τ + 1) * q.p := Nat.mul_pos (by omega) hp
      omega
    · have h := hq.left_change s
      rw [abs_sub_comm, hτ2] at h
      exact lt_add_of_abs_sub_lt h
  have hrs : ∀ r, K * q.p < q.x false r + q.x true r + τ * q.p := fun r =>
    lt_add_of_abs_sum (hq.right_sum r)
  have hls : ∀ l, (n - K) * q.p < q.y l false + q.y l true + τ * q.p := by
    intro l
    have h := hq.left_sum l
    rw [show ((n : ℚ) - K) = ((n - K : ℕ) : ℚ) by rw [Nat.cast_sub hK]] at h
    exact lt_add_of_abs_sum h
  have hnK : (n - K) * q.p + K * q.p = n * q.p := by
    rw [← add_mul, Nat.sub_add_cancel hK]
  obtain ⟨l₁, hl₁⟩ := exists_eq_bmin CL (fun l => q.y l false)
  obtain ⟨r₁, hr₁⟩ := exists_eq_bmin CR (fun r => q.x false r)
  obtain ⟨l₂, hl₂⟩ := exists_eq_bmin CL (fun l => q.y l true)
  obtain ⟨r₂, hr₂⟩ := exists_eq_bmin CR (fun r => q.x true r)
  have e1 := hlc l₁ false
  have e2 := hrc false r₁
  have e3 := hlc l₂ false
  have e4 := hrc false r₂
  have e5 := hls l₂
  have e6 := hrs r₂
  have g1 : (2 * τ + 1) * q.p = 2 * (τ * q.p) + q.p := by ring
  have g2 : (10 * τ + 4) * q.p = 10 * (τ * q.p) + 4 * q.p := by ring
  rw [g1] at e1 e2 e3 e4
  rw [g2] at hshort
  unfold chooseSide
  rw [ite_eq_right (by omega), ite_eq_left (by rw [hl₁, hr₁, hl₂, hr₂]; omega)]

/- The bounds of the chain lemmas do not depend on the orientation. -/
private theorem SiteOK.mirror {ε b : ℚ} {q : Site} (h : SiteOK ε b q) : SiteOK ε b q.mirror :=
  ⟨fun l l' s r => h.right r s l l', fun l s r r' => h.left r r' s l, fun l r => h.sum r l⟩

/- There is no site behind the last one. -/
theorem rights_last (Λ : Ladder) : Λ.rights Λ.t = [] := by simp [rights]

/- There is no site before the first one. -/
theorem lefts_one (Λ : Ladder) : Λ.lefts 1 = [] := by simp [lefts]

private theorem certified_nil {lam₁ lam₂ : ℚ} (s : Bool) : Certified lam₁ lam₂ [] s :=
    ⟨false, trivial⟩

/- **A site of the winner word has measure at most `n / 2 + 3 τ + 1`**: in the word of a good
ladder with every site in its winner state, the neighbours of each site are in certified states, so
the winner side is short. -/
theorem Good.winState_measure {Λ : Ladder} (G : Λ.Good D n r) {lam₁ lam₂ : ℚ}
    (thr : ThresholdOK (2 * τ + 1) (n + 2 * τ) lam₁ lam₂) (tie : TieRule) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ Λ.t) :
    (Λ.site j).toSite (winState lam₁ lam₂ tie Λ (j - 1)) (winState lam₁ lam₂ tie Λ j)
      (winState lam₁ lam₂ tie Λ (j + 1)) ≤ ((n : ℚ) + 2 * τ) / 2 + (2 * τ + 1) := by
  set st := winState lam₁ lam₂ tie Λ
  have hτ : (0 : ℚ) ≤ τ := by positivity
  have hok : ∀ i, 1 ≤ i → i ≤ Λ.t → SiteOK (2 * τ + 1) (n + 2 * τ) (Λ.site i).toSite :=
    fun i h1 h2 => (G.bounds i h1 h2).siteOK hτ
  have hrs : ∀ k, ∀ q ∈ Λ.rights k, SiteOK (2 * τ + 1) (n + 2 * τ) q := by
    intro k q hq
    simp only [rights, List.mem_map, List.mem_range'] at hq
    obtain ⟨i, ⟨m, hm, rfl⟩, rfl⟩ := hq
    exact hok _ (by omega) (by omega)
  have hls : ∀ k, k ≤ Λ.t + 1 → ∀ q ∈ Λ.lefts k, SiteOK (2 * τ + 1) (n + 2 * τ) q := by
    intro k hk q hq
    simp only [lefts, List.mem_reverse, List.mem_map, List.mem_range'] at hq
    obtain ⟨i, ⟨m, hm, rfl⟩, rfl⟩ := hq
    exact SiteOK.mirror (hok _ (by omega) (by omega))
  have hNL : ∀ i, NotLonger lam₁ lam₂ (Λ.lefts i) (Λ.site i).toSite (Λ.rights i) (st i) :=
    fun i => (localRule_winState lam₁ lam₂ tie).notLonger Λ i
  -- the right neighbour is certified
  have hr : Certified lam₁ lam₂ (Λ.rights j) (st (j + 1)) := by
    rcases Nat.lt_or_ge j Λ.t with hjt | hjt
    · rw [rights_cons hjt]
      exact certified_of_notLonger thr (hok _ (by omega) hjt) (hls _ (by omega)) (hrs _)
        (hNL (j + 1))
    · obtain rfl : j = Λ.t := by omega
      rw [rights_last]; exact certified_nil _
  -- the left neighbour is certified
  have hl : Certified lam₁ lam₂ (Λ.lefts j) (st (j - 1)) := by
    rcases Nat.lt_or_ge 1 j with hj2 | hj2
    · have e := lefts_cons (Λ := Λ) (k := j - 1) (by omega)
      rw [Nat.sub_add_cancel hj1] at e
      rw [e]
      exact certified_of_notLonger thr (SiteOK.mirror (hok _ (by omega) (by omega))) (hrs _)
        (hls _ (by omega))
        ((notLonger_mirror _ _ _ _).mpr (hNL (j - 1)))
    · obtain rfl : j = 1 := by omega
      rw [lefts_one]; exact certified_nil _
  exact measure_le_of_notLonger (hok j hj1 hj) (hNL j) hl hr

end Ladder

open Ladder

/- **IH 4 for the winner form**, from a ladder with the local cut rule: a word whose fractional
powers of rank `r` have measure at most `n / 2 - 5 τ - 2` is its own winner form. -/
theorem Ladder.IsCut.winForm_immediate {Λ : Ladder} {A : Word} (C : Λ.IsCut D n r K₀ A)
    (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n) (hKn : K₀ ≤ n) {lam₁ lam₂ : ℚ}
    (tie : TieRule) (hbd : D.Bounded r ((n : ℚ) / 2 - 5 * τ - 2) A) :
    D.winForm n r K₀ lam₁ lam₂ tie A = A := by
  have hR := H.roots r (by omega) le_rfl
  rw [winForm_eq H hr hn tie C, ← C.word]
  refine C.good.toValid.word_congr fun j hj1 hj => ?_
  have hb := C.good.bounds j hj1 hj
  have hbR := C.good.root j hj1 hj
  obtain ⟨L, u, R, hAu, -, hlen, ⟨k, hk⟩, -⟩ := C.good.site_occ H hr hn present hj1 hj
  have hu := hbd _ (hR.rotate _ (sideRoot_mem hR hbR false) k) u ⟨L, R, by rw [← hAu, C.word]⟩ hk
  rw [List.length_rotate] at hu
  refine chooseSide_eq_false_of_short tie hb (by rw [C.K_eq j hj1 hj]; exact hKn) _ _ ?_
  have hp : (Λ.site j).p = (Λ.b j).length := rfl
  have h2 : (2 * ((u.length : ℕ) : ℚ) + (10 * τ + 4) * (Λ.b j).length : ℚ) ≤
      n * (Λ.b j).length := by
    have h3 := mul_le_mul_of_nonneg_left hu (show (0 : ℚ) ≤ 2 by norm_num)
    simp only [sideRoot, Bool.false_eq_true, ↓reduceIte] at h3
    nlinarith
  have h4 : 2 * u.length + (10 * τ + 4) * (Λ.b j).length ≤ n * (Λ.b j).length := by
    exact_mod_cast h2
  rw [hp, ← hlen]
  exact h4

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
