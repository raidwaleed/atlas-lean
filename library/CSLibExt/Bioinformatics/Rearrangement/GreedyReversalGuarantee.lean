/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.SortingByReversals
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
# The greedy breakpoint algorithm for unsigned sorting by reversals

An unsigned permutation `π` of `1, …, n` is framed by `π_0 = 0` and `π_{n+1} = n + 1`. A reversal
`(i, j)` with `1 ≤ i < j ≤ n` reverses the block `π_i … π_j`. A breakpoint is an adjacent pair
`(π_t, π_{t+1})`, `0 ≤ t ≤ n`, whose values do not differ by one; `φ(π)` is the number of
breakpoints. A strip is a maximal run of positions without breakpoints; a strip is decreasing if its
values decrease, where a single element is a decreasing strip unless it is `π_0` or `π_{n+1}`.
`OPT(π)` is the least number of reversals that sort `π`.

The greedy algorithm repeatedly chooses a reversal removing the most breakpoints, resolving ties
among reversals that remove one breakpoint in favour of reversals that leave a decreasing strip
(Fig. 2).

**Theorem 1** (Kececioglu–Sankoff 1995). The greedy algorithm sorts every permutation `π` with
at most `φ(π)` reversals.

**Corollary 1** (Kececioglu–Sankoff 1995). Since a reversal removes at most two breakpoints,
`OPT(π) ≥ φ(π)/2`, so the greedy algorithm uses at most `2 OPT(π)` reversals.

A greedy run is any sequence of reversals in which each reversal is a greedy choice at a
permutation other than the identity; every choice the algorithm may make is covered. Theorem 1
is stated as: every greedy run has at most `φ(π)` reversals, and some greedy run reaches the
identity. Corollary 1 is stated as `greedyRun_length_le_two_mul_udist`, from Theorem 1 and
`ub_le_two_mul_udist`. The `O(n²)` time and `O(n)` space bounds, and the paper's exact
branch-and-bound algorithm, are not stated.

Unsigned permutations, block reversals, the framed breakpoint count `φ` and the reversal distance
are the canonical `UValid`, `revBlock`, `ubreaks` and `udist` of
`CSLibExt.Bioinformatics.Rearrangement.SortingByReversals` (lists over `ℤ`, zero-based positions:
the block `π_i … π_j` is `revBlock π (i - 1) (j - 1)`), where `ubreaks_eq_zero_iff` shows that the
identity is the only unsigned permutation without breakpoints.

Sources: J. Kececioglu and D. Sankoff, "Exact and approximation algorithms for sorting by
reversals, with application to genome rearrangement", Algorithmica 13(1-2):180-210, 1995,
doi:10.1007/BF01188586, Theorem 1 and Corollary 1.

The proof uses the breakpoint count minus one when a decreasing strip exists. A neutral reversal
creates such a strip; the one-breakpoint tie rule preserves the credit when needed; losing it on a
two-breakpoint improvement still decreases the potential.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.GreedyReversal

open Cslib.Bioinformatics.Rearrangement.SortingByReversals

/-- The identity permutation `[1, …, n]`. -/
def identity (n : ℕ) : List ℤ :=
  (List.Icc 1 n).map Int.ofNat

/-- The framed list `[0, π_1, …, π_n, n + 1]`. -/
def framed (n : ℕ) (π : List ℤ) : List ℤ :=
  0 :: π ++ [Int.ofNat (n + 1)]

/-- A reversal of an unsigned permutation of `1, …, n`, in zero-based positions: `i < j < n`, so
the block has at least two elements (a one-element reversal changes nothing). -/
def IsReversal (n : ℕ) (r : ℕ × ℕ) : Prop :=
  r.1 < r.2 ∧ r.2 < n

/-- The number of breakpoints removed by the reversal `r` (negative if it creates more breakpoints
than it removes). -/
def removal (n : ℕ) (π : List ℤ) (r : ℕ × ℕ) : ℤ :=
  (ubreaks n π : ℤ) - ubreaks n (revBlock π r.1 r.2)

/-- `π` has a decreasing strip: some framed position `1 ≤ t ≤ n` is a strip of a single element
(breakpoints on both sides, `isGap = 1`), or has `π_{t+1} + 1 = π_t` (it lies in a decreasing
strip of length at least two). -/
def HasDecreasingStrip (n : ℕ) (π : List ℤ) : Prop :=
  ∃ t, 1 ≤ t ∧ t ≤ n ∧
    ((isGap ((framed n π).getD (t - 1) 0) ((framed n π).getD t 0) = 1 ∧
        isGap ((framed n π).getD t 0) ((framed n π).getD (t + 1) 0) = 1) ∨
      (framed n π).getD (t + 1) 0 + 1 = (framed n π).getD t 0)

/-- `r` is a greedy choice at `π` (Kececioglu–Sankoff, Fig. 2): a reversal removing the most
breakpoints among all reversals, resolving ties among reversals that remove one breakpoint in
favour of reversals that leave a decreasing strip: if `r` removes exactly one breakpoint and some
reversal removing exactly one breakpoint leaves a decreasing strip, then so does `r`. Ties among
reversals removing two (or at most zero) breakpoints are unrestricted. -/
def IsGreedyChoice (n : ℕ) (π : List ℤ) (r : ℕ × ℕ) : Prop :=
  IsReversal n r ∧ (∀ r', IsReversal n r' → removal n π r' ≤ removal n π r) ∧
    (removal n π r = 1 →
      (∃ r', IsReversal n r' ∧ removal n π r' = 1 ∧
        HasDecreasingStrip n (revBlock π r'.1 r'.2)) →
      HasDecreasingStrip n (revBlock π r.1 r.2))

/-- A greedy run from `π`: a sequence of reversals, each a greedy choice at a permutation that is
not the identity. -/
inductive GreedyRun (n : ℕ) : List ℤ → List (ℕ × ℕ) → Prop where
  | nil (π : List ℤ) : GreedyRun n π []
  | cons (π : List ℤ) (r : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
      π ≠ identity n → IsGreedyChoice n π r → GreedyRun n (revBlock π r.1 r.2) rest →
        GreedyRun n π (r :: rest)

/-- The result of applying the reversals `rs` in order to `π`. -/
def applyAll (π : List ℤ) (rs : List (ℕ × ℕ)) : List ℤ :=
  rs.foldl (fun l r => revBlock l r.1 r.2) π

private theorem length_of_valid {n : ℕ} {p : List ℤ} (h : UValid n p) : p.length = n :=
  h.length_eq.trans (target_length n)

private theorem mem_body {n : ℕ} {p : List ℤ} (h : UValid n p) (x : ℤ) :
    x ∈ p ↔ 1 ≤ x ∧ x ≤ (n : ℤ) := by
  rw [h.mem_iff, List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [List.Icc, List.mem_range'_1] at hm
    simp only [Int.ofNat_eq_natCast]
    omega
  · exact fun hx => ⟨x.toNat, by rw [List.Icc, List.mem_range'_1]; omega,
      Int.toNat_of_nonneg (by omega)⟩

private theorem body_nodup {n : ℕ} {p : List ℤ} (h : UValid n p) : p.Nodup :=
  h.nodup_iff.mpr ((Icc_nodup n).map (@Int.ofNat.inj))

private theorem mem_frame {n : ℕ} {p : List ℤ} (h : UValid n p) (x : ℤ) :
    x ∈ framed n p ↔ 0 ≤ x ∧ x ≤ (n : ℤ) + 1 := by
  simp only [framed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_body h,
    Int.ofNat_eq_natCast]
  omega

private theorem nodup_frame {n : ℕ} {p : List ℤ} (h : UValid n p) :
    (framed n p).Nodup := by
  have h₁ := mem_body h
  have h₂ := body_nodup h
  rw [framed, List.nodup_append, List.nodup_cons]
  refine ⟨⟨fun hm => by have := (h₁ 0).mp hm; omega, h₂⟩, by simp, fun x hx y hy => ?_⟩
  rw [List.mem_cons, h₁] at hx
  simp only [List.mem_singleton, Int.ofNat_eq_natCast] at hy
  omega

private def value (n : ℕ) (p : List ℤ) (t : ℕ) : ℤ := (framed n p).getD t 0

private theorem length_frame {n : ℕ} {p : List ℤ} (h : UValid n p) :
    (framed n p).length = n + 2 := by simp [framed, length_of_valid h, Nat.add_assoc]

private theorem getD_get {xs : List ℤ} {i : ℕ} (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem value_inj {n : ℕ} {p : List ℤ} (h : UValid n p) {i j : ℕ}
    (hi : i ≤ n + 1) (hj : j ≤ n + 1) (he : value n p i = value n p j) : i = j := by
  have hi' : i < (framed n p).length := by rw [length_frame h]; omega
  have hj' : j < (framed n p).length := by rw [length_frame h]; omega
  unfold value at he
  rw [getD_get hi', getD_get hj'] at he
  exact (nodup_frame h).eq_of_getElem_eq hi' hj' he

private theorem value_range {n : ℕ} {p : List ℤ} (h : UValid n p) {i : ℕ}
    (hi : i ≤ n + 1) : 0 ≤ value n p i ∧ value n p i ≤ (n : ℤ) + 1 := by
  have hi' : i < (framed n p).length := by rw [length_frame h]; omega
  unfold value
  rw [getD_get hi']
  exact (mem_frame h _).mp (List.getElem_mem hi')

private theorem exists_value {n : ℕ} {p : List ℤ} (h : UValid n p) {z : ℤ}
    (hl : 0 ≤ z) (hr : z ≤ (n : ℤ) + 1) : ∃ i ≤ n + 1, value n p i = z := by
  obtain ⟨i, hi, hz⟩ := List.getElem_of_mem ((mem_frame h z).mpr ⟨hl, hr⟩)
  exact ⟨i, by rw [length_frame h] at hi; omega, (getD_get hi).trans hz⟩

private theorem value_zero (n : ℕ) (p : List ℤ) : value n p 0 = 0 := rfl

private theorem value_last {n : ℕ} {p : List ℤ} (h : UValid n p) :
    value n p (n + 1) = (n : ℤ) + 1 := by
  have hl := length_of_valid h
  unfold value
  simp [framed, hl]

private theorem value_interior {n : ℕ} {p : List ℤ} (h : UValid n p) {i : ℕ}
    (h0 : 0 < i) (hn : i ≤ n) : 1 ≤ value n p i ∧ value n p i ≤ (n : ℤ) := by
  have hv := value_range h (i := i) (by omega)
  have ha : value n p i ≠ 0 := by
    intro hz
    have he := value_inj h (i := i) (j := 0) (by omega) (by omega)
      (hz.trans (value_zero n p).symm)
    omega
  have hb : value n p i ≠ (n : ℤ) + 1 := by
    intro hz
    have he := value_inj h (i := i) (j := n + 1) (by omega) (by omega)
      (hz.trans (value_last h).symm)
    omega
  omega

private theorem gap_zero (x y : ℤ) : isGap x y = 0 ↔ y = x + 1 ∨ x = y + 1 := by
  unfold isGap
  split <;> omega

private theorem gap_one (x y : ℤ) : isGap x y = 1 ↔ y ≠ x + 1 ∧ x ≠ y + 1 := by
  have hh := gap_zero x y
  have hb := isGap_le_one x y
  omega

-- A bad interior vertex has no ascending edge touching it. Endpoints are
-- treated separately: isolated sentinels do not count as decreasing strips.
private def bad (n : ℕ) (p : List ℤ) (t : ℕ) : Prop :=
  0 < t ∧ t ≤ n ∧ value n p t ≠ value n p (t - 1) + 1 ∧
    value n p (t + 1) ≠ value n p t + 1

private theorem desc_forward_bad {n : ℕ} {p : List ℤ} (h : UValid n p) {t : ℕ}
    (ht0 : 0 < t) (htn : t ≤ n)
    (hdec : value n p (t + 1) + 1 = value n p t) : bad n p t := by
  refine ⟨ht0, htn, ?_, by omega⟩
  intro ha
  have e := value_inj h (i := t - 1) (j := t + 1) (by omega) (by omega) (by omega)
  omega

private theorem decreasing_iff_bad {n : ℕ} {p : List ℤ} (h : UValid n p) :
    HasDecreasingStrip n p ↔ ∃ t, bad n p t := by
  constructor
  · rintro ⟨t, ht0, htn, hg | hd⟩
    · exact ⟨t, by omega, htn, (gap_one _ _).mp hg.1 |>.1, (gap_one _ _).mp hg.2 |>.1⟩
    · exact ⟨t, desc_forward_bad h (by omega) htn hd⟩
  · rintro ⟨t, ht0, htn, hp, hn⟩
    by_cases hright : value n p (t + 1) + 1 = value n p t
    · exact ⟨t, by omega, htn, Or.inr hright⟩
    by_cases hleft : value n p t + 1 = value n p (t - 1)
    · have hz : t - 1 ≠ 0 := by
        intro he
        rw [he, value_zero] at hleft
        have hh := value_interior h ht0 htn
        omega
      refine ⟨t - 1, by omega, by omega, Or.inr ?_⟩
      change value n p (t - 1 + 1) + 1 = value n p (t - 1)
      rwa [show t - 1 + 1 = t by omega]
    · exact ⟨t, by omega, htn, Or.inl
        ⟨(gap_one _ _).mpr ⟨hp, fun e => hleft e.symm⟩,
          (gap_one _ _).mpr ⟨hn, fun e => hright e.symm⟩⟩⟩

private theorem valid_reverse {n : ℕ} {p : List ℤ} (h : UValid n p) {i j : ℕ}
    (hr : i < j ∧ j < n) : UValid n (revBlock p i j) :=
  revBlock_valid n p i j h (Nat.le_of_lt hr.1) (by rw [length_of_valid h]; exact hr.2)

-- Frame coordinates are one larger than the zero-based reversal indices.
private theorem value_rev {n : ℕ} {p : List ℤ} (h : UValid n p) {i j : ℕ}
    (hr : i < j ∧ j < n) (k : ℕ) :
    value n (revBlock p i j) k =
      value n p (if i < k ∧ k ≤ j + 1 then i + j + 2 - k else k) := by
  have hl := length_of_valid h
  have e : framed n p = _ := frame_eq n p i j (Nat.le_of_lt hr.1) (by omega)
  have er : framed n (revBlock p i j) = _ := frameR_eq n p i j
  have ha : ([0] ++ p.take i).length = i + 1 := by simp; omega
  have hb : ((p.drop i).take (j + 1 - i)).length = j + 1 - i := by simp; omega
  unfold value
  rw [e, er, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  generalize [0] ++ p.take i = a at ha
  generalize (p.drop i).take (j + 1 - i) = b at hb
  generalize p.drop (j + 1) ++ [Int.ofNat (n + 1)] = c
  congr 1
  split_ifs with hk
  · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega),
      List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
    congr 1
    omega
  · obtain hi | hj : k ≤ i ∨ j + 1 < k := by omega
    · rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega),
        List.getElem?_append_left (by omega)]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
        List.length_append, List.length_append, List.length_reverse]

private theorem value_rev_inside {n : ℕ} {p : List ℤ} (h : UValid n p) {i j k : ℕ}
    (hr : i < j ∧ j < n) (h₁ : i < k) (h₂ : k ≤ j + 1) :
    value n (revBlock p i j) k = value n p (i + j + 2 - k) := by
  rw [value_rev h hr, ite_eq_left ⟨h₁, h₂⟩]

-- In a reversal of an unsigned permutation, each seam keeps its outer value and takes the inner
-- value of the other seam.
private theorem value_seams {n : ℕ} {p : List ℤ} (h : UValid n p) {i j : ℕ}
    (hr : i < j ∧ j < n) :
    value n (revBlock p i j) i = value n p i ∧
      value n (revBlock p i j) (i + 1) = value n p (j + 1) ∧
      value n (revBlock p i j) (j + 1) = value n p (i + 1) ∧
      value n (revBlock p i j) (j + 1 + 1) = value n p (j + 1 + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [value_rev h hr] <;> congr 1 <;> split <;> omega

private def gapAt (n : ℕ) (p : List ℤ) (i : ℕ) : ℕ :=
  isGap (value n p i) (value n p (i + 1))

private theorem gap_bound (n : ℕ) (p : List ℤ) (i : ℕ) : gapAt n p i ≤ 1 :=
  isGap_le_one _ _

-- The internal contribution is the same after reversal. Only its two seams change.
private theorem removal_seams {n : ℕ} {p : List ℤ} (h : UValid n p) {i j : ℕ}
    (hr : i < j ∧ j < n) :
    removal n p (i, j) = (gapAt n p i : ℤ) + gapAt n p (j + 1) -
      gapAt n (revBlock p i j) i - gapAt n (revBlock p i j) (j + 1) := by
  let a := [0] ++ p.take i
  let b := (p.drop i).take (j + 1 - i)
  let c := p.drop (j + 1) ++ [Int.ofNat (n + 1)]
  have hlen := length_of_valid h
  have ha : a.length = i + 1 := by simp [a]; omega
  have hb : b.length = j + 1 - i := by simp [b]; omega
  have ha0 : a ≠ [] := by simp [a]
  have hb0 : b ≠ [] := mid_nonempty p i j (Nat.le_of_lt hr.1) (by omega)
  have hc0 : c ≠ [] := by simp [c]
  have hbr : b.reverse ≠ [] := by simpa using hb0
  have ep : framed n p = (a ++ b) ++ c := frame_eq _ _ _ _ (Nat.le_of_lt hr.1) (by omega)
  have eq' : framed n (revBlock p i j) = (a ++ b.reverse) ++ c := frameR_eq _ _ _ _
  have e1 : value n p i = a.getLast ha0 := by
    unfold value
    simp [ep, List.getLast_eq_getElem, List.getElem?_append, ha]
  have e2 : value n p (i + 1) = b.head hb0 := by
    unfold value
    simp [ep, List.head_eq_getElem, List.getElem?_append, ha, hb,
      show 0 < j + 1 - i by omega]
  have e3 : value n p (j + 1) = b.getLast hb0 := by
    unfold value
    simp [ep, List.getLast_eq_getElem, List.getElem?_append, ha, hb,
      show ¬ j < i by omega, show j - i < j + 1 - i by omega, show j + 1 - i - 1 = j - i by omega]
  have e4 : value n p (j + 2) = c.head hc0 := by
    unfold value
    simp [ep, List.head_eq_getElem, List.getElem?_append, ha, hb,
      show ¬ j + 2 < i + 1 by omega, List.getElem?_eq_getElem (List.length_pos_iff.mpr hc0)]
  obtain ⟨f1, f2, f3, f4⟩ := value_seams h hr
  have hq := gapCount_concat_eq a b.reverse c ha0 hbr hc0
  rw [gapCount_reverse, List.head_reverse hbr, List.getLast_reverse hbr] at hq
  change (gapCount (framed n p) : ℤ) - gapCount (framed n (revBlock p i j)) = _
  rw [ep, eq', gapCount_concat_eq a b c ha0 hb0 hc0, hq]
  simp only [gapAt, f1, f2, f3, f4, e1, e2, e3, e4]
  omega

private theorem no_desc_edge {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hn : ¬ HasDecreasingStrip n p) {i : ℕ} (hi : i ≤ n) :
    value n p i ≠ value n p (i + 1) + 1 := by
  intro he
  have h0 : i ≠ 0 := by
    rintro rfl
    have h1 := (value_range h (i := 0 + 1) (by omega)).1
    rw [value_zero] at he
    omega
  exact hn ⟨i, by omega, hi, Or.inr he.symm⟩

private theorem gap_zero_ascending {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hn : ¬ HasDecreasingStrip n p) {i : ℕ} (hi : i ≤ n) (hg : gapAt n p i = 0) :
    value n p (i + 1) = value n p i + 1 :=
  ((gap_zero _ _).mp hg).resolve_right (no_desc_edge h hn hi)

private theorem interior_ascending {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hn : ¬ HasDecreasingStrip n p) {k : ℕ} (h0 : 0 < k) (hk : k ≤ n) :
    value n p k = value n p (k - 1) + 1 ∨ value n p (k + 1) = value n p k + 1 := by
  by_contra! hc
  exact hn ((decreasing_iff_bad h).mpr ⟨k, h0, hk, hc⟩)

private theorem flip_ascending {n : ℕ} {p : List ℤ} (h : UValid n p) {i j k : ℕ}
    (hr : i < j ∧ j < n) (h₁ : i < k) (h₂ : k ≤ j)
    (ha : value n p (k + 1) = value n p k + 1) :
    HasDecreasingStrip n (revBlock p i j) := by
  refine ⟨i + j + 1 - k, by omega, by omega, Or.inr ?_⟩
  change value n (revBlock p i j) (i + j + 1 - k + 1) + 1 = value n (revBlock p i j) (i + j + 1 - k)
  rw [value_rev_inside h hr (by omega) (by omega), value_rev_inside h hr (by omega) (by omega),
    show i + j + 2 - (i + j + 1 - k + 1) = k by omega,
    show i + j + 2 - (i + j + 1 - k) = k + 1 by omega, ha]

private theorem neutral_makes_decreasing {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hn : ¬ HasDecreasingStrip n p) {i j : ℕ} (hr : i < j ∧ j < n)
    (hzero : removal n p (i, j) = 0) : HasDecreasingStrip n (revBlock p i j) := by
  by_contra has
  have oldL : value n p (i + 1) = value n p i + 1 :=
    (interior_ascending h hn (k := i + 1) (by omega) (by omega)).resolve_right
    fun he => has (flip_ascending h hr (by omega) (by omega) he)
  have oldR := (interior_ascending h hn (k := j + 1) (by omega) (by omega)).resolve_left
    fun he => has (flip_ascending h hr (by omega) (by omega) he)
  have hs := removal_seams h hr
  have g₁ : gapAt n p i = 0 := (gap_zero _ _).mpr (Or.inl oldL)
  have g₂ : gapAt n p (j + 1) = 0 := (gap_zero _ _).mpr (Or.inl oldR)
  have newL := gap_zero_ascending (valid_reverse h hr) has (i := i) (by omega) (by omega)
  rw [(value_seams h hr).1, (value_seams h hr).2.1] at newL
  have he := value_inj h (i := i + 1) (j := j + 1) (by omega) (by omega) (oldL.trans newL.symm)
  omega

-- A reversal cut through two gaps that leaves no decreasing strip must
-- have reversed exactly the old bad vertices, provided any seam outside
-- the block that stops being a gap was already incident to a good vertex.
private theorem bad_interval {n : ℕ} {p : List ℤ} (h : UValid n p) {i j : ℕ}
    (hr : i < j ∧ j < n) (hn : ¬ HasDecreasingStrip n (revBlock p i j))
    (g₁ : gapAt n p i = 1) (g₂ : gapAt n p (j + 1) = 1)
    (left : ¬ bad n p i ∨ gapAt n (revBlock p i j) i = 1)
    (right : ¬ bad n p (j + 2) ∨ gapAt n (revBlock p i j) (j + 1) = 1) (k : ℕ) :
    bad n p k ↔ i < k ∧ k ≤ j + 1 := by
  have out (t : ℕ) : ¬ bad n (revBlock p i j) t :=
    fun ht => hn ((decreasing_iff_bad (valid_reverse h hr)).mpr ⟨t, ht⟩)
  constructor
  · intro hk
    by_contra hout
    have hv : value n (revBlock p i j) k = value n p k := by
      rw [value_rev h hr, ite_eq_right hout]
    refine out k ⟨hk.1, hk.2.1, ?_, ?_⟩
    · by_cases he : k = j + 2
      · subst he
        exact ((gap_one _ _).mp (right.resolve_left (not_not.mpr hk))).1
      · rw [hv, value_rev h hr, ite_eq_right (by omega)]
        exact hk.2.2.1
    · by_cases he : k = i
      · subst he
        exact ((gap_one _ _).mp (left.resolve_left (not_not.mpr hk))).1
      · rw [hv, value_rev h hr, ite_eq_right (by omega)]
        exact hk.2.2.2
  · rintro ⟨hi, hj⟩
    refine ⟨by omega, by omega, fun he => ?_, fun he => ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      obtain rfl | hx := eq_or_ne m i
      · exact ((gap_one _ _).mp g₁).1 he
      · exact hn (flip_ascending h hr (by omega) (by omega) he)
    · obtain rfl | hx := eq_or_ne k (j + 1)
      · exact ((gap_one _ _).mp g₂).1 he
      · exact hn (flip_ascending h hr hi (by omega) he)

private theorem desc_backward_bad {n : ℕ} {p : List ℤ} (h : UValid n p) {t : ℕ}
    (ht0 : 0 < t) (htn : t ≤ n)
    (hd : value n p t + 1 = value n p (t - 1)) : bad n p t := by
  refine ⟨ht0, htn, by omega, ?_⟩
  intro ha
  have e := value_inj h (i := t - 1) (j := t + 1) (by omega) (by omega) (by omega)
  omega

private theorem bad_positions {n : ℕ} {p : List ℤ} (h : UValid n p) (hb : ∃ t, bad n p t) :
    ∃ s : Finset ℕ, s.Nonempty ∧ ∀ t, t ∈ s ↔ bad n p t := by
  classical
  let s := (Finset.range (p.length + 1)).filter (bad n p)
  have mem (t : ℕ) : t ∈ s ↔ bad n p t := by
    rw [Finset.mem_filter, Finset.mem_range, length_of_valid h, Nat.lt_succ_iff]
    exact and_iff_right_of_imp fun ht => ht.2.1
  obtain ⟨t, ht⟩ := hb
  exact ⟨s, ⟨t, (mem t).mpr ht⟩, mem⟩

private theorem bad_min {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hb : ∃ t, bad n p t) :
    ∃ t, bad n p t ∧ ∀ s, bad n p s → value n p t ≤ value n p s := by
  obtain ⟨s, hs, mem⟩ := bad_positions h hb
  simpa only [mem] using s.exists_min_image (value n p) hs

private theorem bad_max {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hb : ∃ t, bad n p t) :
    ∃ t, bad n p t ∧ ∀ s, bad n p s → value n p s ≤ value n p t := by
  obtain ⟨s, hs, mem⟩ := bad_positions h hb
  simpa only [mem] using s.exists_max_image (value n p) hs

-- The least value in a decreasing strip and its predecessor each meet a
-- gap on their right. The predecessor does not lie in a decreasing strip.
private theorem min_right_gaps {n : ℕ} {p : List ℤ} (h : UValid n p) {t : ℕ}
    (ht : bad n p t) (hm : ∀ u, bad n p u → value n p t ≤ value n p u) :
    ∃ s ≤ n, ¬ bad n p s ∧ value n p s + 1 = value n p t ∧
      gapAt n p s = 1 ∧ gapAt n p t = 1 := by
  obtain ⟨vt, vt'⟩ := value_interior h ht.1 ht.2.1
  obtain ⟨s, hs, he⟩ := exists_value h (z := value n p t - 1) (by omega) (by omega)
  have hsn : s ≠ n + 1 := by
    rintro rfl
    rw [value_last h] at he
    omega
  have ns : ¬ bad n p s := fun hu => by have := hm s hu; omega
  have htn := ht.2.1
  refine ⟨s, by omega, ns, by omega, (gap_one _ _).mpr ⟨fun asc => ?_, fun dec => ?_⟩,
    (gap_one _ _).mpr ⟨ht.2.2.2, fun dec => ?_⟩⟩
  · obtain rfl := value_inj h (i := s + 1) (j := t) (by omega) (by omega) (by omega)
    exact ht.2.2.1 asc
  · have h0 : s ≠ 0 := by
      rintro rfl
      have h1 := (value_range h (i := 0 + 1) (by omega)).1
      rw [value_zero] at dec
      omega
    exact ns (desc_forward_bad h (by omega) (by omega) dec.symm)
  · have hn : t ≠ n := by
      rintro rfl
      rw [value_last h] at dec
      omega
    have hh := hm (t + 1) (desc_backward_bad h (by omega) (by omega) dec.symm)
    omega

-- The corresponding right-to-left statement for the largest bad value.
private theorem max_left_gaps {n : ℕ} {p : List ℤ} (h : UValid n p) {t : ℕ}
    (ht : bad n p t) (hm : ∀ u, bad n p u → value n p u ≤ value n p t) :
    ∃ s, 0 < s ∧ s ≤ n + 1 ∧ ¬ bad n p s ∧ value n p t + 1 = value n p s ∧
      gapAt n p (s - 1) = 1 ∧ gapAt n p (t - 1) = 1 := by
  obtain ⟨vt, vt'⟩ := value_interior h ht.1 ht.2.1
  obtain ⟨t, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by have := ht.1; omega⟩
  obtain ⟨s, hs, he⟩ := exists_value h (z := value n p (t + 1) + 1) (by omega) (by omega)
  obtain ⟨s, rfl⟩ : ∃ r, s = r + 1 := Nat.exists_eq_add_one_of_ne_zero fun h0 => by
    rw [h0, value_zero] at he
    omega
  have ns : ¬ bad n p (s + 1) := fun hu => by have := hm _ hu; omega
  have htn := ht.2.1
  refine ⟨s + 1, by omega, hs, ns, he.symm, (gap_one _ _).mpr ⟨fun asc => ?_, fun dec => ?_⟩,
    (gap_one _ _).mpr ⟨ht.2.2.1, fun dec => ?_⟩⟩
  · obtain rfl := value_inj h (i := s) (j := t + 1) (by omega) (by omega)
      (by change value n p (s + 1) = value n p s + 1 at asc; omega)
    exact ht.2.2.2 asc
  · change value n p s = value n p (s + 1) + 1 at dec
    have hn : s ≠ n := by
      rintro rfl
      have hv := (value_range h (i := s) (by omega)).2
      rw [value_last h] at dec
      omega
    exact ns (desc_backward_bad h (by omega) (by omega) dec.symm)
  · change value n p t = value n p (t + 1) + 1 at dec
    have h0 : t ≠ 0 := by
      rintro rfl
      rw [value_zero] at dec
      omega
    have hh := hm t (desc_forward_bad h (by omega) (by omega) dec.symm)
    omega

private def helpful (n : ℕ) (p : List ℤ) (i j : ℕ) : Prop :=
  2 ≤ removal n p (i, j) ∨
    removal n p (i, j) = 1 ∧ HasDecreasingStrip n (revBlock p i j)

-- Let `p` be an unsigned permutation with a gap after each of the positions `s, t ≤ n`. Suppose
-- that `s` is not bad and `t` holds the next value after that at `s` (`d = 0`), or that `t + 1` is
-- not bad and holds the next value after that at `s + 1` (`d = 1`). Then some reversal is helpful,
-- or its block holds exactly the bad positions and its left seam has gap `d` afterwards.
private theorem consecutive_join {n : ℕ} {p : List ℤ} (h : UValid n p) {s t d : ℕ}
    (hs : s ≤ n) (ht : t ≤ n) (gs : gapAt n p s = 1) (gt : gapAt n p t = 1)
    (join : ¬ bad n p s ∧ value n p s + 1 = value n p t ∧ d = 0 ∨
      ¬ bad n p (t + 1) ∧ value n p (s + 1) + 1 = value n p (t + 1) ∧ d = 1) :
    ∃ i j, (i < j ∧ j < n) ∧ (helpful n p i j ∨
      (∀ k, bad n p k ↔ i < k ∧ k ≤ j + 1) ∧ gapAt n (revBlock p i j) i = d) := by
  have gs' := (gap_one _ _).mp gs
  have gt' := (gap_one _ _).mp gt
  have sep : s ≠ t ∧ s + 1 ≠ t ∧ t + 1 ≠ s := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> omega
  obtain ⟨i, j, hr, order⟩ : ∃ i j, (i < j ∧ j < n) ∧ (i = s ∧ j + 1 = t ∨ i = t ∧ j + 1 = s) := by
    rcases Nat.lt_or_gt_of_ne sep.1 with hh | hh
    · exact ⟨s, t - 1, by omega⟩
    · exact ⟨t, s - 1, by omega⟩
  have g₁ : gapAt n p i = 1 := by rcases order with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have g₂ : gapAt n p (j + 1) = 1 := by rcases order with ⟨_, he⟩ | ⟨_, he⟩ <;> rwa [he]
  have score := removal_seams h hr
  have b₁ := gap_bound n (revBlock p i j) i
  have b₂ := gap_bound n (revBlock p i j) (j + 1)
  have seam : (value n (revBlock p i j) (i + 1) = value n (revBlock p i j) i + 1 → ¬ bad n p i) ∧
        gapAt n (revBlock p i j) i = 0 ∧ d = 0 ∨
      (value n (revBlock p i j) (j + 1 + 1) = value n (revBlock p i j) (j + 1) + 1 →
          ¬ bad n p (j + 1 + 1)) ∧ gapAt n (revBlock p i j) (j + 1) = 0 ∧ d = 1 := by
    simp only [gapAt, gap_zero, value_seams h hr]
    rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases join with ⟨good, _, rfl⟩ | ⟨good, _, rfl⟩
    · exact Or.inl ⟨fun _ => good, by omega, rfl⟩
    · exact Or.inr ⟨fun _ => good, by omega, rfl⟩
    · exact Or.inl ⟨by omega, by omega, rfl⟩
    · exact Or.inr ⟨by omega, by omega, rfl⟩
  refine ⟨i, j, hr, ?_⟩
  by_cases two : 2 ≤ removal n p (i, j)
  · exact Or.inl (Or.inl two)
  by_cases hd : HasDecreasingStrip n (revBlock p i j)
  · exact Or.inl (Or.inr ⟨by omega, hd⟩)
  have asc (k : ℕ) := gap_zero_ascending (valid_reverse h hr) hd (i := k)
  exact Or.inr ⟨bad_interval h hr hd g₁ g₂
    (seam.imp (fun hh => hh.1 (asc i (by omega) hh.2.1)) fun _ => by omega)
    (seam.symm.imp (fun hh => hh.1 (asc (j + 1) (by omega) hh.2.1)) fun _ => by omega), by omega⟩

private theorem useful_if_decreasing {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hd : HasDecreasingStrip n p) : ∃ i j, (i < j ∧ j < n) ∧ helpful n p i j := by
  have he := (decreasing_iff_bad h).mp hd
  obtain ⟨t, ht, hm⟩ := bad_min h he
  obtain ⟨s, hs, good, hc, ga, gb⟩ := min_right_gaps h ht hm
  obtain ⟨i, j, hr, hh | ⟨il, gl⟩⟩ := consecutive_join h hs ht.2.1 ga gb (Or.inl ⟨good, hc, rfl⟩)
  · exact ⟨i, j, hr, hh⟩
  obtain ⟨t', ht', hm'⟩ := bad_max h he
  obtain ⟨s', hp', hs', good', hc', ga', gb'⟩ := max_left_gaps h ht' hm'
  have es := Nat.sub_add_cancel hp'
  have et := Nat.sub_add_cancel ht'.1
  have hn := ht'.2.1
  obtain ⟨i', j', hr', hh | ⟨ir, gr⟩⟩ := consecutive_join h (s := t' - 1) (t := s' - 1)
    (by omega) (by omega) gb' ga' (Or.inr ⟨by rwa [es], by rwa [es, et], rfl⟩)
  · exact ⟨i', j', hr', hh⟩
  have hI : i = i' := by
    have l := (ir (i + 1)).mp ((il (i + 1)).mpr ⟨by omega, by omega⟩)
    have r := (il (i'+1)).mp ((ir (i'+1)).mpr ⟨by omega, by omega⟩)
    omega
  have hJ : j = j' := by
    have l := (ir (j + 1)).mp ((il (j + 1)).mpr ⟨by omega, by omega⟩)
    have r := (il (j'+1)).mp ((ir (j'+1)).mpr ⟨by omega, by omega⟩)
    omega
  rw [← hI, ← hJ, gl] at gr
  omega

private theorem value_succ {n k : ℕ} {p : List ℤ} (hk : k < p.length) :
    value n p (k + 1) = p[k] := by
  unfold value
  simp [framed, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

private theorem identity_value (n k : ℕ) (hk : k ≤ n + 1) : value n (identity n) k = (k : ℤ) := by
  have h : UValid n (identity n) := List.Perm.refl _
  have hl := length_of_valid h
  rcases k with _ | k
  · rfl
  obtain hk' | rfl : k < n ∨ k = n := by omega
  · rw [value_succ (by omega)]
    refine (List.getElem_map Int.ofNat).trans ?_
    simp [List.Icc]
    omega
  · rw [value_last h]
    simp

private theorem nonnegative_if_no_decreasing {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hid : p ≠ identity n) (hn : ¬ HasDecreasingStrip n p) :
    ∃ i j, (i < j ∧ j < n) ∧ 0 ≤ removal n p (i, j) := by
  have hl := length_of_valid h
  -- `a + 1` is the first position whose value differs from that of the identity. The reversal cuts
  -- before it and before the position `s + 1` that holds the value `a + 1`; both cuts are gaps.
  obtain ⟨a, ha, hpre, hne⟩ : ∃ a ≤ n, (∀ k ≤ a, value n p k = k) ∧ value n p (a + 1) ≠ a + 1 := by
    by_contra! hc
    have hv (k : ℕ) (hk : k ≤ n + 1) : value n p k = k := by
      induction k using Nat.strongRecOn with
      | ind k ih =>
        rcases k with _ | k
        · rfl
        · exact_mod_cast hc k (by omega) fun m hm => ih m (by omega) (by omega)
    refine hid (List.ext_getElem ?_ fun k h₁ h₂ => ?_)
    · rw [hl, length_of_valid (List.Perm.refl _ : UValid n (identity n))]
    · rw [← value_succ (n := n) h₁, ← value_succ (n := n) h₂, hv _ (by omega),
        identity_value n _ (by omega)]
  have ga : gapAt n p a = 1 :=
    (gap_one _ _).mpr ⟨by rw [hpre a le_rfl]; exact hne, no_desc_edge h hn ha⟩
  obtain ⟨t, ht, hvt⟩ := exists_value h (z := a + 1) (by omega) (by omega)
  have hat : a < t := by
    by_contra hta
    have := hpre t (by omega)
    omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hsa : s ≠ a := by
    rintro rfl
    exact hne hvt
  have gs : gapAt n p s = 1 := (gap_one _ _).mpr ⟨fun hs => hsa (value_inj h (by omega) (by omega)
    (by rw [hpre a le_rfl]; omega)), no_desc_edge h hn (by omega)⟩
  have hsa' : s ≠ a + 1 := by
    rintro rfl
    exact hn ⟨a + 1, by omega, by omega, Or.inl ⟨ga, gs⟩⟩
  have hr : a < s - 1 ∧ s - 1 < n := by omega
  have hs := removal_seams h hr
  rw [show s - 1 + 1 = s by omega, ga, gs] at hs
  have hb₁ := gap_bound n (revBlock p a (s - 1)) a
  have hb₂ := gap_bound n (revBlock p a (s - 1)) s
  exact ⟨a, s - 1, hr, by omega⟩

private theorem no_decreasing_identity (n : ℕ) : ¬ HasDecreasingStrip n (identity n) := by
  rintro ⟨t, ht, hn, hgap | hd⟩
  · refine ((gap_one _ _).mp hgap.2).1 ?_
    change value n (identity n) (t + 1) = value n (identity n) t + 1
    rw [identity_value n t (by omega), identity_value n (t + 1) (by omega)]
    omega
  · change value n (identity n) (t + 1) + 1 = value n (identity n) t at hd
    rw [identity_value n (t + 1) (by omega), identity_value n t (by omega)] at hd
    omega

private theorem positive_of_decreasing {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hd : HasDecreasingStrip n p) : 0 < ubreaks n p := by
  refine Nat.pos_of_ne_zero fun e => no_decreasing_identity n ?_
  rwa [(ubreaks_eq_zero_iff h).mp e] at hd

private theorem exists_greedy {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hn : p ≠ identity n) : ∃ r, IsGreedyChoice n p r := by
  classical
  let R := (Finset.range n ×ˢ Finset.range n).filter (IsReversal n)
  have mem (r : ℕ × ℕ) : r ∈ R ↔ IsReversal n r := by
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact and_iff_right_of_imp fun hr => ⟨hr.1.trans hr.2, hr.2⟩
  have hR : R.Nonempty := by
    by_cases hd : HasDecreasingStrip n p
    · obtain ⟨i, j, hr, _⟩ := useful_if_decreasing h hd
      exact ⟨(i, j), (mem _).mpr hr⟩
    · obtain ⟨i, j, hr, _⟩ := nonnegative_if_no_decreasing h hn hd
      exact ⟨(i, j), (mem _).mpr hr⟩
  obtain ⟨r, hr, hmax⟩ := R.exists_max_image (removal n p) hR
  simp only [mem] at hr hmax
  by_cases ht : ∃ s, IsReversal n s ∧ removal n p s = removal n p r ∧
      HasDecreasingStrip n (revBlock p s.1 s.2)
  · obtain ⟨s, hs, he, hd⟩ := ht
    rw [← he] at hmax
    exact ⟨s, hs, hmax, fun _ _ => hd⟩
  refine ⟨r, hr, hmax, fun he hex => (ht ?_).elim⟩
  rwa [he]

-- Charge a neutral reversal to the decreasing strip it creates. A
-- one-breakpoint improvement cannot discard that credit while an equally
-- good choice preserves it, and an improvement of two pays for losing it.
private noncomputable def potential (n : ℕ) (p : List ℤ) : ℕ := by
  classical
  exact if HasDecreasingStrip n p then ubreaks n p - 1 else ubreaks n p

private theorem potential_le (n : ℕ) (p : List ℤ) : potential n p ≤ ubreaks n p := by
  simp only [potential]
  split_ifs <;> omega

private theorem greedy_decreases {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hid : p ≠ identity n) {i j : ℕ} (hg : IsGreedyChoice n p (i, j)) :
    potential n (revBlock p i j) < potential n p := by
  have hr : i < j ∧ j < n := hg.1
  have score : removal n p (i, j) = (ubreaks n p : ℤ) - ubreaks n (revBlock p i j) := rfl
  have hpos := positive_of_decreasing (valid_reverse h hr)
  simp only [potential]
  by_cases hp : HasDecreasingStrip n p
  · obtain ⟨u, v, hu, hh⟩ := useful_if_decreasing h hp
    have hmax := hg.2.1 (u, v) hu
    rw [ite_eq_left hp]
    split_ifs with hdec
    · have := hpos hdec
      rcases hh with hh | hh <;> omega
    · rcases hh with hh | ⟨hh, hd⟩
      · omega
      · have := mt (hg.2.2 · ⟨(u, v), hu, hh, hd⟩) hdec
        omega
  · obtain ⟨u, v, hu, hh⟩ := nonnegative_if_no_decreasing h hid hp
    have hmax := hg.2.1 (u, v) hu
    rw [ite_eq_right hp]
    split_ifs with hdec
    · have := hpos hdec
      omega
    · have := mt (neutral_makes_decreasing h hp hr) hdec
      omega

private theorem greedyRun_bound {n : ℕ} {p : List ℤ} {rs : List (ℕ × ℕ)}
    (hr : GreedyRun n p rs) (hp : UValid n p) : rs.length ≤ potential n p := by
  induction hr with
  | nil p => exact Nat.zero_le _
  | cons p r rs hn hg _ ih =>
    obtain ⟨i, j⟩ := r
    have hd := greedy_decreases hp hn hg
    have len : rs.length ≤ potential n (revBlock p i j) :=
      ih (valid_reverse (i := i) (j := j) hp hg.1)
    change rs.length + 1 ≤ potential n p
    omega

private theorem greedyRun_sorts (n : ℕ) (p : List ℤ) (h : UValid n p) :
    ∃ rs, GreedyRun n p rs ∧ applyAll p rs = identity n := by
  suffices steps : ∀ a (p : List ℤ), potential n p = a → UValid n p →
      ∃ rs, GreedyRun n p rs ∧ applyAll p rs = identity n from
    steps (potential n p) p rfl h
  intro a
  refine Nat.strongRecOn a ?_
  intro m ih p hm hp
  by_cases hs : p = identity n
  · exact ⟨[], GreedyRun.nil _, hs⟩
  obtain ⟨⟨i, j⟩, hg⟩ := exists_greedy hp hs
  have hd := greedy_decreases hp hs hg
  obtain ⟨rs, hr, he⟩ := ih (potential n (revBlock p i j)) (by omega) _ rfl
    (valid_reverse hp hg.1)
  exact ⟨(i, j)::rs, GreedyRun.cons _ _ _ hs hg hr, he⟩

/-- **The greedy algorithm sorts within `φ(π)` reversals** (Kececioglu–Sankoff 1995,
Theorem 1). For every unsigned permutation `π` of `1, …, n` (`UValid n π`), every greedy run
from `π` has at most `ubreaks n π` reversals, and some greedy run from `π` ends at the
identity.

Source: J. Kececioglu and D. Sankoff, Algorithmica 13 (1995) 180-210, Theorem 1.

Source: J. Kececioglu and D. Sankoff, author's copy of the same paper (revised 19 February 1993),
Theorem 1, p. 8, <https://www.cs.arizona.edu/~kece/Research/papers/KS95.ps>. -/
theorem greedyRun_length_le_and_sorts (n : ℕ) {π : List ℤ} (hπ : UValid n π) :
    (∀ rs, GreedyRun n π rs → rs.length ≤ ubreaks n π) ∧
      ∃ rs, GreedyRun n π rs ∧ applyAll π rs = identity n :=
  ⟨fun _ hr => Nat.le_trans (greedyRun_bound hr hπ) (potential_le n π), greedyRun_sorts n π hπ⟩

/-- **Greedy sorting uses at most twice the reversal distance** (Kececioglu–Sankoff 1995,
Corollary 1). Every greedy run from an unsigned permutation of `1, …, n` has at most twice its
unsigned reversal distance many reversals. This includes unfinished prefixes of greedy sorting
runs.

Source: J. Kececioglu and D. Sankoff, "Exact and approximation algorithms for sorting by
reversals, with application to genome rearrangement", Algorithmica 13 (1995), 180–210,
Corollary 1, doi:10.1007/BF01188586. -/
theorem greedyRun_length_le_two_mul_udist (n : ℕ) (π : List ℤ) (hπ : UValid n π)
    (rs : List (ℕ × ℕ)) (hrs : GreedyRun n π rs) : rs.length ≤ 2 * udist n π hπ :=
  Nat.le_trans ((greedyRun_length_le_and_sorts n hπ).1 rs hrs) (ub_le_two_mul_udist hπ)

end Cslib.Bioinformatics.Rearrangement.GreedyReversal
