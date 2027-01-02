/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Logic.Basic
public import Mathlib.Data.Nat.Find

/-!
# Sorting by reversals: breakpoints and the `b ≤ 2d` bound

Unsigned and signed permutations of `1..n` (as lists over `Int`), reversal
distance, and the classical breakpoint lower bound, following the genome
rearrangement chapter of Shamir–Peer, *Algorithms for Molecular Biology*,
Lecture 11 (§11.2 unsigned, signed setting thereafter).

A *breakpoint* is an adjacent pair in the framed list (sentinels `0` and
`n + 1`) that is not consecutive: absolute difference different from `1` in
the unsigned model (`ubreaks`), directed successor test `next - prev ≠ 1`
in the signed model (`sbreaks`). A signed reversal reverses a block and
negates its entries, so singleton reversals flip one sign. The doubling map
sends `+x` to `(2x - 1, 2x)` and `-x` to `(2x, 2x - 1)`; for valid signed
permutations the directed count equals the unsigned count of the doubled
permutation (`sbreaks_eq_ubreaks_dbl_of_valid`; the unrestricted form is
false, see `sbreaks_eq_ubreaks_dbl_counterex`).

## Main results

* `ubreaks_revBlock_le`, `ubreaks_le_revBlock`: one unsigned reversal changes
  the breakpoint count by at most two, in either direction.
* `sortable`, `ssortable`: every valid permutation sorts by reversals, so the
  distances `udist` and `sdist` are genuine minima.
* `ub_le_two_mul_udist`, `sb_le_two_mul_sdist`: `b(π) ≤ 2 * d(π)`
  (Lecture 11, Theorem 11.2 and its signed analogue).
* `ubreaks_eq_zero_iff`, `sbreaks_eq_zero_iff` (derived): the identity is the
  unique valid permutation with breakpoint count zero.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.SortingByReversals

/-- Reverse the 0-based inclusive block `i..j` of a list. Meaningful for `i <= j < pi.length`.
Outside that range the truncated subtraction `j + 1 - i` is `0` when `j < i`, and the result is
`pi.take i ++ pi.drop (j + 1)`: `pi` itself when `i = j + 1`, with repeated entries when
`j + 1 < min i pi.length`. For `i ≤ j` and `pi.length ≤ j` the suffix from `i` is reversed. -/
def revBlock (pi : List Int) (i j : Nat) : List Int :=
  pi.take i ++ (pi.drop i |>.take (j + 1 - i)).reverse ++ pi.drop (j + 1)

/-- Count the adjacent pairs of a list whose absolute difference is not `1` (`0` for at most one
entry); `ubreaks` applies it to the list framed by `0` and `n + 1`. -/
def gapCount : List Int -> Nat
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if (b - a).natAbs = 1 then 0 else 1) + gapCount (b :: t)

/-- Framed breakpoint count with sentinels `0` and `n + 1`. -/
def ubreaks (n : Nat) (pi : List Int) : Nat :=
  gapCount (0 :: pi ++ [Int.ofNat (n + 1)])

/-- Adjacent-gap indicator: `0` when consecutive values differ by exactly `1`, else `1`. -/
def isGap (a b : Int) : Nat :=
  if (b - a).natAbs = 1 then 0 else 1

theorem isGap_le_one (a b : Int) : isGap a b ≤ 1 := by
  unfold isGap
  split <;> omega

theorem isGap_symm (a b : Int) : isGap a b = isGap b a := by
  simp only [isGap]
  have h : a - b = -(b - a) := by omega
  rw [h, Int.natAbs_neg]

theorem gapCount_cons_of_ne (x : Int) (l : List Int) (h : l ≠ []) :
    gapCount (x :: l) = isGap x (l.head h) + gapCount l := by
  cases l with
  | nil => exact absurd rfl h
  | cons y t => rfl

theorem gapCount_append (l₁ l₂ : List Int) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    gapCount (l₁ ++ l₂)
      = gapCount l₁ + gapCount l₂ + isGap (l₁.getLast h₁) (l₂.head h₂) := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a t ih =>
    cases t with
    | nil =>
      rw [List.singleton_append, gapCount_cons_of_ne _ _ h₂, List.getLast_singleton]
      rw [show gapCount [a] = 0 from rfl, Nat.zero_add, Nat.add_comm]
    | cons b t' =>
      have ht := List.cons_ne_nil b t'
      rw [List.cons_append, gapCount_cons_of_ne _ _ (by simp), gapCount_cons_of_ne _ _ ht,
        List.head_append_left ht, ih ht, List.getLast_cons_cons]
      omega

theorem gapCount_reverse (l : List Int) : gapCount l.reverse = gapCount l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      rw [List.reverse_cons, gapCount_append _ _ (by simp) (by simp), ih]
      rw [List.getLast_reverse, List.head_cons, List.head_singleton, isGap_symm b a]
      exact Nat.add_comm _ _

theorem pi_split (pi : List Int) (i j : Nat) (hij : i ≤ j) :
    pi.take i ++ (pi.drop i).take (j + 1 - i) ++ pi.drop (j + 1) = pi := by
  have h : pi.drop (j + 1) = (pi.drop i).drop (j + 1 - i) := by
    rw [List.drop_drop, show i + (j + 1 - i) = j + 1 by omega]
  rw [h, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem mid_nonempty (pi : List Int) (i j : Nat) (hij : i ≤ j) (hj : j < pi.length) :
    (pi.drop i).take (j + 1 - i) ≠ [] := by
  refine List.ne_nil_of_length_pos ?_
  rw [List.length_take, List.length_drop]
  omega

theorem revBlock_eq (pi : List Int) (i j : Nat) :
    revBlock pi i j
      = pi.take i ++ ((pi.drop i).take (j + 1 - i)).reverse ++ pi.drop (j + 1) := rfl

theorem gapCount_concat_eq (L S R : List Int) (hL : L ≠ []) (hS : S ≠ []) (hR : R ≠ []) :
    gapCount ((L ++ S) ++ R)
      = gapCount L + gapCount S + gapCount R
        + (isGap (L.getLast hL) (S.head hS) + isGap (S.getLast hS) (R.head hR)) := by
  rw [gapCount_append (L ++ S) R (by simp [hL]) hR, gapCount_append L S hL hS,
    List.getLast_append_right hS]
  omega

theorem frame_eq (n : Nat) (pi : List Int) (i j : Nat) (hij : i ≤ j) (hj : j < pi.length) :
    (0 :: pi ++ [Int.ofNat (n + 1)])
      = (([0] ++ pi.take i) ++ (pi.drop i).take (j + 1 - i))
        ++ (pi.drop (j + 1) ++ [Int.ofNat (n + 1)]) := by
  have h := pi_split (pi ++ [Int.ofNat (n + 1)]) i j hij
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega),
    List.drop_append_of_le_length hj] at h
  simpa using congrArg (List.cons 0) h.symm

theorem frameR_eq (n : Nat) (pi : List Int) (i j : Nat) :
    (0 :: revBlock pi i j ++ [Int.ofNat (n + 1)])
      = (([0] ++ pi.take i) ++ ((pi.drop i).take (j + 1 - i)).reverse)
        ++ (pi.drop (j + 1) ++ [Int.ofNat (n + 1)]) := by
  simp [revBlock_eq]

/-- For `i ≤ j < pi.length`, reversing the block `i..j` changes the unsigned breakpoint count
by at most two in absolute value: only the two junction gaps of the block change. -/
private theorem ubreaks_revBlock_natAbs_sub_le (n : Nat) (pi : List Int) (i j : Nat)
    (hij : i ≤ j) (hj : j < pi.length) :
    ((ubreaks n (revBlock pi i j) : Int) - ubreaks n pi).natAbs ≤ 2 := by
  have hS := mid_nonempty pi i j hij hj
  rw [ubreaks, ubreaks, frameR_eq, frame_eq n pi i j hij hj,
    gapCount_concat_eq _ _ _ (by simp) (by simpa using hS) (by simp),
    gapCount_concat_eq _ _ _ (by simp) hS (by simp), gapCount_reverse]
  have junctions (a b c d : Int) : isGap a b + isGap c d ≤ 2 :=
    Nat.add_le_add (isGap_le_one a b) (isGap_le_one c d)
  have bound (m x y : Nat) (hx : x ≤ 2) (hy : y ≤ 2) :
      (((m + x : Nat) : Int) - (m + y : Nat)).natAbs ≤ 2 := by omega
  exact bound _ _ _ (junctions ..) (junctions ..)

theorem ubreaks_revBlock_le (n : Nat) (pi : List Int) (i j : Nat)
    (hij : i <= j) (hj : j < pi.length) :
    ubreaks n (revBlock pi i j) <= ubreaks n pi + 2 := by
  have h := ubreaks_revBlock_natAbs_sub_le n pi i j hij hj
  omega

theorem ubreaks_le_revBlock (n : Nat) (pi : List Int) (i j : Nat)
    (hij : i <= j) (hj : j < pi.length) :
    ubreaks n pi <= ubreaks n (revBlock pi i j) + 2 := by
  have h := ubreaks_revBlock_natAbs_sub_le n pi i j hij hj
  omega

open scoped List

/-- Inclusive interval list `[m, m + 1, …, n]` (`[]` when `n < m`).
The identity target `(List.Icc 1 n).map Int.ofNat` is the sorted unsigned
permutation; see Shamir-Peer Lecture 11 §11.2 for the unsigned setting. -/
def _root_.List.Icc (m n : Nat) : List Nat := List.range' m (n + 1 - m)

/-- Peeling the top element off the identity interval. -/
theorem Icc_one_succ (n : Nat) : List.Icc 1 (n + 1) = List.Icc 1 n ++ [n + 1] := by
  unfold List.Icc
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, List.range'_1_concat]
  congr 2
  omega

/-- The identity target grows by appending the new top element. -/
theorem target_succ (n : Nat) :
    (List.Icc 1 (n + 1)).map Int.ofNat
      = (List.Icc 1 n).map Int.ofNat ++ [Int.ofNat (n + 1)] := by
  rw [Icc_one_succ, List.map_append, List.map_cons, List.map_nil]

/-- Length of the identity target. -/
theorem target_length (n : Nat) : ((List.Icc 1 n).map Int.ofNat).length = n := by
  rw [List.length_map]
  unfold List.Icc
  rw [List.length_range']
  omega

/-- The top element belongs to the identity target. -/
theorem mem_target_succ (n : Nat) :
    Int.ofNat (n + 1) ∈ (List.Icc 1 (n + 1)).map Int.ofNat := by
  rw [target_succ]
  simp

/-- Unsigned validity: `pi` is a permutation of the identity `[1, …, n]`.
Cf. the unsigned permutations of Shamir-Peer Lecture 11 §11.2. -/
def UValid (n : Nat) (pi : List Int) : Prop := pi ~ (List.Icc 1 n).map Int.ofNat

/-- Sortability by reversals in exactly `k` steps: `done` is the identity in
`0` steps, `step` peels off one reversal. Cf. Shamir-Peer Lecture 11 §11.2. -/
inductive USortableIn : Nat → Nat → List Int → Prop where
  | done (n : Nat) : USortableIn 0 n ((List.Icc 1 n).map Int.ofNat)
  | step (k n : Nat) (pi : List Int) (i j : Nat) (hij : i ≤ j) (hlt : j < pi.length)
    (h : USortableIn k n (revBlock pi i j)) : USortableIn (k + 1) n pi

/-- Reversals preserve length (for meaningful `i ≤ j < pi.length`).
Cf. Shamir-Peer Lecture 11 §11.2. -/
theorem revBlock_length (pi : List Int) (i j : Nat) (hij : i ≤ j) (hj : j < pi.length) :
    (revBlock pi i j).length = pi.length := by
  simp only [revBlock_eq, List.length_append, List.length_reverse, List.length_take,
    List.length_drop]
  omega

/-- A meaningful reversal permutes the list. -/
theorem revBlock_perm (pi : List Int) (i j : Nat) (hij : i ≤ j) (hj : j < pi.length) :
    revBlock pi i j ~ pi := by
  -- Cancel the sentinels after permuting the middle of the framed list.
  apply (List.perm_append_right_iff [Int.ofNat (pi.length + 1)]).mp
  apply List.Perm.cons_inv (a := 0)
  rw [← List.cons_append, ← List.cons_append, frameR_eq, frame_eq pi.length pi i j hij hj]
  exact ((List.reverse_perm _).append_left _).append_right _

/-- Reversals preserve unsigned validity (for meaningful `i ≤ j < pi.length`).
Cf. Shamir-Peer Lecture 11 §11.2. -/
theorem revBlock_valid (n : Nat) (pi : List Int) (i j : Nat) (h : UValid n pi)
    (hij : i ≤ j) (hj : j < pi.length) : UValid n (revBlock pi i j) :=
  List.Perm.trans (revBlock_perm pi i j hij hj) h

/-- Reversals inside the prefix of `X ++ [c]` act on the prefix alone: for `i ≤ j < X.length`,
`revBlock (X ++ [c]) i j = revBlock X i j ++ [c]` (any `c`). -/
theorem revBlock_append_singleton (X : List Int) (c : Int) (i j : Nat)
    (hij : i ≤ j) (hj : j < X.length) :
    revBlock (X ++ [c]) i j = revBlock X i j ++ [c] := by
  rw [revBlock_eq, revBlock_eq, List.take_append_of_le_length (by omega),
    List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega),
    List.drop_append_of_le_length (by omega)]
  simp only [List.append_assoc]

/-- Lifting sortability across a fixed top element (pancake suffix invariant).
Cf. Shamir-Peer Lecture 11 §11.2. -/
theorem USortableIn_succ_append (k n : Nat) (X : List Int) (hX : USortableIn k n X) :
    USortableIn k (n + 1) (X ++ [Int.ofNat (n + 1)]) := by
  induction hX with
  | done n0 =>
    rw [← target_succ]
    exact .done _
  | step k0 n0 X0 i0 j0 hij0 hlt0 _ ih0 =>
    refine .step _ _ _ _ _ hij0 (by rw [List.length_append]; omega) ?_
    rwa [revBlock_append_singleton X0 _ i0 j0 hij0 hlt0]

/-- Every unsigned permutation sorts by reversals (pancake argument).
Cf. Shamir-Peer Lecture 11 §11.2. -/
theorem sortable (n : Nat) (pi : List Int) (h : UValid n pi) :
    ∃ k, USortableIn k n pi := by
  induction n generalizing pi with
  | zero =>
    obtain rfl := List.Perm.eq_nil h
    exact ⟨0, .done 0⟩
  | succ n ih =>
    have hlen := (List.Perm.length_eq h).trans (target_length (n + 1))
    have hp := List.idxOf_lt_length_of_mem ((List.Perm.mem_iff h).mpr (mem_target_succ n))
    let p := pi.idxOf (Int.ofNat (n + 1))
    -- Bring the largest entry to the front, then to the end.
    have h₁ : revBlock pi 0 p = Int.ofNat (n + 1) :: ((pi.take p).reverse ++ pi.drop (p + 1)) := by
      rw [revBlock_eq, List.take_zero, List.drop_zero, Nat.sub_zero, List.nil_append,
        List.take_succ_eq_append_getElem hp, List.getElem_idxOf hp, List.reverse_append,
        List.reverse_singleton, List.append_assoc]
      rfl
    have hlen₁ := (revBlock_length pi 0 p (Nat.zero_le _) hp).trans hlen
    have hn : n < (revBlock pi 0 p).length := by omega
    have h₂ : revBlock (revBlock pi 0 p) 0 n =
        ((pi.take p).reverse ++ pi.drop (p + 1)).reverse ++ [Int.ofNat (n + 1)] := by
      rw [revBlock_eq, List.take_zero, List.drop_zero, Nat.sub_zero, List.nil_append,
        List.take_of_length_le (Nat.le_of_eq hlen₁), List.drop_of_length_le (Nat.le_of_eq hlen₁),
        List.append_nil, h₁, List.reverse_cons]
    have hperm := (revBlock_perm _ 0 n (Nat.zero_le _) hn).trans
      ((revBlock_perm pi 0 p (Nat.zero_le _) hp).trans h)
    rw [h₂, target_succ] at hperm
    obtain ⟨k, hk⟩ := ih _ ((List.perm_append_right_iff _).mp hperm)
    refine ⟨k + 2, .step _ _ _ 0 p (Nat.zero_le _) hp (.step _ _ _ 0 n (Nat.zero_le _) hn ?_)⟩
    rw [h₂]
    exact USortableIn_succ_append k n _ hk

/-- Decidability of sortability for `Nat.find` (classical). -/
noncomputable instance decSortableIn (n : Nat) (pi : List Int) :
    DecidablePred (fun k => USortableIn k n pi) :=
  Classical.decPred _

/-- Unsigned reversal distance as a genuine minimum (Shamir-Peer sec. 11.2). -/
noncomputable def udist (n : Nat) (pi : List Int) (h : UValid n pi) : Nat := Nat.find (sortable n pi h)

/-- The consecutive integers `n + 1` and `n + 2` have no gap. -/
theorem isGap_consec (n : Nat) : isGap (Int.ofNat (n + 1)) (Int.ofNat (n + 2)) = 0 := by
  rw [isGap, ite_eq_left]
  simp only [Int.ofNat_eq_natCast]
  omega

/-- Framed identity extends by one on the right. -/
theorem framed_succ (n : Nat) :
    (0 :: (List.Icc 1 (n + 1)).map Int.ofNat ++ [Int.ofNat (n + 1 + 1)])
      = (0 :: (List.Icc 1 n).map Int.ofNat ++ [Int.ofNat (n + 1)])
        ++ [Int.ofNat (n + 1 + 1)] := by
  rw [target_succ]
  rfl

/-- Last element of the framed identity. -/
theorem framed_getLast (n : Nat) (h : (0 :: (List.Icc 1 n).map Int.ofNat ++ [Int.ofNat (n + 1)]) ≠ []) :
    (0 :: (List.Icc 1 n).map Int.ofNat ++ [Int.ofNat (n + 1)]).getLast h
      = Int.ofNat (n + 1) := by
  exact List.getLast_append_right (List.cons_ne_nil _ _)

/-- The identity has no breakpoints. Cf. Shamir-Peer Lecture 11 §11.2. -/
theorem ubreaks_target (n : Nat) : ubreaks n ((List.Icc 1 n).map Int.ofNat) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ubreaks] at ih ⊢
    rw [framed_succ, gapCount_append _ _ (by simp) (by simp), framed_getLast, List.head_singleton,
      isGap_consec, ih]
    rfl

/-- Breakpoint lower bound by sortability (Shamir-Peer Lecture 11 sec. 11.2 Theorem 11.2). -/
theorem ubreaks_le_two_mul_of_sortableIn {k n : Nat} {pi : List Int} (h : USortableIn k n pi) : ubreaks n pi <= 2 * k := by
  induction h with
  | done n =>
    rw [ubreaks_target]
  | step k n pi i j hij hlt _ ih =>
    have hle := ubreaks_le_revBlock n pi i j hij hlt
    omega

/-- Breakpoint lower bound by distance (Shamir-Peer Lecture 11 sec. 11.2 Theorem 11.2). -/
theorem ub_le_two_mul_udist {n : Nat} {pi : List Int} (h : UValid n pi) : ubreaks n pi <= 2 * udist n pi h := by
  exact ubreaks_le_two_mul_of_sortableIn (Nat.find_spec (sortable n pi h))

/-- Unique zero distance is the identity (derived unique-zero; cf. Shamir-Peer Lecture 11 sec. 11.2). -/
theorem udist_eq_zero_iff {n : Nat} {pi : List Int} (h : UValid n pi) :
    udist n pi h = 0 <-> pi = (List.Icc 1 n).map Int.ofNat := by
  refine ⟨fun hz => ?_, fun hpi =>
    Nat.le_zero.mp (Nat.find_min' (sortable n pi h) (by rw [hpi]; exact .done n))⟩
  have hsort : USortableIn (udist n pi h) n pi := Nat.find_spec (sortable n pi h)
  rw [hz] at hsort
  cases hsort
  rfl

/-- Gap indicator vanishes exactly on adjacent values. -/
theorem isGap_eq_zero_iff (a b : Int) : isGap a b = 0 ↔ (b - a).natAbs = 1 := by
  simp [isGap]

/-- Absolute value one means plus or minus one. -/
theorem natAbs_eq_one_iff (x : Int) : x.natAbs = 1 ↔ x = 1 ∨ x = -1 := by
  omega

/-- A vanishing gap into a successor forces the predecessor or its successor. -/
theorem isGap_up_cases (k : Nat) (x : Int) (h : isGap x (Int.ofNat (k + 1)) = 0) :
    x = Int.ofNat k ∨ x = Int.ofNat (k + 2) := by
  have h := (natAbs_eq_one_iff _).mp ((isGap_eq_zero_iff _ _).mp h)
  simp only [Int.ofNat_eq_natCast] at h ⊢
  omega

/-- A vanishing append count forces vanishing pieces and junction. -/
theorem gapCount_append_eq_zero (l₁ l₂ : List Int) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (h0 : gapCount (l₁ ++ l₂) = 0) :
    gapCount l₁ = 0 ∧ gapCount l₂ = 0 ∧ isGap (l₁.getLast h₁) (l₂.head h₂) = 0 := by
  have e := gapCount_append l₁ l₂ h₁ h₂
  omega

/-- A nonempty list splits off its last element. -/
theorem exists_init_last (l : List Int) (h : l ≠ []) :
    ∃ init x, l = init ++ [x] := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t =>
    cases t with
    | nil => exact ⟨[], a, rfl⟩
    | cons b t' =>
      have ht : b :: t' ≠ [] := by simp
      obtain ⟨init', x, heq⟩ := exists_init_last (b :: t') ht
      exact ⟨a :: init', x, by rw [heq]; rfl⟩

/-- Membership in the identity target is bounded above. -/
theorem mem_target_upper (n : Nat) (x : Int) (h : x ∈ (List.Icc 1 n).map Int.ofNat) :
    ∃ m, m ≤ n ∧ x = Int.ofNat m := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
  unfold List.Icc at hm
  rw [List.mem_range'_1] at hm
  exact ⟨m, by omega, rfl⟩

/-- Last element of a framed prefix. -/
theorem framed_init_getLast (init : List Int) (x : Int)
    (h : (0 :: init ++ [x]) ≠ []) :
    (0 :: init ++ [x]).getLast h = x := by
  exact List.getLast_append_right (List.cons_ne_nil _ _)

/-- Unique zero breakpoints is the identity (derived unique-zero; cf. Shamir-Peer Lecture 11 sec. 11.2). -/
theorem ubreaks_eq_zero_iff {n : Nat} {pi : List Int} (h : UValid n pi) :
    ubreaks n pi = 0 <-> pi = (List.Icc 1 n).map Int.ofNat := by
  refine ⟨fun hb => ?_, fun hpi => hpi ▸ ubreaks_target n⟩
  induction n generalizing pi with
  | zero => exact List.Perm.eq_nil h
  | succ n ih =>
    have hpos : 0 < pi.length := by
      rw [List.Perm.length_eq h, target_length]
      exact Nat.succ_pos n
    obtain ⟨init, x, rfl⟩ := exists_init_last pi (List.ne_nil_of_length_pos hpos)
    obtain ⟨hgap, -, hj⟩ :=
      gapCount_append_eq_zero (0 :: init ++ [x]) [Int.ofNat (n + 1 + 1)] (by simp) (by simp) hb
    rw [framed_init_getLast, List.head_singleton] at hj
    obtain ⟨m, hm, hx⟩ := mem_target_upper (n + 1) x ((List.Perm.mem_iff h).mp (by simp))
    obtain rfl := (isGap_up_cases (n + 1) x hj).resolve_right fun h3 => by
      have := Int.ofNat_inj.mp (hx.symm.trans h3)
      omega
    unfold UValid at h
    rw [target_succ] at h
    rw [target_succ, ih ((List.perm_append_right_iff _).mp h) hgap]

/-- Signed validity: absolute values of `pi` permute `1..n`.
Cf. the signed permutations of Shamir-Peer Lecture 11 signed setting. -/
def SValid (n : Nat) (pi : List Int) : Prop :=
  pi.map Int.natAbs ~ List.Icc 1 n

/-- Doubling one signed element: `+x -> [2x-1, 2x]`, `-x -> [2x, 2x-1]` (`x = |entry|`).
Meant for the nonzero entries of a signed permutation; the entry `0` falls in the first case,
`dblOne 0 = [-1, 0]`.
Cf. the doubled unsigned permutation of Shamir-Peer Lecture 11 signed setting. -/
def dblOne (x : Int) : List Int :=
  if 0 ≤ x then [2 * (x.natAbs : Int) - 1, 2 * (x.natAbs : Int)]
  else [2 * (x.natAbs : Int), 2 * (x.natAbs : Int) - 1]

/-- Doubling of a list: the concatenation of the doubled pairs `dblOne` of its entries. For a
valid signed permutation of `1..n` it is an unsigned permutation of `1..2n` (`dbl_valid`). -/
def dbl (pi : List Int) : List Int := pi.flatMap dblOne

/-- Directed gap count: adjacent pairs with `b - a != 1`.
Cf. the signed directed breakpoints of Shamir-Peer Lecture 11 signed setting. -/
def dirGapCount : List Int -> Nat
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if b - a = 1 then 0 else 1) + dirGapCount (b :: t)

/-- Signed breakpoint count with sentinels `0` and `n + 1`.
Cf. the signed breakpoint count of Shamir-Peer Lecture 11 signed setting. -/
def sbreaks (n : Nat) (pi : List Int) : Nat := dirGapCount (0 :: pi ++ [Int.ofNat (n + 1)])

/-- Directed-gap indicator: `0` when `b - a = 1`, else `1`.
Cf. the signed directed breakpoints of Shamir-Peer Lecture 11 signed setting. -/
def isDirGap (a b : Int) : Nat :=
  if b - a = 1 then 0 else 1

/-- First element of the doubled pair. Meant for nonzero `x`; `dblFirst 0 = -1`.
Cf. the doubled unsigned permutation of Shamir-Peer Lecture 11 signed setting. -/
def dblFirst (x : Int) : Int :=
  if 0 ≤ x then 2 * (x.natAbs : Int) - 1 else 2 * (x.natAbs : Int)

/-- Last element of the doubled pair. Meant for nonzero `x`; `dblLast 0 = 0`.
Cf. the doubled unsigned permutation of Shamir-Peer Lecture 11 signed setting. -/
def dblLast (x : Int) : Int :=
  if 0 ≤ x then 2 * (x.natAbs : Int) else 2 * (x.natAbs : Int) - 1

theorem dblOne_eq_first_last (x : Int) : dblOne x = [dblFirst x, dblLast x] := by
  unfold dblOne dblFirst dblLast
  split <;> rfl

theorem dblOne_of_nonneg (x : Int) (h : 0 ≤ x) :
    dblOne x = [2 * (x.natAbs : Int) - 1, 2 * (x.natAbs : Int)] := by
  unfold dblOne
  simp [h]

theorem dblOne_of_neg (x : Int) (h : x < 0) :
    dblOne x = [2 * (x.natAbs : Int), 2 * (x.natAbs : Int) - 1] := by
  have hn : ¬ 0 ≤ x := by omega
  unfold dblOne
  simp [hn]

theorem dblFirst_of_nonneg (x : Int) (h : 0 ≤ x) :
    dblFirst x = 2 * (x.natAbs : Int) - 1 := by
  unfold dblFirst
  simp [h]

theorem dblFirst_of_neg (x : Int) (h : x < 0) :
    dblFirst x = 2 * (x.natAbs : Int) := by
  have hn : ¬ 0 ≤ x := by omega
  unfold dblFirst
  simp [hn]

theorem dblLast_of_nonneg (x : Int) (h : 0 ≤ x) :
    dblLast x = 2 * (x.natAbs : Int) := by
  unfold dblLast
  simp [h]

theorem dblLast_of_neg (x : Int) (h : x < 0) :
    dblLast x = 2 * (x.natAbs : Int) - 1 := by
  have hn : ¬ 0 ≤ x := by omega
  unfold dblLast
  simp [hn]

theorem isDirGap_le_one (a b : Int) : isDirGap a b ≤ 1 := by
  unfold isDirGap
  split <;> omega

theorem isDirGap_eq_zero_iff (a b : Int) : isDirGap a b = 0 ↔ b - a = 1 := by
  simp [isDirGap]

theorem dirGapCount_cons_of_ne (x : Int) (l : List Int) (h : l ≠ []) :
    dirGapCount (x :: l) = isDirGap x (l.head h) + dirGapCount l := by
  cases l with
  | nil => exact absurd rfl h
  | cons y t => rfl

theorem dirGapCount_append (l₁ l₂ : List Int) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    dirGapCount (l₁ ++ l₂)
      = dirGapCount l₁ + dirGapCount l₂ + isDirGap (l₁.getLast h₁) (l₂.head h₂) := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a t ih =>
    cases t with
    | nil =>
      rw [List.singleton_append, dirGapCount_cons_of_ne _ _ h₂, List.getLast_singleton]
      rw [show dirGapCount [a] = 0 from rfl, Nat.zero_add, Nat.add_comm]
    | cons b t' =>
      have ht := List.cons_ne_nil b t'
      rw [List.cons_append, dirGapCount_cons_of_ne _ _ (by simp), dirGapCount_cons_of_ne _ _ ht,
        List.head_append_left ht, ih ht, List.getLast_cons_cons]
      omega

/-- Inside each doubled pair the absolute gap is `1` (never a breakpoint).
Cf. the doubled unsigned permutation of Shamir-Peer Lecture 11 signed setting. -/
theorem inside_gap (x : Int) : isGap (dblFirst x) (dblLast x) = 0 := by
  rw [isGap_eq_zero_iff]
  unfold dblFirst dblLast
  split <;> omega

/-- A member can be pulled to the front up to permutation. -/
theorem exists_perm_cons_of_mem (x : Int) (l : List Int) (h : x ∈ l) :
    ∃ xs, l ~ x :: xs := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem h
  exact ⟨R ++ L, List.perm_append_comm⟩

/-- The top element belongs to its own interval. -/
theorem mem_Icc_self_succ (n : Nat) : (n + 1) ∈ List.Icc 1 (n + 1) := by
  rw [Icc_one_succ]
  simp

/-- The doubled identity target extends by two on the right. -/
theorem target_double_succ (n : Nat) :
    (List.Icc 1 (2 * (n + 1))).map Int.ofNat
      = (List.Icc 1 (2 * n)).map Int.ofNat
        ++ [Int.ofNat (2 * n + 1), Int.ofNat (2 * n + 2)] := by
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, target_succ, target_succ, List.append_assoc]
  rfl

/-- Doubling an element of absolute value `n + 1` permutes the top pair. -/
theorem dblOne_perm_target_ext (x : Int) (n : Nat) (habs : x.natAbs = n + 1) :
    dblOne x ~ [Int.ofNat (2 * n + 1), Int.ofNat (2 * n + 2)] := by
  have e1 : 2 * (x.natAbs : Int) - 1 = Int.ofNat (2 * n + 1) := by
    simp only [Int.ofNat_eq_natCast]
    omega
  have e2 : 2 * (x.natAbs : Int) = Int.ofNat (2 * n + 2) := by
    simp only [Int.ofNat_eq_natCast]
    omega
  unfold dblOne
  rw [e1, e2]
  split
  · rfl
  · exact List.Perm.swap _ _ []

theorem dbl_valid {n : Nat} {pi : List Int} (h : SValid n pi) : UValid (2 * n) (dbl pi) := by
  induction n generalizing pi with
  | zero =>
    obtain rfl := List.map_eq_nil_iff.mp (List.Perm.eq_nil h)
    exact .rfl
  | succ n ih =>
    obtain ⟨x, hx, habs⟩ := List.mem_map.mp ((List.Perm.mem_iff h).mpr (mem_Icc_self_succ n))
    obtain ⟨xs, hp⟩ := exists_perm_cons_of_mem x pi hx
    have hxs := (hp.map Int.natAbs).symm.trans h
    rw [List.map_cons, habs, Icc_one_succ] at hxs
    have htail := ih (hxs.trans (List.perm_append_singleton _ _)).cons_inv
    unfold UValid
    rw [target_double_succ]
    refine (hp.flatMap_right dblOne).trans ?_
    exact ((dblOne_perm_target_ext x n habs).append htail).trans List.perm_append_comm

/-- Cast of `natAbs` recovers a nonnegative integer. -/
theorem natAbs_cast_of_nonneg (x : Int) (h : 0 ≤ x) : ((x.natAbs : Nat) : Int) = x :=
  Int.ofNat_natAbs_of_nonneg h

/-- Cast of `natAbs` negates a negative integer. -/
theorem natAbs_cast_of_neg (x : Int) (h : x < 0) : ((x.natAbs : Nat) : Int) = -x := by
  omega

/-- Between consecutive doubled pairs the absolute gap matches the directed gap, for entries with
`1 ≤ p.natAbs`, `1 ≤ q.natAbs` and `p.natAbs ≠ q.natAbs`: `|dblFirst q - dblLast p| = 1` iff
`q - p = 1`.
Cf. the signed directed correspondence of Shamir-Peer Lecture 11 signed setting. -/
theorem between_gap (p q : Int) (hp : 1 ≤ p.natAbs) (hq : 1 ≤ q.natAbs)
    (hne : p.natAbs ≠ q.natAbs) :
    isGap (dblLast p) (dblFirst q) = isDirGap p q := by
  unfold isGap isDirGap dblLast dblFirst
  refine if_congr ?_ rfl rfl
  cases Int.lt_or_gt_of_ne (Int.natAbs_pos.mp hp) <;>
    cases Int.lt_or_gt_of_ne (Int.natAbs_pos.mp hq) <;> omega

/-- At the left sentinel the absolute gap matches the directed gap, for a nonzero entry `x`.
Cf. the signed directed correspondence of Shamir-Peer Lecture 11 signed setting. -/
theorem left_gap (x : Int) (hx : 1 ≤ x.natAbs) :
    isGap 0 (dblFirst x) = isDirGap 0 x := by
  unfold isGap isDirGap dblFirst
  refine if_congr ?_ rfl rfl
  cases Int.lt_or_gt_of_ne (Int.natAbs_pos.mp hx) <;> omega

/-- At the right sentinel the absolute gap matches the directed gap, for an entry with
`x.natAbs ≤ n`.
Cf. the signed directed correspondence of Shamir-Peer Lecture 11 signed setting. -/
theorem right_gap (x : Int) (n : Nat) (hxle : x.natAbs ≤ n) :
    isGap (dblLast x) (Int.ofNat (2 * n + 1)) = isDirGap x (Int.ofNat (n + 1)) := by
  simp only [isGap, isDirGap, dblLast, Int.ofNat_eq_natCast]
  refine if_congr ?_ rfl rfl
  split <;> omega

/-- Empty signed and doubled framings agree. -/
theorem empty_gap (n : Nat) :
    isDirGap 0 (Int.ofNat (n + 1)) = isGap 0 (Int.ofNat (2 * n + 1)) := by
  exact (right_gap 0 n (Nat.zero_le n)).symm

/-- Membership in the identity interval is bounded. -/
theorem mem_Icc_bounds (n k : Nat) (h : k ∈ List.Icc 1 n) : 1 ≤ k ∧ k ≤ n := by
  simpa [Nat.add_comm 1, Nat.lt_succ_iff] using List.mem_range'_1.mp h

/-- The identity interval has no duplicates. -/
theorem Icc_nodup (n : Nat) : (List.Icc 1 n).Nodup := by
  unfold List.Icc
  exact List.nodup_range' 1 (by omega)

/-- All absolute values lie in `1..n`. -/
def MemRange (n : Nat) (pi : List Int) : Prop :=
  ∀ x ∈ pi, 1 ≤ x.natAbs ∧ x.natAbs ≤ n

/-- Validity implies the range condition. -/
theorem SValid_imp_memRange (n : Nat) (pi : List Int) (h : SValid n pi) :
    MemRange n pi := by
  exact fun x hx => mem_Icc_bounds n _ ((List.Perm.mem_iff h).mp (List.mem_map_of_mem hx))

/-- Validity implies distinct absolute values. -/
theorem SValid_imp_nodup (n : Nat) (pi : List Int) (h : SValid n pi) :
    (pi.map Int.natAbs).Nodup := by
  exact (List.Perm.nodup_iff h).mpr (Icc_nodup n)

/-- Tail correspondence from a signed head to a doubled head: if the entries of `x :: xs` have
pairwise distinct absolute values in `1..n`, the directed gap count of `x :: xs ++ [n + 1]`
equals the gap count of `dblLast x :: dbl xs ++ [2 * n + 1]`.
Cf. the signed directed correspondence of Shamir-Peer Lecture 11 signed setting. -/
theorem aux_correspondence (n : Nat) (x : Int) (xs : List Int)
    (hmem : MemRange n (x :: xs)) (hnodup : ((x :: xs).map Int.natAbs).Nodup) :
    dirGapCount (x :: xs ++ [Int.ofNat (n + 1)])
      = gapCount (dblLast x :: dbl xs ++ [Int.ofNat (2 * n + 1)]) := by
  induction xs generalizing x with
  | nil => exact (right_gap x n (hmem x (by simp)).2).symm
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hne : x.natAbs ≠ y.natAbs := fun h => hnodup.1 (h ▸ by simp)
    have hi := ih y (fun z hz => hmem z (List.mem_cons_of_mem x hz)) hnodup.2
    change isDirGap x y + dirGapCount (y :: ys ++ _) = _
    rw [hi, ← between_gap x y (hmem x (by simp)).1 (hmem y (by simp)).1 hne, dbl, dbl,
      List.flatMap_cons, dblOne_eq_first_last]
    change _ = isGap _ _ + (isGap (dblFirst y) (dblLast y) + _)
    rw [inside_gap, Nat.zero_add]
    rfl

/-- Signed directed count equals unsigned absolute-gap count of the doubling,
for valid signed permutations.
Cf. the signed directed correspondence of Shamir-Peer Lecture 11 signed setting. -/
theorem sbreaks_eq_ubreaks_dbl_of_valid (n : Nat) (pi : List Int) (h : SValid n pi) :
    sbreaks n pi = ubreaks (2 * n) (dbl pi) := by
  cases pi with
  | nil => exact empty_gap n
  | cons x xs =>
    have hmem := SValid_imp_memRange n (x :: xs) h
    change isDirGap 0 x + dirGapCount (x :: xs ++ _) = _
    rw [aux_correspondence n x xs hmem (SValid_imp_nodup n (x :: xs) h),
      ← left_gap x (hmem x (by simp)).1, ubreaks, dbl, dbl, List.flatMap_cons,
      dblOne_eq_first_last]
    change _ = isGap _ _ + (isGap (dblFirst x) (dblLast x) + _)
    rw [inside_gap, Nat.zero_add]
    rfl

/-- The unrestricted correspondence is false: a repeated entry gives a
directed breakpoint but no absolute gap between its two doubled copies.
For `n = 1`, `pi = [1, 1]`: `sbreaks` counts the `1 -> 1` step while the
doubled `... 2, 1 ...` junction has absolute gap `1`.
Cf. the signed directed correspondence of Shamir-Peer Lecture 11 signed setting. -/
theorem sbreaks_eq_ubreaks_dbl_counterex :
    ∃ n pi, sbreaks n pi ≠ ubreaks (2 * n) (dbl pi) := by
  exact ⟨1, [1, 1], by decide⟩

/-- Signed reversal: reverse the 0-based inclusive block `i..j` and negate its elements.
Meaningful for `i ≤ j < pi.length`. Outside that range `j + 1 - i` truncates to `0` when
`j < i`, giving `pi.take i ++ pi.drop (j + 1)` with nothing negated (`pi` itself when
`i = j + 1`, repeated entries when `j + 1 < min i pi.length`); for `i ≤ j` and
`pi.length ≤ j` the suffix from `i` is reversed and negated. -/
def srevBlock (pi : List Int) (i j : Nat) : List Int :=
  pi.take i ++ ((pi.drop i).take (j + 1 - i)).reverse.map (fun x => -x) ++ pi.drop (j + 1)

theorem dblOne_length (x : Int) : (dblOne x).length = 2 := by
  unfold dblOne
  split <;> rfl

theorem dbl_cons (x : Int) (xs : List Int) : dbl (x :: xs) = dblOne x ++ dbl xs := by
  simp [dbl]

theorem dbl_append (l₁ l₂ : List Int) : dbl (l₁ ++ l₂) = dbl l₁ ++ dbl l₂ := by
  simp [dbl]

/-- Doubling doubles the length; cf. Lecture 11 signed setting. -/
theorem dbl_length (pi : List Int) : (dbl pi).length = 2 * pi.length := by
  induction pi with
  | nil => rfl
  | cons x xs ih => rw [dbl_cons, List.length_append, dblOne_length, ih, List.length_cons]; omega

theorem dbl_nil : dbl [] = [] := by rfl

theorem dbl_singleton (x : Int) : dbl [x] = dblOne x := by
  simp [dbl]

theorem dbl_take (pi : List Int) (i : Nat) : dbl (pi.take i) = (dbl pi).take (2 * i) := by
  by_cases hi : i ≤ pi.length
  · conv => rhs; rw [← List.take_append_drop i pi, dbl_append]
    rw [List.take_left' (by rw [dbl_length, List.length_take_of_le hi])]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by rw [dbl_length]; omega)]

theorem dbl_drop (pi : List Int) (i : Nat) : dbl (pi.drop i) = (dbl pi).drop (2 * i) := by
  apply List.append_cancel_left (as := dbl (pi.take i))
  rw [← dbl_append, List.take_append_drop, dbl_take, List.take_append_drop]

theorem dblOne_neg_of_ne_zero (x : Int) (hne : x ≠ 0) :
    dblOne (-x) = (dblOne x).reverse := by
  unfold dblOne
  rw [Int.natAbs_neg]
  split <;> split <;> first | omega | rfl

theorem dbl_reverse_neg (l : List Int) (h : ∀ x ∈ l, x ≠ 0) :
    dbl (l.reverse.map (fun x => -x)) = (dbl l).reverse := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.reverse_cons, List.map_append, List.map_singleton, dbl_append, dbl_singleton,
      dbl_cons, List.reverse_append, ih h.2, dblOne_neg_of_ne_zero x h.1]

/-- Signed reversal corresponds to unsigned reversal of doubling: for a valid signed permutation
(nonzero entries) and `i ≤ j` (no `j < pi.length` bound is needed; Shamir and Peer's Lecture 11
uses `j < pi.length`, and the statement without it is derived here), doubling the signed reversal
of `i..j` gives the reversal of the block `2 * i` to `2 * j + 1` of the doubled list. -/
theorem dbl_srevBlock (n : Nat) (pi : List Int) (i j : Nat) (h : SValid n pi)
    (hij : i ≤ j) :
    dbl (srevBlock pi i j) = revBlock (dbl pi) (2 * i) (2 * j + 1) := by
  unfold srevBlock
  rw [dbl_append, dbl_append, dbl_reverse_neg, dbl_take, dbl_take, dbl_drop, dbl_drop,
    revBlock_eq, show 2 * (j + 1 - i) = 2 * j + 1 + 1 - 2 * i by omega, Nat.mul_succ]
  rintro x hx rfl
  exact absurd (SValid_imp_memRange n pi h 0
    (List.mem_of_mem_drop (List.mem_of_mem_take hx))).1 (by decide)

theorem map_natAbs_neg (l : List Int) :
    List.map Int.natAbs (List.map (fun x => -x) l) = List.map Int.natAbs l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [Int.natAbs_neg, ih]

theorem srevBlock_length (pi : List Int) (i j : Nat) (hij : i ≤ j)
    (hj : j < pi.length) : (srevBlock pi i j).length = pi.length := by
  unfold srevBlock
  simp only [List.length_append, List.length_map, List.length_reverse,
    List.length_take, List.length_drop]
  omega

/-- Signed reversals with `i ≤ j < pi.length` preserve validity; cf. Lecture 11 signed setting. -/
theorem srevBlock_valid (n : Nat) (pi : List Int) (i j : Nat) (h : SValid n pi)
    (hij : i ≤ j) (hj : j < pi.length) : SValid n (srevBlock pi i j) := by
  have hp := (revBlock_perm pi i j hij hj).map Int.natAbs
  rw [revBlock_eq] at hp
  unfold SValid srevBlock
  simpa only [List.map_append, map_natAbs_neg] using hp.trans h

/-- For a valid signed permutation and `i ≤ j < pi.length`, a signed reversal increases the
breakpoint count by at most two; cf. Lecture 11 signed setting. -/
theorem sbreaks_srevBlock_le (n : Nat) (pi : List Int) (i j : Nat) (h : SValid n pi)
    (hij : i ≤ j) (hj : j < pi.length) :
    sbreaks n (srevBlock pi i j) ≤ sbreaks n pi + 2 := by
  rw [sbreaks_eq_ubreaks_dbl_of_valid _ _ h,
    sbreaks_eq_ubreaks_dbl_of_valid _ _ (srevBlock_valid n pi i j h hij hj),
    dbl_srevBlock n pi i j h hij]
  exact ubreaks_revBlock_le _ _ _ _ (by omega) (by rw [dbl_length]; omega)

/-- For a valid signed permutation and `i ≤ j < pi.length`, a signed reversal decreases the
breakpoint count by at most two; cf. Lecture 11 signed setting. -/
theorem sbreaks_le_srevBlock (n : Nat) (pi : List Int) (i j : Nat) (h : SValid n pi)
    (hij : i ≤ j) (hj : j < pi.length) :
    sbreaks n pi ≤ sbreaks n (srevBlock pi i j) + 2 := by
  rw [sbreaks_eq_ubreaks_dbl_of_valid _ _ h,
    sbreaks_eq_ubreaks_dbl_of_valid _ _ (srevBlock_valid n pi i j h hij hj),
    dbl_srevBlock n pi i j h hij]
  exact ubreaks_le_revBlock _ _ _ _ (by omega) (by rw [dbl_length]; omega)

/-- Sortability by signed reversals in exactly `k` steps.
Cf. Shamir-Peer Lecture 11 signed setting. -/
inductive SSortableIn : Nat → Nat → List Int → Prop where
  | done (n : Nat) : SSortableIn 0 n ((List.Icc 1 n).map Int.ofNat)
  | step (k n : Nat) (pi : List Int) (i j : Nat) (hij : i ≤ j) (hlt : j < pi.length)
    (h : SSortableIn k n (srevBlock pi i j)) : SSortableIn (k + 1) n pi

theorem srevBlock_append_singleton (X : List Int) (c : Int) (i j : Nat)
    (hij : i ≤ j) (hj : j < X.length) :
    srevBlock (X ++ [c]) i j = srevBlock X i j ++ [c] := by
  unfold srevBlock
  rw [List.take_append_of_le_length (by omega),
    List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega),
    List.drop_append_of_le_length (by omega)]
  simp only [List.append_assoc]

theorem SSortableIn_succ_append (k n : Nat) (X : List Int) (hX : SSortableIn k n X) :
    SSortableIn k (n + 1) (X ++ [Int.ofNat (n + 1)]) := by
  induction hX with
  | done n =>
    rw [← target_succ]
    exact .done _
  | step k n pi i j hij hlt _ ih =>
    refine .step _ _ _ _ _ hij (by rw [List.length_append]; omega) ?_
    rwa [srevBlock_append_singleton pi _ i j hij hlt]

def sabs (pi : List Int) : List Int :=
  pi.map (Int.ofNat ∘ Int.natAbs)

theorem sabs_length (pi : List Int) : (sabs pi).length = pi.length := by
  simp [sabs]

theorem sabs_valid (n : Nat) (pi : List Int) (h : SValid n pi) : UValid n (sabs pi) := by
  unfold UValid
  rw [sabs, ← List.map_map]
  exact List.Perm.map _ h

theorem sabs_neg_map (l : List Int) :
    List.map (Int.ofNat ∘ Int.natAbs) (List.map (fun x => -x) l) =
      List.map (Int.ofNat ∘ Int.natAbs) l := by
  rw [← List.map_map, map_natAbs_neg, List.map_map]

theorem sabs_srevBlock (pi : List Int) (i j : Nat) :
    sabs (srevBlock pi i j) = revBlock (sabs pi) i j := by
  unfold sabs srevBlock revBlock
  rw [List.map_append, List.map_append, List.map_take, List.map_drop, List.map_reverse,
    List.map_reverse, sabs_neg_map, List.map_take, List.map_drop]

theorem sabs_append (l₁ l₂ : List Int) : sabs (l₁ ++ l₂) = sabs l₁ ++ sabs l₂ := by
  simp [sabs]

theorem srevBlock_last (Y : List Int) (x : Int) :
    srevBlock (Y ++ [x]) Y.length Y.length = Y ++ [-x] := by
  unfold srevBlock
  simp

theorem sabs_sortable (n : Nat) (pi : List Int)
    (h : sabs pi = (List.Icc 1 n).map Int.ofNat) : ∃ k, SSortableIn k n pi := by
  induction n generalizing pi with
  | zero =>
    obtain rfl := List.map_eq_nil_iff.mp h
    exact ⟨0, .done 0⟩
  | succ n ih =>
    have hpos : 0 < pi.length := by
      rw [← sabs_length, h, target_length]
      exact Nat.succ_pos n
    obtain ⟨Y, x, rfl⟩ := exists_init_last pi (List.ne_nil_of_length_pos hpos)
    rw [sabs_append, target_succ] at h
    obtain ⟨hY, hx⟩ := List.append_inj' h rfl
    obtain ⟨k, hk⟩ := ih Y hY
    have hl := SSortableIn_succ_append k n Y hk
    have habs : (x.natAbs : Int) = Int.ofNat (n + 1) := (List.cons.inj hx).1
    by_cases h0 : x = Int.ofNat (n + 1)
    · exact ⟨k, h0 ▸ hl⟩
    · have hneg : -x = Int.ofNat (n + 1) := by omega
      refine ⟨k + 1, .step _ _ _ Y.length Y.length (Nat.le_refl _) (by simp) ?_⟩
      rwa [srevBlock_last, hneg]

theorem ssortable_lift (n m : Nat) (q pi : List Int) (h : USortableIn m n q)
    (heq : sabs pi = q) (hv : SValid n pi) : ∃ k, SSortableIn k n pi := by
  induction h generalizing pi with
  | done n => exact sabs_sortable n pi heq
  | step k n q i j hij hlt h ih =>
    have hj : j < pi.length := by rwa [← heq, sabs_length] at hlt
    obtain ⟨kk, hk⟩ := ih (srevBlock pi i j) (by rw [sabs_srevBlock, heq])
      (srevBlock_valid n pi i j hv hij hj)
    exact ⟨kk + 1, .step kk n pi i j hij hj hk⟩

/-- Every signed permutation sorts by signed reversals.
Cf. Shamir-Peer Lecture 11 signed setting. -/
theorem ssortable (n : Nat) (pi : List Int) (h : SValid n pi) :
    ∃ k, SSortableIn k n pi := by
  obtain ⟨m, hm⟩ := sortable n (sabs pi) (sabs_valid n pi h)
  exact ssortable_lift n m (sabs pi) pi hm rfl h

noncomputable instance decSSortableIn (n : Nat) (pi : List Int) :
    DecidablePred (fun k => SSortableIn k n pi) :=
  Classical.decPred _

/-- Signed reversal distance as a genuine minimum; cf. Lecture 11 signed setting. -/
noncomputable def sdist (n : Nat) (pi : List Int) (h : SValid n pi) : Nat :=
  Nat.find (ssortable n pi h)

theorem isDirGap_consec (n : Nat) :
    isDirGap (Int.ofNat (n + 1)) (Int.ofNat (n + 2)) = 0 := by
  rw [isDirGap_eq_zero_iff]
  simp only [Int.ofNat_eq_natCast]
  omega

theorem sbreaks_target (n : Nat) : sbreaks n ((List.Icc 1 n).map Int.ofNat) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sbreaks at ih ⊢
    rw [framed_succ, dirGapCount_append _ _ (by simp) (by simp), framed_getLast,
      List.head_singleton, isDirGap_consec, ih]
    rfl

/-- Breakpoint lower bound by sortability, for a valid signed permutation;
cf. Lecture 11 signed setting. -/
theorem sbreaks_le_two_mul_of_ssortableIn (k n : Nat) (pi : List Int)
    (h : SSortableIn k n pi) (hv : SValid n pi) : sbreaks n pi ≤ 2 * k := by
  induction h with
  | done n => rw [sbreaks_target]
  | step k n pi i j hij hlt h ih =>
    have ihBound := ih (srevBlock_valid n pi i j hv hij hlt)
    have hstep := sbreaks_le_srevBlock n pi i j hv hij hlt
    omega

/-- Breakpoint lower bound by distance; cf. Lecture 11 signed setting. -/
theorem sb_le_two_mul_sdist (n : Nat) (pi : List Int) (h : SValid n pi) :
    sbreaks n pi ≤ 2 * sdist n pi h := by
  exact sbreaks_le_two_mul_of_ssortableIn _ n pi (Nat.find_spec (ssortable n pi h)) h

theorem SValid_length (n : Nat) (pi : List Int) (h : SValid n pi) : pi.length = n := by
  rw [← sabs_length, List.Perm.length_eq (sabs_valid n pi h), target_length]

theorem perm_append_singleton_cancel (l₁ l₂ : List Nat) (a : Nat)
    (h : l₁ ++ [a] ~ l₂ ++ [a]) : l₁ ~ l₂ := by
  exact (List.perm_append_right_iff _).mp h

theorem eq_identity_of_dbl_eq (n : Nat) (pi : List Int) (h : SValid n pi)
    (hdbl : dbl pi = (List.Icc 1 (2 * n)).map Int.ofNat) :
    pi = (List.Icc 1 n).map Int.ofNat := by
  induction n generalizing pi with
  | zero => exact List.eq_nil_of_length_eq_zero (SValid_length 0 pi h)
  | succ n ih =>
    have hpos : 0 < pi.length := by rw [SValid_length _ _ h]; omega
    obtain ⟨Y, x, rfl⟩ := exists_init_last pi (List.ne_nil_of_length_pos hpos)
    rw [dbl_append, dbl_singleton, target_double_succ] at hdbl
    obtain ⟨hY, hx⟩ := List.append_inj' hdbl (dblOne_length x)
    obtain rfl : x = Int.ofNat (n + 1) := by
      unfold dblOne at hx
      split at hx <;> simp only [List.cons.injEq, Int.ofNat_eq_natCast] at hx ⊢ <;> omega
    unfold SValid at h
    rw [List.map_append, Icc_one_succ] at h
    rw [target_succ, ih Y (perm_append_singleton_cancel _ _ _ h) hY]

/-- Unique zero breakpoints is the identity (derived unique-zero);
cf. Shamir-Peer Lecture 11 signed setting. -/
theorem sbreaks_eq_zero_iff (n : Nat) (pi : List Int) (h : SValid n pi) :
    sbreaks n pi = 0 ↔ pi = (List.Icc 1 n).map Int.ofNat := by
  refine ⟨fun h0 => eq_identity_of_dbl_eq n pi h ((ubreaks_eq_zero_iff (dbl_valid h)).mp ?_),
    fun heq => heq ▸ sbreaks_target n⟩
  rw [← sbreaks_eq_ubreaks_dbl_of_valid n pi h, h0]

/-- Unique zero distance is the identity (derived unique-zero);
cf. Shamir-Peer Lecture 11 signed setting. -/
theorem sdist_eq_zero_iff (n : Nat) (pi : List Int) (h : SValid n pi) :
    sdist n pi h = 0 ↔ pi = (List.Icc 1 n).map Int.ofNat := by
  refine ⟨fun h0 => ?_, fun heq =>
    Nat.le_zero.mp (Nat.find_min' (ssortable n pi h) (by rw [heq]; exact .done n))⟩
  have hsort : SSortableIn (sdist n pi h) n pi := Nat.find_spec (ssortable n pi h)
  rw [h0] at hsort
  cases hsort
  rfl

end Cslib.Bioinformatics.Rearrangement.SortingByReversals
