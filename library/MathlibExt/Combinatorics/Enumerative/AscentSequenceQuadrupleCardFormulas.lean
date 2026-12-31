/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatterns
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Finite.List
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sum formulas for two families of weak ascent sequences

Let $W_n$ be the set of weak ascent sequences of length $n$ avoiding $011$, $100$, $201$ and
$210$. The main result, `quadrupleUSet_quadrupleVSet_card_formulas`, gives the sum formulas of
Callan and Mansour for the numbers of elements of the subsets $U_{n,1}$ and $V_{n,1}$ of $W_n$.

The proof first counts the words of $W_N$ with $k$ descents. Such a word is a block of leading
zeros followed by entries whose descents are isolated. Inserting the value $1$ as a skipped
value, as the first entry after the zeros, as the first descent bottom, or as the first descent
top gives Pascal-type recurrences, so the count is
$\binom{N-1-k}{2k} 2^{N-1-3k} + \binom{N-1-k}{2k-1} 2^{N-3k}$ for $k \ge 1$, and $2^{N-1}$ for
$k = 0$. A word of $U_{n,1}$ is $0\,v\,(c+1)\,c$ with $v \in W_{n-3}$ having a descent and
$c$ the number of weak ascents of $0\,v$; a word of $V_{n,1}$ is $0^s\,v\,(c+1)\,c\,(c+1+j)$
with $v \in W_{n-3-s}$ and $1 \le j \le s$, with $j < s$ when $v$ has no descent. Summing over
the number of descents and the largest entry before the last descent gives the formulas.
-/

namespace MetaMathlibExt

namespace quadrupleUSet_quadrupleVSet_card_formulas

open List
open weakAscent_wilf_class93 (contains_triple pair_append triple_append)

local notation "WA" => weakAscentAvoiders
  ({[0, 1, 1], [1, 0, 0], [2, 0, 1], [2, 1, 0]} : Finset (List ℕ))

/-- A triple `a, b, c` is an occurrence of `011`, or of one of `100`, `201`, `210`. -/
private def Bad (a b c : ℕ) : Prop := (a < b ∧ b = c) ∨ (b < a ∧ c < a)

private def Avoid (w : List ℕ) : Prop := ∀ ⦃a b c : ℕ⦄, [a, b, c] <+ w → ¬ Bad a b c

private theorem avoid_iff (w : List ℕ) :
    (∀ p ∈ ({[0, 1, 1], [1, 0, 0], [2, 0, 1], [2, 1, 0]} : Finset (List ℕ)),
      ¬ ContainsPattern w p) ↔ Avoid w := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    contains_triple, Avoid, Bad]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ a b c hs hbad
    rcases hbad with ⟨hab, rfl⟩ | ⟨hba, hca⟩
    · exact h1 ⟨a, b, b, hs, by omega⟩
    · rcases lt_trichotomy b c with hbc | rfl | hbc
      · exact h3 ⟨a, b, c, hs, by omega⟩
      · exact h2 ⟨a, b, b, hs, by omega⟩
      · exact h4 ⟨a, b, c, hs, by omega⟩
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨a, b, c, hs, ho⟩ <;> exact h hs (by omega)

private theorem mem_WA_iff {w : List ℕ} {n : ℕ} :
    w ∈ WA n ↔ w.length = n ∧ IsWeakAscentSeq w ∧ Avoid w := by
  simp only [weakAscentAvoiders, Set.mem_ofPred_eq, avoid_iff]

private theorem eq_zero_cons_of_mem {w : List ℕ} {n : ℕ} (hw : w ∈ WA n) (hn : 1 ≤ n) :
    ∃ t, w = 0 :: t := by
  obtain ⟨hlen, hiw, -⟩ := mem_WA_iff.mp hw
  cases w with
  | nil => simp at hlen; omega
  | cons x t =>
    have := hiw.1 (by simp)
    simp only [getElem_cons_zero] at this
    exact ⟨t, by rw [this]⟩

local notation "wasc" => wordWeakAscents

/-- Number of descents of a word. -/
private def desc : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if b < a then 1 else 0) + desc (b :: t)

private theorem wasc_cons_cons (a b : ℕ) (t : List ℕ) :
    wasc (a :: b :: t) = (if a ≤ b then 1 else 0) + wasc (b :: t) := rfl

private theorem desc_cons_cons (a b : ℕ) (t : List ℕ) :
    desc (a :: b :: t) = (if b < a then 1 else 0) + desc (b :: t) := rfl

private theorem wasc_add_desc : ∀ l : List ℕ, wasc l + desc l = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    rw [wasc_cons_cons, desc_cons_cons]
    have := wasc_add_desc (b :: t)
    simp only [length_cons] at this ⊢
    split_ifs <;> omega

private theorem wasc_cons_of_le {a : ℕ} {l : List ℕ} (hl : l ≠ []) (h : a ≤ l.head hl) :
    wasc (a :: l) = wasc l + 1 := by
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [head_cons] at h
  rw [wasc_cons_cons, ite_eq_left h]; omega

/-- Two words of the same length with the same number of weak ascents have the same number of
descents. -/
private theorem desc_congr {l l' : List ℕ} (h : wasc l = wasc l') (hl : l.length = l'.length) :
    desc l = desc l' := by
  have := wasc_add_desc l
  have := wasc_add_desc l'
  omega

private theorem wasc_zero_cons {l : List ℕ} (hl : l ≠ []) : wasc (0 :: l) = wasc l + 1 :=
  wasc_cons_of_le hl (Nat.zero_le _)

private theorem desc_zero_cons (l : List ℕ) : desc (0 :: l) = desc l := by
  cases l <;> simp [desc]

private theorem wasc_append_pair : ∀ (l : List ℕ) (y x : ℕ),
    wasc (l ++ [y, x]) = wasc (l ++ [y]) + if y ≤ x then 1 else 0
  | [], y, x => by simp [wordWeakAscents]
  | [a], y, x => by simp [wordWeakAscents]
  | a :: b :: t, y, x => by
    have ih := wasc_append_pair (b :: t) y x
    simp only [cons_append] at ih ⊢
    rw [wasc_cons_cons, wasc_cons_cons, ih]
    omega

private theorem wasc_map {f : ℕ → ℕ} (hf : StrictMono f) :
    ∀ l : List ℕ, wasc (l.map f) = wasc l
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := wasc_map hf (b :: t)
    simp only [map_cons] at ih ⊢
    rw [wasc_cons_cons, wasc_cons_cons, ih]
    simp only [hf.le_iff_le]

private theorem desc_map {f : ℕ → ℕ} (hf : StrictMono f) (l : List ℕ) :
    desc (l.map f) = desc l :=
  desc_congr (wasc_map hf l) (by simp)

private theorem avoid_map {f : ℕ → ℕ} (hf : StrictMono f) {l : List ℕ} :
    Avoid (l.map f) ↔ Avoid l := by
  have hb (a b c : ℕ) : Bad (f a) (f b) (f c) ↔ Bad a b c := by
    simp only [Bad, hf.lt_iff_lt, hf.injective.eq_iff]
  constructor
  · intro hav a b c hs hbad
    have hs' : [f a, f b, f c] <+ l.map f := by simpa using hs.map f
    exact hav hs' ((hb a b c).mpr hbad)
  · intro hav a' b' c' hs hbad
    obtain ⟨l', hl', he⟩ := List.sublist_map_iff.mp hs
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, l' = [a, b, c] := by
      have : l'.length = 3 := by simpa using (congrArg List.length he).symm
      exact List.length_eq_three.mp this
    simp only [map_cons, map_nil, cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact hav hl' ((hb a b c).mp hbad)

private theorem Avoid.sublist {u w : List ℕ} (h : Avoid w) (hs : u <+ w) : Avoid u :=
  fun _ _ _ ht => h (ht.trans hs)

/-- Recursive form of the weak ascent bound for the entries of `t`, read after an entry `p`:
the first entry of `t` is at most `b`, and the bound grows by one after each weak ascent. -/
private def BoundR : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | b, p, x :: t => x ≤ b ∧ BoundR (b + if p ≤ x then 1 else 0) x t

private theorem boundR_iff : ∀ (b p : ℕ) (t : List ℕ),
    BoundR b p t ↔ ∀ j (h : j < t.length), t[j] ≤ b + wasc (p :: t.take j)
  | b, p, [] => by simp [BoundR]
  | b, p, x :: t => by
    rw [BoundR, boundR_iff]
    constructor
    · rintro ⟨hx, ht⟩ j hj
      cases j with
      | zero => simpa [wordWeakAscents] using hx
      | succ j =>
        have := ht j (by simpa using hj)
        simp only [getElem_cons_succ, take_succ_cons, wasc_cons_cons]
        omega
    · intro h
      refine ⟨by have := h 0 (by simp); simpa [wordWeakAscents] using this, fun j hj => ?_⟩
      have := h (j + 1) (by simpa using hj)
      simp only [getElem_cons_succ, take_succ_cons, wasc_cons_cons] at this
      omega

private theorem iwas_zero_cons_iff (t : List ℕ) :
    IsWeakAscentSeq (0 :: t) ↔ BoundR 1 0 t := by
  rw [boundR_iff]
  unfold IsWeakAscentSeq
  constructor
  · rintro ⟨-, h⟩ j hj
    have := h (j + 1) (by simpa using hj)
    simpa [take_succ_cons, Nat.add_comm] using this
  · intro h
    refine ⟨fun _ => rfl, fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ j =>
      have := h j (by simpa using hi)
      simpa [take_succ_cons, Nat.add_comm] using this

private theorem boundR_replicate_zero (m b : ℕ) (t : List ℕ) :
    BoundR b 0 (replicate m 0 ++ t) ↔ BoundR (b + m) 0 t := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [replicate_succ, cons_append, BoundR, ih]
    simp only [zero_le, true_and, ite_true]
    rw [Nat.add_assoc, Nat.add_comm 1 m]

private theorem sublist_zero_cons_of_replicate {m : ℕ} (hm : 1 ≤ m) (r : List ℕ) :
    0 :: r <+ replicate m 0 ++ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, replicate_succ, cons_append]
  exact (List.sublist_append_right _ r).cons_cons 0

private theorem avoid_replicate_zero {m : ℕ} (hm : 1 ≤ m) (r : List ℕ) :
    Avoid (replicate m 0 ++ r) ↔ Avoid (0 :: r) := by
  refine ⟨fun h => h.sublist (sublist_zero_cons_of_replicate hm r), fun h a b c hs hbad => ?_⟩
  have hz {x : ℕ} (hx : x ∈ replicate m 0) : x = 0 := List.eq_of_mem_replicate hx
  have h00 (hab : [a, b] <+ replicate m 0) : False := by
    rw [hz (hab.subset (by simp) : a ∈ _), hz (hab.subset (by simp) : b ∈ _)] at hbad
    simp [Bad] at hbad
  rcases (triple_append a b c _ r).mp hs with h' | ⟨h', -⟩ | ⟨ha, h'⟩ | h'
  · exact h00 ((List.sublist_append_left [a, b] [c]).trans h')
  · exact h00 h'
  · rw [hz ha] at hbad
    exact h (h'.cons_cons 0) hbad
  · exact h (h'.cons 0) hbad

/-- Membership in `W` of a word with `m ≥ 1` leading zeros. -/
private theorem replicate_append_mem_iff {m : ℕ} (hm : 1 ≤ m) (r : List ℕ) :
    replicate m 0 ++ r ∈ WA (m + r.length) ↔ BoundR m 0 r ∧ Avoid (0 :: r) := by
  rw [mem_WA_iff, avoid_replicate_zero hm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 m, replicate_succ, cons_append, iwas_zero_cons_iff,
    boundR_replicate_zero, Nat.add_comm 1 m]
  have hlen : (0 :: (replicate m 0 ++ r)).length = m + 1 + r.length := by simp; omega
  simp only [hlen, true_and]

/-- In a word of `W` that starts with zeros followed by a positive entry, all entries after the
zeros are distinct. -/
private theorem nodup_of_avoid {r : List ℕ} (hav : Avoid (0 :: r))
    (hhead : ∀ h : r ≠ [], r.head h ≠ 0) : r.Nodup := by
  rw [List.nodup_iff_sublist]
  intro y hy
  rcases Nat.eq_zero_or_pos y with rfl | hpos
  · obtain ⟨h, t, rfl⟩ : ∃ h t, r = h :: t := by
      cases r with
      | nil => simp at hy
      | cons h t => exact ⟨h, t, rfl⟩
    have hh : h ≠ 0 := hhead (by simp)
    have ht : [0, 0] <+ t := by
      rcases List.sublist_cons_iff.mp hy with h' | ⟨r', he, hr'⟩
      · exact h'
      · simp only [cons.injEq] at he
        exact absurd he.1.symm hh
    exact hav ((ht.cons_cons h).cons 0) (Or.inr ⟨by omega, by omega⟩)
  · exact hav (hy.cons_cons 0) (Or.inl ⟨hpos, rfl⟩)

/-- Putting an entry `a ≤ 1` before a word that avoids the patterns and has distinct entries
gives a word that avoids the patterns. -/
private theorem avoid_cons_of_nodup {a : ℕ} {L : List ℕ} (ha : a ≤ 1) (hL : Avoid L)
    (hn : L.Nodup) : Avoid (a :: L) := by
  intro x b c hs hbad
  rcases List.sublist_cons_iff.mp hs with h | ⟨r, he, hr⟩
  · exact hL h hbad
  · simp only [cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain rfl : b = c := by unfold Bad at hbad; omega
    exact List.nodup_iff_sublist.mp hn b hr

/-- For a word `r` that does not start with `0`, the word `0 :: r` avoids the patterns exactly
when `r` avoids them and has distinct entries. -/
private theorem avoid_zero_cons_iff {r : List ℕ} (hh : ∀ h : r ≠ [], r.head h ≠ 0) :
    Avoid (0 :: r) ↔ Avoid r ∧ r.Nodup :=
  ⟨fun h => ⟨h.sublist (List.sublist_cons_self 0 r), nodup_of_avoid h hh⟩,
    fun h => avoid_cons_of_nodup (Nat.zero_le 1) h.1 h.2⟩

private def inc (u : ℕ) : ℕ := if u = 0 then 0 else u + 1

private theorem inc_le_iff (x b : ℕ) : inc x ≤ b + 1 ↔ x ≤ b := by
  unfold inc; split_ifs <;> omega

/-- A map `f` with `f x ≤ b + 1 ↔ x ≤ b` for all `x` and `b`, such as `inc` or the successor map,
is strictly increasing. -/
private theorem strictMono_of_le_iff {f : ℕ → ℕ} (hf : ∀ x b, f x ≤ b + 1 ↔ x ≤ b) :
    StrictMono f := by
  intro a b hab
  have h1 := (hf a (b - 1)).mpr (by omega)
  have h2 := mt (hf b (b - 1)).mp (by omega)
  omega

private theorem inc_strictMono : StrictMono inc := strictMono_of_le_iff inc_le_iff

/-- Let `f` satisfy `f x ≤ b + 1 ↔ x ≤ b` for all `x` and `b`, and suppose that, if `r` is
nonempty, `p'` is at most the first entry of `r.map f` exactly when `p` is at most the first entry
of `r`. Then `r.map f`, read after `p'`, satisfies the weak ascent bound `b + 1` exactly when `r`,
read after `p`, satisfies the bound `b`. -/
private theorem boundR_map {f : ℕ → ℕ} (hf : ∀ x b, f x ≤ b + 1 ↔ x ≤ b) :
    ∀ {r : List ℕ} {b p p' : ℕ}, (∀ h : r ≠ [], (p' ≤ f (r.head h) ↔ p ≤ r.head h)) →
      (BoundR (b + 1) p' (r.map f) ↔ BoundR b p r)
  | [], _, _, _, _ => Iff.rfl
  | x :: t, b, p, p', h => by
    have hx : p' ≤ f x ↔ p ≤ x := h (by simp)
    rw [map_cons, BoundR, BoundR, hf, Nat.add_right_comm,
      boundR_map hf (fun _ => (strictMono_of_le_iff hf).le_iff_le)]
    simp only [hx]

/-- Let `f` satisfy `f x ≤ b + 1 ↔ x ≤ b` for all `x` and `b`, let `r` not start with `0`, and let
`p` be at most the first entry of `r.map f` if `r` is nonempty. Then `r.map f`, read after `p`,
satisfies the weak ascent bound `m + 1`, avoids the patterns and has distinct entries exactly when
`r`, read after `0`, satisfies the bound `m` and `0 :: r` avoids the patterns. -/
private theorem boundR_avoid_map {f : ℕ → ℕ} (hf : ∀ x b, f x ≤ b + 1 ↔ x ≤ b) {m p : ℕ}
    {r : List ℕ} (hh : ∀ h : r ≠ [], r.head h ≠ 0) (hp : ∀ h : r ≠ [], p ≤ f (r.head h)) :
    (BoundR (m + 1) p (r.map f) ∧ Avoid (r.map f) ∧ (r.map f).Nodup) ↔
      BoundR m 0 r ∧ Avoid (0 :: r) := by
  have hs := strictMono_of_le_iff hf
  rw [boundR_map hf (p := 0) (fun h => by simp [hp h]), avoid_map hs,
    List.nodup_map_iff hs.injective, avoid_zero_cons_iff hh]

private theorem finite_bounded_lists (n B : ℕ) :
    {l : List ℕ | l.length ≤ n ∧ ∀ x ∈ l, x ≤ B}.Finite := by
  apply ((List.finite_length_le (Fin (B + 1)) n).image (List.map Fin.val)).subset
  rintro l ⟨hl, hB⟩
  refine ⟨l.pmap (fun x hx => (⟨x, Nat.lt_succ_of_le hx⟩ : Fin (B + 1))) hB, ?_, ?_⟩
  · simpa using hl
  · simp [List.map_pmap]

private theorem wasc_zero_cons_map {f : ℕ → ℕ} (hf : StrictMono f) (r : List ℕ) :
    wasc (0 :: r.map f) = wasc (0 :: r) := by
  rcases eq_or_ne r [] with rfl | hr
  · rfl
  · rw [wasc_zero_cons (by simpa using hr), wasc_zero_cons hr, wasc_map hf]

/-- Canonical description of a word of `W`: `m ≥ 1` zeros followed by `r`, which does not
start with `0`. -/
private def Good (m : ℕ) (r : List ℕ) : Prop :=
  1 ≤ m ∧ (∀ h : r ≠ [], r.head h ≠ 0) ∧ BoundR m 0 r ∧ Avoid (0 :: r)

/-- Canonical pairs with `L` weak ascents and `k` descents; the flag says whether `0` occurs
after the leading zeros. -/
private def PS (L k : ℕ) (z : Bool) : Set (ℕ × List ℕ) :=
  {q | Good q.1 q.2 ∧ q.1 - 1 + wasc (0 :: q.2) = L ∧ desc q.2 = k ∧ (0 ∈ q.2 ↔ z = true)}

/-- The value `1` is skipped. -/
private def opA (q : ℕ × List ℕ) : ℕ × List ℕ := (q.1 + 1, q.2.map inc)
/-- The value `1` is the first positive entry, and is not a descent top. -/
private def opB (q : ℕ × List ℕ) : ℕ × List ℕ := (q.1, 1 :: q.2.map inc)
/-- The value `1` is the first descent bottom. -/
private def opC (q : ℕ × List ℕ) : ℕ × List ℕ := (q.1 + 1, q.2.map (· + 1))
/-- The value `1` is the first positive entry and the first descent top, followed by `0`. -/
private def opD (q : ℕ × List ℕ) : ℕ × List ℕ := (q.1, 1 :: 0 :: q.2.map (· + 1))

private theorem inc_eq_zero_iff (x : ℕ) : inc x = 0 ↔ x = 0 := by
  unfold inc; split_ifs with h <;> simp [h]

private theorem inc_ne_one (x : ℕ) : inc x ≠ 1 := by unfold inc; split_ifs <;> omega

private theorem wasc_one_cons_map_inc {r : List ℕ} (hh : ∀ h : r ≠ [], r.head h ≠ 0) :
    wasc (1 :: r.map inc) = wasc (0 :: r) := by
  cases r with
  | nil => rfl
  | cons x t =>
    have hx : 1 ≤ inc x := Nat.pos_of_ne_zero (mt (inc_eq_zero_iff x).mp (hh (by simp)))
    rw [wasc_cons_of_le (by simp) (by simpa using hx), wasc_map inc_strictMono,
      wasc_zero_cons (by simp)]

private theorem mem_PS {L k : ℕ} {z : Bool} {m : ℕ} {r : List ℕ} :
    (m, r) ∈ PS L k z ↔ Good m r ∧ m - 1 + wasc (0 :: r) = L ∧ desc r = k ∧
      (0 ∈ r ↔ z = true) := Iff.rfl

/-- Let `f` satisfy `f x ≤ b + 1 ↔ x ≤ b` for all `x` and `b`, let `r` not start with `0`, and
suppose that `z'` says whether `0` occurs in `r.map f` exactly when `z` says whether `0` occurs in
`r`. Then `(m + 1, r.map f)` is a canonical pair with `L + 1` weak ascents, `k` descents and flag
`z'` exactly when `(m, r)` is one with `L` weak ascents, `k` descents and flag `z`. -/
private theorem map_mem_PS_iff {f : ℕ → ℕ} (hf : ∀ x b, f x ≤ b + 1 ↔ x ≤ b) {L k m : ℕ}
    {z z' : Bool} {r : List ℕ} (hh : ∀ h : r ≠ [], r.head h ≠ 0)
    (hz : (0 ∈ r.map f ↔ z' = true) ↔ (0 ∈ r ↔ z = true)) :
    (m + 1, r.map f) ∈ PS (L + 1) k z' ↔ (m, r) ∈ PS L k z := by
  have hs := strictMono_of_le_iff hf
  have hh' : ∀ h : r.map f ≠ [], (r.map f).head h ≠ 0 := fun h => by
    rw [List.head_map]
    have h0 := hh (by simpa using h)
    have := mt (hf (r.head (by simpa using h)) 0).mp (by omega)
    omega
  have hm (hb : BoundR m 0 r) (hL : m + wasc (0 :: r) = L + 1) : 1 ≤ m := by
    cases r with
    | nil => simp [wordWeakAscents] at hL; omega
    | cons x t => exact (Nat.pos_of_ne_zero (hh (by simp))).trans_le hb.1
  rw [mem_PS, mem_PS, Good, Good, avoid_zero_cons_iff hh',
    boundR_avoid_map hf hh (fun _ => Nat.zero_le _), wasc_zero_cons_map hs, desc_map hs, hz]
  constructor
  · rintro ⟨⟨-, -, hb, hav⟩, hL, hk⟩
    have := hm hb (by omega)
    exact ⟨⟨this, hh, hb, hav⟩, by omega, hk⟩
  · rintro ⟨⟨hm, -, hb⟩, hL, hk⟩
    exact ⟨⟨by omega, hh', hb⟩, by omega, hk⟩

/-- `opA q` is a canonical pair with `L + 1` weak ascents, `k` descents and flag `z` exactly when
`q` is one with `L` weak ascents, `k` descents and flag `z`. -/
private theorem opA_mem_iff {L k : ℕ} {z : Bool} {q : ℕ × List ℕ} :
    opA q ∈ PS (L + 1) k z ↔ q ∈ PS L k z := by
  have key (hh : ∀ h : q.2 ≠ [], q.2.head h ≠ 0) : opA q ∈ PS (L + 1) k z ↔ q ∈ PS L k z :=
    map_mem_PS_iff inc_le_iff hh (by simp [inc_eq_zero_iff])
  refine ⟨fun h => (key fun hr e => h.1.2.1 (by simpa [opA] using hr) ?_).mp h,
    fun h => (key h.1.2.1).mpr h⟩
  simp [opA, inc_eq_zero_iff, e]

/-- If `r` contains `0` but does not start with it, then `opC (m, r)` is a canonical pair with
`L + 1` weak ascents, `k` descents and flag off exactly when `(m, r)` is one with `L` weak ascents,
`k` descents and flag on. -/
private theorem opC_mem_iff {L k m : ℕ} {r : List ℕ} (hh : ∀ h : r ≠ [], r.head h ≠ 0)
    (h0 : 0 ∈ r) : opC (m, r) ∈ PS (L + 1) k false ↔ (m, r) ∈ PS L k true :=
  map_mem_PS_iff (fun _ _ => Nat.succ_le_succ_iff) hh (by simp [h0])

/-- The word `1 :: s` is canonical after `m` zeros exactly when `m ≥ 1`, the word `s`, read after
`1`, satisfies the weak ascent bound `m + 1`, avoids the patterns and has distinct entries, and
`1` does not occur in `s`. -/
private theorem good_one_cons_iff {m : ℕ} {s : List ℕ} :
    Good m (1 :: s) ↔ 1 ≤ m ∧ (BoundR (m + 1) 1 s ∧ Avoid s ∧ s.Nodup) ∧ 1 ∉ s := by
  rw [Good, avoid_zero_cons_iff (by simp), List.nodup_cons]
  constructor
  · rintro ⟨hm, -, ⟨-, hb⟩, hav, h1, hn⟩
    exact ⟨hm, ⟨hb, hav.sublist (List.sublist_cons_self 1 s), hn⟩, h1⟩
  · rintro ⟨hm, ⟨hb, hav, hn⟩, h1⟩
    exact ⟨hm, by simp, ⟨hm, hb⟩, avoid_cons_of_nodup le_rfl hav hn, h1, hn⟩

/-- If `r` does not start with `0`, then `opB (m, r)` is a canonical pair with `L + 1` weak ascents,
`k` descents and flag `z` exactly when `(m, r)` is one with `L` weak ascents, `k` descents and flag
`z`. -/
private theorem opB_mem_iff {L k m : ℕ} {z : Bool} {r : List ℕ}
    (hh : ∀ h : r ≠ [], r.head h ≠ 0) :
    opB (m, r) ∈ PS (L + 1) k z ↔ (m, r) ∈ PS L k z := by
  have h1 : 1 ∉ r.map inc := by simp [inc_ne_one]
  have h0 : 0 ∈ 1 :: r.map inc ↔ 0 ∈ r := by simp [inc_eq_zero_iff]
  have hw := wasc_one_cons_map_inc hh
  rw [opB, mem_PS, mem_PS, good_one_cons_iff, Good, boundR_avoid_map inc_le_iff hh (fun h =>
      Nat.pos_of_ne_zero (mt (inc_eq_zero_iff _).mp (hh h))), wasc_zero_cons (by simp), hw,
    desc_congr hw (by simp), desc_zero_cons, h0]
  constructor
  · rintro ⟨⟨hm, hb, -⟩, hL, hk⟩
    exact ⟨⟨hm, hh, hb⟩, by omega, hk⟩
  · rintro ⟨⟨hm, -, hb⟩, hL, hk⟩
    exact ⟨⟨hm, hb, h1⟩, by omega, hk⟩

/-- If `r` does not start with `0`, then `opD (m, r)` is a canonical pair with `L + 1` weak ascents,
`k + 1` descents and flag on exactly when `(m, r)` is one with `L` weak ascents, `k` descents and
flag off. -/
private theorem opD_mem_iff {L k m : ℕ} {r : List ℕ} (hh : ∀ h : r ≠ [], r.head h ≠ 0) :
    opD (m, r) ∈ PS (L + 1) (k + 1) true ↔ (m, r) ∈ PS L k false := by
  have hf (x b : ℕ) : x + 1 ≤ b + 1 ↔ x ≤ b := Nat.succ_le_succ_iff
  have hs := strictMono_of_le_iff hf
  have key := boundR_avoid_map (m := m) (p := 0) hf hh (fun _ => Nat.zero_le _)
  have hb : (BoundR (m + 1) 1 (0 :: r.map (· + 1)) ∧ Avoid (0 :: r.map (· + 1)) ∧
      (0 :: r.map (· + 1)).Nodup) ↔ BoundR m 0 r ∧ Avoid (0 :: r) := by
    rw [← key, avoid_zero_cons_iff (by simp), List.nodup_cons, BoundR]
    simp
  have h1 : 1 ∉ 0 :: r.map (· + 1) ↔ (0 ∈ r ↔ false = true) := by simp
  have hw : wasc (0 :: 1 :: 0 :: r.map (· + 1)) = wasc (0 :: r) + 1 := by
    rw [wasc_zero_cons (by simp), wasc_cons_cons, wasc_zero_cons_map hs]
    simp
  have hd : desc (1 :: 0 :: r.map (· + 1)) = desc r + 1 := by
    rw [desc_cons_cons, desc_zero_cons, desc_map hs, Nat.add_comm]
    rfl
  rw [opD, mem_PS, mem_PS, good_one_cons_iff, hb, h1, Good, hw, hd]
  constructor
  · rintro ⟨⟨hm, hr, hz⟩, hL, hk, -⟩
    exact ⟨⟨hm, hh, hr⟩, by omega, by omega, hz⟩
  · rintro ⟨⟨hm, -, hr⟩, hL, hk, hz⟩
    exact ⟨⟨hm, hr, hz⟩, by omega, by omega, by simp⟩

private theorem pair_sublist_of_mem {a b : ℕ} :
    ∀ {l : List ℕ}, a ∈ l → b ∈ l → a ≠ b → [a, b] <+ l ∨ [b, a] <+ l
  | [], ha, _, _ => by simp at ha
  | x :: l, ha, hb, hab => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ l := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      exact Or.inl ((List.singleton_sublist.mpr hb').cons_cons a)
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact Or.inr ((List.singleton_sublist.mpr ha').cons_cons b)
    rcases pair_sublist_of_mem ha' hb' hab with h | h
    · exact Or.inl (h.cons x)
    · exact Or.inr (h.cons x)

private theorem not_mem_zero_of_desc_eq_zero :
    ∀ {r : List ℕ}, (∀ h : r ≠ [], r.head h ≠ 0) → desc r = 0 → 0 ∉ r
  | [], _, _ => by simp
  | [a], hh, _ => by
    have := hh (by simp)
    simp only [head_cons] at this
    simpa [eq_comm] using this
  | a :: b :: t, hh, hd => by
    have ha := hh (by simp)
    simp only [head_cons] at ha
    rw [desc_cons_cons] at hd
    have hba : ¬ b < a := by
      intro h
      rw [ite_eq_left h] at hd
      omega
    rw [ite_eq_right hba, Nat.zero_add] at hd
    have ih := not_mem_zero_of_desc_eq_zero (r := b :: t) (fun _ => by simp; omega) hd
    rw [List.mem_cons]
    rintro (h | h)
    · exact ha h.symm
    · exact ih h

/-- If `f (x - 1) = x` for every entry `x` of a word, the word is the image of a word under
`f`. -/
private theorem exists_map_eq {f : ℕ → ℕ} {l : List ℕ} (h : ∀ x ∈ l, f (x - 1) = x) :
    ∃ l' : List ℕ, l'.map f = l :=
  ⟨l.map (· - 1), by rw [List.map_map]; exact (List.map_congr_left h).trans (List.map_id l)⟩

private theorem exists_map_inc {l : List ℕ} (h : 1 ∉ l) : ∃ l' : List ℕ, l'.map inc = l :=
  exists_map_eq fun x hx => by
    have : x ≠ 1 := fun e => h (e ▸ hx)
    unfold inc; split_ifs <;> omega

private theorem exists_map_succ {l : List ℕ} (h : 0 ∉ l) :
    ∃ l' : List ℕ, l'.map (· + 1) = l :=
  exists_map_eq fun _ hx => Nat.succ_pred (fun e => h (e ▸ hx))

/-- Case `A`: the value `1` does not occur in the word of a pair with `L + 1` weak ascents. The
pair comes by `opA` from one with `L` weak ascents, as many descents and the same flag. -/
private theorem back_A {L k : ℕ} {z : Bool} {m : ℕ} {r : List ℕ}
    (hq : (m, r) ∈ PS (L + 1) k z) (h1 : 1 ∉ r) : (m, r) ∈ opA '' PS L k z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq.1.1
  obtain ⟨r, rfl⟩ := exists_map_inc h1
  exact ⟨(m, r), opA_mem_iff.mp hq, rfl⟩

/-- Case `B`: the value `1` is the first positive entry of a pair with `L + 1` weak ascents,
followed by a positive entry or by nothing. The pair comes by `opB` from one with `L` weak ascents,
as many descents and the same flag. -/
private theorem back_B {L k : ℕ} {z : Bool} {m : ℕ} {r : List ℕ}
    (hq : (m, 1 :: r) ∈ PS (L + 1) k z) (h0 : ∀ h : r ≠ [], r.head h ≠ 0) :
    (m, 1 :: r) ∈ opB '' PS L k z := by
  obtain ⟨r, rfl⟩ := exists_map_inc (good_one_cons_iff.mp hq.1).2.2
  refine ⟨(m, r), (opB_mem_iff fun h e => h0 (by simpa using h) ?_).mp hq, rfl⟩
  rw [List.head_map, e]
  rfl

/-- Case `C`: the word of a pair with `L + 1` weak ascents and flag off contains the value `1` but
does not start with it, so `1` is the first descent bottom. The pair comes by `opC` from one with
`L` weak ascents, as many descents and flag on. -/
private theorem back_C {L k : ℕ} {m : ℕ} {r : List ℕ}
    (hq : (m, r) ∈ PS (L + 1) k false) (h1 : 1 ∈ r) (hh1 : ∀ h : r ≠ [], r.head h ≠ 1) :
    (m, r) ∈ opC '' PS L k true := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq.1.1
  obtain ⟨r, rfl⟩ := exists_map_succ (by simpa using hq.2.2.2)
  refine ⟨(m, r), (opC_mem_iff (fun h e => hh1 (by simpa using h) ?_) ?_).mp hq, rfl⟩
  · rw [List.head_map, e]
  · simpa using h1

/-- Case `D`: the value `1` is the first positive entry and a descent top, followed by `0`, in a
pair with `L + 1` weak ascents, `k + 1` descents and flag on. The pair comes by `opD` from one with
`L` weak ascents, `k` descents and flag off. -/
private theorem back_D {L k : ℕ} {m : ℕ} {r : List ℕ}
    (hq : (m, 1 :: 0 :: r) ∈ PS (L + 1) (k + 1) true) :
    (m, 1 :: 0 :: r) ∈ opD '' PS L k false := by
  obtain ⟨-, ⟨-, -, hn⟩, h1⟩ := good_one_cons_iff.mp hq.1
  obtain ⟨r, rfl⟩ := exists_map_succ (List.nodup_cons.mp hn).1
  refine ⟨(m, r), (opD_mem_iff fun h e => h1 ?_).mp hq, rfl⟩
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨0, e ▸ List.head_mem h, rfl⟩)

/-- With a zero after the leading zeros, the value `1` cannot be a descent bottom. -/
private theorem not_C_of_true {L k : ℕ} {m : ℕ} {r : List ℕ}
    (hq : (m, r) ∈ PS L k true) (h1 : 1 ∈ r) (hh1 : ∀ h : r ≠ [], r.head h ≠ 1) : False := by
  obtain ⟨⟨-, hh, -, hav⟩, -, -, hz⟩ := hq
  simp only [iff_true] at hz
  obtain ⟨x, t, rfl⟩ : ∃ x t, r = x :: t := by
    cases r with
    | nil => simp at h1
    | cons x t => exact ⟨x, t, rfl⟩
  have hx0 : x ≠ 0 := hh (by simp)
  have hx1 : x ≠ 1 := hh1 (by simp)
  have h0t : 0 ∈ t := (List.mem_cons.mp hz).resolve_left (Ne.symm hx0)
  have h1t : 1 ∈ t := (List.mem_cons.mp h1).resolve_left (Ne.symm hx1)
  rcases pair_sublist_of_mem h0t h1t (by omega) with h | h
  · exact hav ((h.cons_cons x).cons 0) (Or.inr ⟨by omega, by omega⟩)
  · exact hav ((h.cons_cons x).cons 0) (Or.inr ⟨by omega, by omega⟩)

private theorem eq_one_cons_of_head {r : List ℕ} (hne : r ≠ []) (hh : r.head hne = 1) :
    ∃ r', r = 1 :: r' := by
  cases r with
  | nil => exact absurd rfl hne
  | cons x t =>
    simp only [head_cons] at hh
    exact ⟨t, by rw [hh]⟩

private theorem PS_succ_false (L k : ℕ) :
    PS (L + 1) k false = opA '' PS L k false ∪ opB '' PS L k false ∪ opC '' PS L k true := by
  ext ⟨m, r⟩
  constructor
  · intro hq
    by_cases h1 : 1 ∈ r
    · by_cases hh : ∃ h : r ≠ [], r.head h = 1
      · obtain ⟨hne, hh1⟩ := hh
        obtain ⟨r', rfl⟩ := eq_one_cons_of_head hne hh1
        refine Or.inl (Or.inr (back_B hq fun h e => ?_))
        have hz := hq.2.2.2
        simp only [Bool.false_eq_true, iff_false, List.mem_cons] at hz
        exact hz (Or.inr (e ▸ List.head_mem h))
      · exact Or.inr (back_C hq h1 (not_exists.mp hh))
    · exact Or.inl (Or.inl (back_A hq h1))
  · rintro ((⟨q, hq, he⟩ | ⟨q, hq, he⟩) | ⟨q, hq, he⟩) <;> rw [← he]
    · exact opA_mem_iff.mpr hq
    · exact (opB_mem_iff hq.1.2.1).mpr hq
    · exact (opC_mem_iff hq.1.2.1 (hq.2.2.2.mpr rfl)).mpr hq

private theorem PS_succ_true (L k : ℕ) :
    PS (L + 1) (k + 1) true =
      opA '' PS L (k + 1) true ∪ opB '' PS L (k + 1) true ∪ opD '' PS L k false := by
  ext ⟨m, r⟩
  constructor
  · intro hq
    by_cases h1 : 1 ∈ r
    · by_cases hh : ∃ h : r ≠ [], r.head h = 1
      · obtain ⟨hne, hh1⟩ := hh
        obtain ⟨r', rfl⟩ := eq_one_cons_of_head hne hh1
        by_cases hz : ∃ r'', r' = 0 :: r''
        · obtain ⟨r'', rfl⟩ := hz
          exact Or.inr (back_D hq)
        · refine Or.inl (Or.inr (back_B hq fun h e => hz ?_))
          cases r' with
          | nil => exact absurd rfl h
          | cons x t =>
            simp only [head_cons] at e
            exact ⟨t, by rw [e]⟩
      · exact (not_C_of_true hq h1 (not_exists.mp hh)).elim
    · exact Or.inl (Or.inl (back_A hq h1))
  · rintro ((⟨q, hq, he⟩ | ⟨q, hq, he⟩) | ⟨q, hq, he⟩) <;> rw [← he]
    · exact opA_mem_iff.mpr hq
    · exact (opB_mem_iff hq.1.2.1).mpr hq
    · exact (opD_mem_iff hq.1.2.1).mpr hq

private theorem PS_zero_true (L : ℕ) : PS L 0 true = ∅ := by
  ext ⟨m, r⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hq
  rw [mem_PS] at hq
  obtain ⟨⟨-, hh, -, -⟩, -, hk, hz⟩ := hq
  exact not_mem_zero_of_desc_eq_zero hh hk (hz.mpr rfl)

private theorem mem_PS_zero {k : ℕ} {z : Bool} {q : ℕ × List ℕ} (hq : q ∈ PS 0 k z) :
    q = (1, []) ∧ k = 0 ∧ z = false := by
  obtain ⟨m, r⟩ := q
  rw [mem_PS] at hq
  obtain ⟨⟨hm, -, -, -⟩, hL, hk, hz⟩ := hq
  have hr : r = [] := by
    by_contra hr
    rw [wasc_zero_cons hr] at hL
    omega
  subst hr
  refine ⟨by simp only [Prod.mk.injEq, and_true]; omega, by simpa [desc] using hk.symm, ?_⟩
  cases z
  · rfl
  · simp at hz

private theorem one_nil_mem_PS : ((1 : ℕ), ([] : List ℕ)) ∈ PS 0 0 false := by
  rw [mem_PS]
  refine ⟨⟨le_rfl, fun h => absurd rfl h, trivial, fun a b c hs => ?_⟩, rfl, rfl, by simp⟩
  exact absurd hs.length_le (by simp)

private theorem wasc_le_length (l : List ℕ) : wasc l ≤ l.length - 1 := by
  have := wasc_add_desc l
  omega

private theorem length_eq_wasc_add_desc (r : List ℕ) : r.length = wasc (0 :: r) + desc r := by
  have := wasc_add_desc (0 :: r)
  rw [desc_zero_cons] at this
  simpa using this.symm

private theorem PS_subset_box (L k : ℕ) (z : Bool) :
    PS L k z ⊆ {i | i ≤ L + 1} ×ˢ
      {l : List ℕ | l.length ≤ L + k ∧ ∀ x ∈ l, x ≤ 2 * L + k + 1} := by
  rintro ⟨m, r⟩ hq
  rw [mem_PS] at hq
  obtain ⟨⟨hm, -, hb, -⟩, hL, hk, -⟩ := hq
  have hlen := length_eq_wasc_add_desc r
  simp only [Set.mem_prod, Set.mem_ofPred_eq]
  refine ⟨by omega, by omega, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have h1 := (boundR_iff m 0 r).mp hb j hj
  have h2 := wasc_le_length (0 :: r.take j)
  simp only [length_cons, length_take] at h2
  omega

private theorem PS_finite (L k : ℕ) (z : Bool) : (PS L k z).Finite :=
  ((Set.finite_le_nat _).prod (finite_bounded_lists _ _)).subset (PS_subset_box L k z)

private theorem opA_injective : Function.Injective opA :=
  Nat.succ_injective.prodMap (List.map_injective_iff.mpr inc_strictMono.injective)

private theorem opB_injective : Function.Injective opB :=
  Function.injective_id.prodMap
    (List.cons_injective.comp (List.map_injective_iff.mpr inc_strictMono.injective))

private theorem opC_injective : Function.Injective opC :=
  Nat.succ_injective.prodMap (List.map_injective_iff.mpr Nat.succ_injective)

private theorem opD_injective : Function.Injective opD :=
  Function.injective_id.prodMap (List.cons_injective.comp
    (List.cons_injective.comp (List.map_injective_iff.mpr Nat.succ_injective)))

private theorem one_not_mem_opA (q : ℕ × List ℕ) : 1 ∉ (opA q).2 := by
  simp only [opA, List.mem_map, not_exists, not_and]
  exact fun x _ => inc_ne_one x

private theorem disjoint_A_true (S : Set (ℕ × List ℕ)) {T : Set (ℕ × List ℕ)}
    (f : ℕ × List ℕ → ℕ × List ℕ) (hf : ∀ q ∈ T, 1 ∈ (f q).2) :
    Disjoint (opA '' S) (f '' T) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, -, rfl⟩ ⟨q', hq', he⟩
  apply one_not_mem_opA q
  rw [← he]
  exact hf q' hq'

private theorem disjoint_B_C {L k : ℕ} (S : Set (ℕ × List ℕ)) :
    Disjoint (opB '' S) (opC '' PS L k true) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, -, rfl⟩ ⟨⟨m, r⟩, hq', he⟩
  cases r with
  | nil => simp [opB, opC] at he
  | cons x t =>
    have hx : x ≠ 0 := hq'.1.2.1 (by simp)
    simp only [opB, opC, List.map_cons, Prod.mk.injEq, cons.injEq] at he
    omega

private theorem disjoint_B_D {L k : ℕ} (T : Set (ℕ × List ℕ)) :
    Disjoint (opB '' PS L (k + 1) true) (opD '' T) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨m, r⟩, hq, rfl⟩ ⟨q', -, he⟩
  cases r with
  | nil => simp [opB, opD] at he
  | cons x t =>
    have hx : x ≠ 0 := hq.1.2.1 (by simp)
    simp only [opB, opD, List.map_cons, Prod.mk.injEq, cons.injEq, true_and] at he
    exact hx ((inc_eq_zero_iff x).mp he.2.1.symm)

/-- Let `S` and `T` be finite and let `f` be injective, with `1` in the word of `f q` for every
`q ∈ T` and with the images of `S` under `opB` and of `T` under `f` disjoint. Then the images of
`S` under `opA` and `opB` and of `T` under `f` have `2 * S.ncard + T.ncard` elements in all. -/
private theorem ncard_images {S T : Set (ℕ × List ℕ)} (hS : S.Finite) (hT : T.Finite)
    {f : ℕ × List ℕ → ℕ × List ℕ} (hf : Function.Injective f) (h1 : ∀ q ∈ T, 1 ∈ (f q).2)
    (hd : Disjoint (opB '' S) (f '' T)) :
    (opA '' S ∪ opB '' S ∪ f '' T).ncard = 2 * S.ncard + T.ncard := by
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨disjoint_A_true S f h1, hd⟩)
      ((hS.image _).union (hS.image _)) (hT.image _),
    Set.ncard_union_eq (disjoint_A_true S opB fun q _ => by simp [opB]) (hS.image _) (hS.image _),
    Set.ncard_image_of_injective _ opA_injective, Set.ncard_image_of_injective _ opB_injective,
    Set.ncard_image_of_injective _ hf]
  ring

private theorem ncard_PS_succ_false (L k : ℕ) :
    (PS (L + 1) k false).ncard = 2 * (PS L k false).ncard + (PS L k true).ncard := by
  rw [PS_succ_false]
  exact ncard_images (PS_finite _ _ _) (PS_finite _ _ _) opC_injective
    (fun q hq => List.mem_map.mpr ⟨0, hq.2.2.2.mpr rfl, rfl⟩) (disjoint_B_C _)

private theorem ncard_PS_succ_true (L k : ℕ) :
    (PS (L + 1) (k + 1) true).ncard =
      2 * (PS L (k + 1) true).ncard + (PS L k false).ncard := by
  rw [PS_succ_true]
  exact ncard_images (PS_finite _ _ _) (PS_finite _ _ _) opD_injective
    (fun q _ => by simp [opD]) (disjoint_B_D _)

private theorem choose_pow_step (L j : ℕ) :
    (L + 1).choose (j + 1) * 2 ^ (L + 1 - (j + 1)) =
      2 * (L.choose (j + 1) * 2 ^ (L - (j + 1))) + L.choose j * 2 ^ (L - j) := by
  rw [Nat.choose_succ_succ', show L + 1 - (j + 1) = L - j by omega]
  rcases Nat.lt_or_ge L (j + 1) with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    ring
  · rw [show L - j = (L - (j + 1)) + 1 by omega, pow_succ]
    ring

private theorem PS_zero_succ (k : ℕ) (z : Bool) : PS 0 (k + 1) z = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hq => absurd (mem_PS_zero hq).2.1 (by omega)

private theorem ncard_PS (L : ℕ) : ∀ k : ℕ,
    (PS L k false).ncard = L.choose (2 * k) * 2 ^ (L - 2 * k) ∧
      (PS L (k + 1) true).ncard = L.choose (2 * k + 1) * 2 ^ (L - (2 * k + 1)) := by
  induction L with
  | zero =>
    intro k
    refine ⟨?_, by rw [PS_zero_succ]; simp⟩
    cases k with
    | zero =>
      have : PS 0 0 false = {((1 : ℕ), ([] : List ℕ))} := by
        ext q
        constructor
        · intro hq
          exact (mem_PS_zero hq).1
        · rintro rfl
          exact one_nil_mem_PS
      rw [this]
      simp
    | succ k =>
      rw [PS_zero_succ, Set.ncard_empty, Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mul]
  | succ L ih =>
    intro k
    constructor
    · rw [ncard_PS_succ_false]
      cases k with
      | zero =>
        rw [PS_zero_true, Set.ncard_empty, (ih 0).1]
        simp [pow_succ]
        ring
      | succ k =>
        rw [(ih (k + 1)).1, (ih k).2, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
          choose_pow_step L (2 * k + 1)]
    · rw [ncard_PS_succ_true, (ih k).2, (ih k).1, choose_pow_step L (2 * k)]

private theorem exists_canonical : ∀ t : List ℕ, ∃ m r, 1 ≤ m ∧
    (∀ h : r ≠ [], r.head h ≠ 0) ∧ 0 :: t = replicate m 0 ++ r
  | [] => ⟨1, [], le_rfl, fun h => absurd rfl h, rfl⟩
  | x :: t => by
    by_cases hx : x = 0
    · subst hx
      obtain ⟨m, r, hm, hr, he⟩ := exists_canonical t
      exact ⟨m + 1, r, by omega, hr, by rw [he, replicate_succ, cons_append]⟩
    · exact ⟨1, x :: t, le_rfl, fun _ => hx, rfl⟩

private theorem canonical_unique : ∀ {m m' : ℕ} {r r' : List ℕ},
    (∀ h : r ≠ [], r.head h ≠ 0) → (∀ h : r' ≠ [], r'.head h ≠ 0) →
      replicate m 0 ++ r = replicate m' 0 ++ r' → m = m' ∧ r = r'
  | 0, 0, r, r', _, _, h => ⟨rfl, by simpa using h⟩
  | 0, m' + 1, r, r', hr, _, h => by
    simp only [replicate_succ, nil_append, cons_append, replicate_zero] at h
    subst h
    exact absurd rfl (hr (by simp))
  | m + 1, 0, r, r', _, hr', h => by
    simp only [replicate_succ, nil_append, cons_append, replicate_zero] at h
    subst h
    exact absurd rfl (hr' (by simp))
  | m + 1, m' + 1, r, r', hr, hr', h => by
    simp only [replicate_succ, cons_append, cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := canonical_unique hr hr' h
    exact ⟨by omega, h2⟩

private theorem wasc_replicate_zero_append : ∀ {m : ℕ}, 1 ≤ m → ∀ r : List ℕ,
    wasc (replicate m 0 ++ r) = m - 1 + wasc (0 :: r)
  | 0, hm, _ => absurd hm (by omega)
  | 1, _, r => by simp
  | m + 2, _, r => by
    rw [replicate_succ, cons_append, wasc_zero_cons (by simp),
      wasc_replicate_zero_append (m := m + 1) (by omega) r]
    omega

private theorem desc_replicate_zero_append : ∀ (m : ℕ) (r : List ℕ),
    desc (replicate m 0 ++ r) = desc r
  | 0, r => by simp
  | m + 1, r => by
    rw [replicate_succ, cons_append, desc_zero_cons, desc_replicate_zero_append m r]

/-- Reassemble a word from its leading zeros and the rest. -/
private def asm (q : ℕ × List ℕ) : List ℕ := replicate q.1 0 ++ q.2

private theorem asm_injOn (L k : ℕ) : Set.InjOn asm (PS L k false ∪ PS L k true) := by
  rintro ⟨m, r⟩ hq ⟨m', r'⟩ hq' he
  have hr : ∀ h : r ≠ [], r.head h ≠ 0 := by
    rcases hq with hq | hq <;> exact (mem_PS.mp hq).1.2.1
  have hr' : ∀ h : r' ≠ [], r'.head h ≠ 0 := by
    rcases hq' with hq' | hq' <;> exact (mem_PS.mp hq').1.2.1
  obtain ⟨h1, h2⟩ := canonical_unique hr hr' he
  exact Prod.ext h1 h2

private theorem PS_disjoint_flag (L k : ℕ) : Disjoint (PS L k false) (PS L k true) := by
  rw [Set.disjoint_left]
  rintro ⟨m, r⟩ hq hq'
  have h1 := (mem_PS.mp hq).2.2.2
  have h2 := (mem_PS.mp hq').2.2.2
  simp only [Bool.false_eq_true, iff_false, iff_true] at h1 h2
  exact h1 h2

private theorem WA_desc_eq_image {N k : ℕ} (hk : k + 1 ≤ N) :
    {v | v ∈ WA N ∧ desc v = k} = asm '' (PS (N - 1 - k) k false ∪ PS (N - 1 - k) k true) := by
  ext v
  constructor
  · rintro ⟨hv, hd⟩
    obtain ⟨t, rfl⟩ := eq_zero_cons_of_mem hv (by omega)
    obtain ⟨m, r, hm, hr, he⟩ := exists_canonical t
    rw [he] at hv hd
    have hlen : m + r.length = N := by
      have := (mem_WA_iff.mp hv).1
      simpa using this
    rw [← hlen, replicate_append_mem_iff hm] at hv
    have hw := length_eq_wasc_add_desc r
    rw [desc_replicate_zero_append] at hd
    have hmem : ∀ z : Bool, (0 ∈ r ↔ z = true) → (m, r) ∈ PS (N - 1 - k) k z := by
      intro z hz
      rw [mem_PS]
      exact ⟨⟨hm, hr, hv.1, hv.2⟩, by omega, hd, hz⟩
    refine ⟨(m, r), ?_, by rw [he]; rfl⟩
    by_cases h0 : 0 ∈ r
    · exact Or.inr (hmem true (by simpa using h0))
    · exact Or.inl (hmem false (by simpa using h0))
  · rintro ⟨⟨m, r⟩, hq, rfl⟩
    have hq' : Good m r ∧ m - 1 + wasc (0 :: r) = N - 1 - k ∧ desc r = k := by
      rcases hq with hq | hq <;> exact ⟨(mem_PS.mp hq).1, (mem_PS.mp hq).2.1, (mem_PS.mp hq).2.2.1⟩
    obtain ⟨⟨hm, -, hb, hav⟩, hL, hd⟩ := hq'
    have hlen := length_eq_wasc_add_desc r
    have hmN : m + r.length = N := by omega
    refine ⟨?_, ?_⟩
    · change replicate m 0 ++ r ∈ WA N
      rw [← hmN, replicate_append_mem_iff hm]
      exact ⟨hb, hav⟩
    · change desc (replicate m 0 ++ r) = k
      rw [desc_replicate_zero_append, hd]

/-- The number of words of `W` of length `N` with `k` descents. -/
private def dcount (N k : ℕ) : ℕ :=
  (N - 1 - k).choose (2 * k) * 2 ^ (N - 1 - k - 2 * k) +
    if k = 0 then 0 else (N - 1 - k).choose (2 * k - 1) * 2 ^ (N - 1 - k - (2 * k - 1))

private theorem ncard_WA_desc {N k : ℕ} (hk : k + 1 ≤ N) :
    {v | v ∈ WA N ∧ desc v = k}.ncard = dcount N k := by
  rw [WA_desc_eq_image hk, Set.InjOn.ncard_image (asm_injOn _ _),
    Set.ncard_union_eq (PS_disjoint_flag _ _) (PS_finite _ _ _) (PS_finite _ _ _),
    (ncard_PS _ k).1, dcount]
  congr 1
  cases k with
  | zero => simp [PS_zero_true]
  | succ k =>
    rw [(ncard_PS _ k).2]
    simp only [Nat.add_one_ne_zero, ite_false]
    congr 2

private theorem wasc_append_singleton_le (l : List ℕ) (x : ℕ) : wasc (l ++ [x]) ≤ wasc l + 1 := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l, a, rfl⟩
  · exact Nat.zero_le _
  · rw [List.concat_eq_append, List.append_assoc, singleton_append, wasc_append_pair]
    split_ifs <;> omega

private theorem wasc_take_le (l : List ℕ) (i : ℕ) : wasc (l.take i) ≤ wasc l := by
  conv_rhs => rw [← List.take_append_drop i l]
  exact wordWeakAscents_le_append _ _

private theorem take_succ_eq {v : List ℕ} {i : ℕ} (h : i < v.length) :
    v.take (i + 1) = v.take i ++ [v[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  rfl

/-- In a weak ascent sequence every entry is at most the number of weak ascents. -/
private theorem entry_le_wasc {v : List ℕ} (hv : IsWeakAscentSeq v) : ∀ x ∈ v, x ≤ wasc v := by
  have key : ∀ i (h : i < v.length), v[i] ≤ wasc (v.take (i + 1)) := by
    intro i
    induction i with
    | zero =>
      intro h
      rw [hv.1 h]
      exact Nat.zero_le _
    | succ i ih =>
      intro h
      have hb := hv.2 (i + 1) h
      have hprev := ih (by omega)
      have e : v.take (i + 1 + 1) = v.take i ++ [v[i], v[i + 1]] := by
        rw [take_succ_eq h, take_succ_eq (by omega : i < v.length), List.append_assoc]
        rfl
      rw [e, wasc_append_pair, ← take_succ_eq (by omega : i < v.length)]
      split_ifs with hle
      · omega
      · have := Nat.lt_of_not_le hle
        omega
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact (key i hi).trans (wasc_take_le v _)

private theorem iwas_take {w : List ℕ} (hw : IsWeakAscentSeq w) (i : ℕ) :
    IsWeakAscentSeq (w.take i) := by
  refine ⟨fun h => ?_, fun j h => ?_⟩
  · rw [List.getElem_take]
    exact hw.1 _
  · rw [List.getElem_take, List.take_take]
    have hj : j < i := by simp at h; omega
    rw [min_eq_left hj.le]
    exact hw.2 j (by simp at h; omega)

private theorem take_mem_WA {w : List ℕ} {n : ℕ} (hw : w ∈ WA n) {i : ℕ} (hi : i ≤ n) :
    w.take i ∈ WA i := by
  rw [mem_WA_iff] at hw ⊢
  exact ⟨by simp [hw.1, hi], iwas_take hw.2.1 i, hw.2.2.sublist (List.take_sublist i w)⟩

private theorem append_mem_WA {v : List ℕ} {N : ℕ} (hv : v ∈ WA N) (hN : 1 ≤ N) {x : ℕ}
    (hx : x ≤ wasc v + 1) (hbad : ∀ ⦃a b : ℕ⦄, [a, b] <+ v → ¬ Bad a b x) :
    v ++ [x] ∈ WA (N + 1) := by
  rw [mem_WA_iff] at hv ⊢
  obtain ⟨hlen, hiw, hav⟩ := hv
  refine ⟨by simp [hlen], ⟨fun h => ?_, fun i h => ?_⟩, ?_⟩
  · rw [List.getElem_append_left (by omega)]
    exact hiw.1 _
  · simp only [length_append, length_cons, length_nil] at h
    rcases Nat.lt_or_ge i v.length with hi | hi
    · rw [List.getElem_append_left hi, List.take_append_of_le_length hi.le]
      exact hiw.2 i hi
    · have hi' : i = v.length := by omega
      subst hi'
      rw [List.getElem_append_right le_rfl, List.take_left' rfl]
      simpa using hx
  · intro a b c hs
    rcases (triple_append a b c v [x]).mp hs with h | ⟨h, hc⟩ | ⟨-, h⟩ | h
    · exact hav h
    · exact List.mem_singleton.mp hc ▸ hbad h
    all_goals exact absurd h.length_le (by simp)

private theorem boundR_mono : ∀ {b b' p : ℕ} {t : List ℕ}, b ≤ b' → BoundR b p t → BoundR b' p t
  | _, _, _, [], _, _ => trivial
  | _, _, _, x :: t, hbb, ⟨hx, ht⟩ => ⟨hx.trans hbb, boundR_mono (by omega) ht⟩

private theorem replicate_zero_append_mem {v : List ℕ} {N : ℕ} (hv : v ∈ WA N) (hN : 1 ≤ N)
    (s : ℕ) : replicate s 0 ++ v ∈ WA (s + N) := by
  obtain ⟨t, rfl⟩ := eq_zero_cons_of_mem hv hN
  obtain ⟨m, r, hm, -, he⟩ := exists_canonical t
  rw [he] at hv ⊢
  have hlen : m + r.length = N := by simpa using (mem_WA_iff.mp hv).1
  rw [← hlen, replicate_append_mem_iff hm] at hv
  rw [← List.append_assoc, ← List.replicate_add, ← hlen,
    show s + (m + r.length) = s + m + r.length by omega,
    replicate_append_mem_iff (by omega)]
  exact ⟨boundR_mono (by omega) hv.1, hv.2⟩

private theorem getD_mem_of_lt {w : List ℕ} {i : ℕ} (h : i < w.length) : w.getD i 0 ∈ w := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

private theorem drop_eq_getD_cons {w : List ℕ} {i : ℕ} (h : i < w.length) :
    w.drop i = w.getD i 0 :: w.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]

private theorem eq_take_append_one {w : List ℕ} {n : ℕ} (hlen : w.length = n) (hn : 1 ≤ n) :
    w = w.take (n - 1) ++ [w.getD (n - 1) 0] := by
  conv_lhs => rw [← List.take_append_drop (n - 1) w]
  rw [drop_eq_getD_cons (by omega), show n - 1 + 1 = n by omega,
    List.drop_eq_nil_of_le (by omega)]

private theorem eq_take_append_two {w : List ℕ} {n : ℕ} (hlen : w.length = n) (hn : 2 ≤ n) :
    w = w.take (n - 2) ++ [w.getD (n - 2) 0, w.getD (n - 1) 0] := by
  conv_lhs => rw [← List.take_append_drop (n - 2) w]
  rw [drop_eq_getD_cons (by omega), drop_eq_getD_cons (by omega),
    show n - 2 + 1 = n - 1 by omega, show n - 1 + 1 = n by omega,
    List.drop_eq_nil_of_le (by omega)]

private theorem eq_take_append_three {w : List ℕ} {n : ℕ} (hlen : w.length = n) (hn : 3 ≤ n) :
    w = w.take (n - 3) ++ [w.getD (n - 3) 0, w.getD (n - 2) 0, w.getD (n - 1) 0] := by
  conv_lhs => rw [← List.take_append_drop (n - 3) w]
  rw [drop_eq_getD_cons (by omega), drop_eq_getD_cons (by omega), drop_eq_getD_cons (by omega),
    show n - 3 + 1 = n - 2 by omega, show n - 2 + 1 = n - 1 by omega,
    show n - 1 + 1 = n by omega, List.drop_eq_nil_of_le (by omega)]

private theorem big_chain {w : List ℕ} {n : ℕ} (hw : w ∈ WA n) :
    ∀ d i, n - 1 - i = d → IsBigEntry w i →
      IsBigEntry w (n - 1) ∨ (IsBigEntry w (n - 2) ∧ w.getD (n - 1) 0 < w.getD (n - 2) 0) := by
  have hlen : w.length = n := (mem_WA_iff.mp hw).1
  intro d
  induction d with
  | zero =>
    intro i hd hbig
    have hin := hbig.2.1
    have : i = n - 1 := by omega
    subst this
    exact Or.inl hbig
  | succ d ih =>
    intro i hd hbig
    have hi1 := hbig.1
    have hin := hbig.2.1
    rcases isBigEntry_succ_or_descent n w hw (i + 1) (by omega) (by omega)
      (by simpa using hbig) with h | ⟨hdesc, hall⟩
    · exact ih (i + 1) (by omega) h
    · by_cases hi : i + 2 = n
      · right
        have e1 : i = n - 2 := by omega
        have e2 : i + 1 = n - 1 := by omega
        subst e1
        rw [e2, show n - 1 - 1 = n - 2 by omega] at hdesc
        exact ⟨hbig, hdesc⟩
      · left
        exact hall n (by omega) le_rfl

/-- If every entry is below the number of weak ascents, there is no big entry. -/
private theorem no_big_of_slack {w : List ℕ} {n : ℕ} (hw : w ∈ WA n)
    (hs : ∀ x ∈ w, x + 1 ≤ wasc w) (i : ℕ) : ¬ IsBigEntry w i := by
  intro hbig
  have hlen : w.length = n := (mem_WA_iff.mp hw).1
  have hin := hbig.2.1
  have hi1 := hbig.1
  rcases big_chain hw _ i rfl hbig with h | ⟨h, hdesc⟩
  · have e := eq_take_append_one hlen (by omega)
    have h1 := wasc_append_singleton_le (w.take (n - 1)) (w.getD (n - 1) 0)
    rw [← e] at h1
    have h2 := hs _ (getD_mem_of_lt (show n - 1 < w.length by omega))
    have h3 := h.2.2
    omega
  · have e := eq_take_append_two hlen (by omega)
    have h1 := wasc_append_pair (w.take (n - 2)) (w.getD (n - 2) 0) (w.getD (n - 1) 0)
    rw [← e, ite_eq_right (by omega)] at h1
    have h2 := wasc_append_singleton_le (w.take (n - 2)) (w.getD (n - 2) 0)
    have h3 := hs _ (getD_mem_of_lt (show n - 2 < w.length by omega))
    have h4 := h.2.2
    omega

/-- Removing a leading zero from a word of `W` with slack. -/
private theorem tail_mem_of_slack {w : List ℕ} {n : ℕ} (hw : w ∈ WA n) (hne : w ≠ [])
    (hs : ∀ x ∈ w, x + 1 ≤ wasc w) :
    ∃ w', w = 0 :: w' ∧ w' ∈ WA (n - 1) ∧ wasc w = wasc w' + 1 := by
  have hnb := no_big_of_slack hw hs
  obtain ⟨hlen, hiw, hav⟩ := mem_WA_iff.mp hw
  obtain ⟨w', rfl⟩ := eq_zero_cons_of_mem hw (hlen ▸ List.length_pos_of_ne_nil hne)
  have hw'ne : w' ≠ [] := by
    rintro rfl
    have := hs 0 (by simp)
    simp [wordWeakAscents] at this
  have hstrict : ∀ i (h : i < w'.length), w'[i] ≤ wasc (0 :: w'.take i) := by
    intro i h
    have hb := hiw.2 (i + 1) (by simp; omega)
    simp only [getElem_cons_succ, take_succ_cons] at hb
    have hnot := hnb (i + 1)
    unfold IsBigEntry at hnot
    simp only [take_succ_cons, getD_cons_succ, List.getD_eq_getElem _ _ h, length_cons] at hnot
    have : ¬ w'[i] = wasc (0 :: take i w') + 1 := fun e => hnot ⟨by omega, by omega, e⟩
    omega
  refine ⟨w', rfl, ?_, wasc_zero_cons hw'ne⟩
  rw [mem_WA_iff]
  refine ⟨by simp at hlen; omega, ⟨fun h => ?_, fun i h => ?_⟩,
    hav.sublist (List.sublist_cons_self 0 w')⟩
  · have := hstrict 0 h
    simp only [take_zero] at this
    simpa [wordWeakAscents] using this
  · have := hstrict i h
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [take_zero] at this ⊢
      simp only [wordWeakAscents] at this ⊢
      omega
    · rw [wasc_zero_cons (List.ne_nil_of_length_pos (by rw [List.length_take]; omega))] at this
      exact this

/-- If `w` has a descent from position `i` (counted from zero) to `i + 1 < w.length`, and no
descent starts at a later position, then its last descent top is entry number `i + 1` (counted
from one). -/
private theorem lastDescentTop_eq {w : List ℕ} {i : ℕ} (hi : i + 1 < w.length)
    (h : w.getD (i + 1) 0 < w.getD i 0)
    (hlast : ∀ j, i < j → j + 1 < w.length → ¬ w.getD (j + 1) 0 < w.getD j 0) :
    lastDescentTop w = i + 1 := by
  unfold lastDescentTop
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    by_contra hij
    exact hlast j (by omega) (by omega) hj.2
  · exact Finset.le_sup (f := fun j => j + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)

private theorem not_last_desc_of_lastDescentTop {w : List ℕ} {n : ℕ} (hlen : w.length = n)
    (hn : 2 ≤ n) (h : lastDescentTop w = n - 2) : ¬ w.getD (n - 1) 0 < w.getD (n - 2) 0 := by
  intro hd
  have := lastDescentTop_eq (w := w) (i := n - 2) (by omega)
    (by rwa [show n - 2 + 1 = n - 1 by omega]) (fun j _ _ => by omega)
  omega

/-- If the word `w = u ++ v` avoids the patterns, then `a, b, c` is not a bad triple when `a, b`
is a subsequence of `u` and `c` an entry of `v`, or `a` is an entry of `u` and `b, c` a
subsequence of `v`. -/
private theorem Avoid.not_bad {w u v : List ℕ} (hav : Avoid w) (e : w = u ++ v) {a b c : ℕ}
    (h : ([a, b] <+ u ∧ c ∈ v) ∨ (a ∈ u ∧ [b, c] <+ v)) : ¬ Bad a b c := by
  subst e
  exact hav ((triple_append a b c u v).mpr (Or.inr (h.imp_right Or.inl)))

private theorem zero_pair_sublist {a : ℕ} {t : List ℕ} (ha : a ∈ 0 :: t) (ha0 : a ≠ 0) :
    [0, a] <+ 0 :: t :=
  (List.singleton_sublist.mpr ((List.mem_cons.mp ha).resolve_left ha0)).cons_cons 0

/-- Let `u` be a word of `W` of length `N ≥ 1` whose entries are below `c`, with `c ≤ wasc u`.
Then `u` followed by `c + 1` and `c` is a word of `W` of length `N + 2`. -/
private theorem append_descent_mem {u : List ℕ} {N c : ℕ} (hu : u ∈ WA N) (hN : 1 ≤ N)
    (hc : c ≤ wasc u) (hlt : ∀ y ∈ u, y < c) : u ++ [c + 1, c] ∈ WA (N + 2) := by
  have h1 : u ++ [c + 1] ∈ WA (N + 1) := by
    refine append_mem_WA hu hN (by omega) (fun a b hs hbad => ?_)
    have ha := hlt a (hs.subset (by simp))
    have hb := hlt b (hs.subset (by simp))
    unfold Bad at hbad
    omega
  have h2 : (u ++ [c + 1]) ++ [c] ∈ WA (N + 1 + 1) := by
    refine append_mem_WA h1 (by omega) ?_ (fun a b hs hbad => ?_)
    · have := wordWeakAscents_le_append u [c + 1]
      omega
    · unfold Bad at hbad
      rcases (pair_append a b u [c + 1]).mp hs with h | ⟨ha, hb⟩ | h
      · have ha := hlt a (h.subset (by simp))
        have hb := hlt b (h.subset (by simp))
        omega
      · have ha := hlt a ha
        have hb := List.mem_singleton.mp hb
        omega
      · exact absurd h.length_le (by simp)
  simpa using h2

/-- The entries of a word made of zeros followed by a nonempty weak ascent sequence `v` are below
the number of weak ascents of `0 :: v`. -/
private theorem lt_wasc_zero_cons {v : List ℕ} (hv : IsWeakAscentSeq v) (hne : v ≠ []) {s y : ℕ}
    (hy : y ∈ replicate s 0 ++ v) : y < wasc (0 :: v) := by
  rw [wasc_zero_cons hne]
  rcases List.mem_append.mp hy with hy | hy
  · rw [List.eq_of_mem_replicate hy]
    omega
  · exact Nat.lt_succ_of_le (entry_le_wasc hv y hy)

/-- `0`, then `v`, then the largest allowed value and that value minus one. -/
private def uWord (v : List ℕ) : List ℕ := (0 :: v) ++ [wasc (0 :: v) + 1, wasc (0 :: v)]

private theorem uWord_injective : Function.Injective uWord := by
  intro v v' h
  have := List.append_inj_left' h rfl
  simpa using this

private theorem getD_append_at {l t : List ℕ} {i : ℕ} :
    (l ++ t).getD (l.length + i) 0 = t.getD i 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1
  omega

private theorem exists_ne_zero_of_desc {v : List ℕ} (hd : 1 ≤ desc v) : ∃ x ∈ v, x ≠ 0 := by
  by_contra h
  push Not at h
  have : desc v = 0 := by
    rw [List.eq_replicate_of_mem h, ← append_nil (replicate _ _), desc_replicate_zero_append]
    rfl
  omega

private theorem uWord_mem {n : ℕ} {v : List ℕ} (hv : v ∈ WA (n - 3)) (hd : 1 ≤ desc v) :
    uWord v ∈ quadrupleUSet n 1 := by
  obtain ⟨hlenv, hiw, -⟩ := mem_WA_iff.mp hv
  have hwd := wasc_add_desc v
  have hvne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hw0 : wasc (0 :: v) = wasc v + 1 := wasc_zero_cons hvne
  have h0v : 0 :: v ∈ WA (1 + (n - 3)) := by
    simpa using replicate_zero_append_mem hv (by omega) 1
  have hw := append_descent_mem h0v (by omega) le_rfl
    (fun y hy => lt_wasc_zero_cons (s := 1) hiw hvne hy)
  have hlen : (uWord v).length = n := by simp [uWord]; omega
  have hpos : (0 :: v).length = n - 2 := by simp; omega
  have g1 : (uWord v).getD (n - 2) 0 = wasc (0 :: v) + 1 := by
    rw [uWord, ← hpos, show (0 :: v).length = (0 :: v).length + 0 from rfl, getD_append_at]
    rfl
  have g2 : (uWord v).getD (n - 1) 0 = wasc (0 :: v) := by
    rw [uWord, show n - 1 = (0 :: v).length + 1 by simp; omega, getD_append_at]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [show 1 + (n - 3) + 2 = n by omega] at hw
  · rw [show n - 1 = n - 2 + 1 by omega] at g2 ⊢
    exact lastDescentTop_eq (by omega) (by rw [g1, g2]; omega) (fun j _ _ => by omega)
  · refine ⟨n - 2, by omega, by omega, by rw [hlen]; omega, ?_⟩
    rw [g1, uWord, List.take_left' hpos]
  · obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_desc hd
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
    refine ⟨q + 1, by omega, ?_⟩
    rw [uWord, List.getD_append _ _ _ _ (by simp; omega), getD_cons_succ,
      List.getD_eq_getElem _ _ hq]
    exact hx0
  · rw [g1]
    omega
  · rw [g1, g2]

private theorem exists_uWord {n : ℕ} {w : List ℕ} (hw : w ∈ quadrupleUSet n 1) :
    ∃ v, (v ∈ WA (n - 3) ∧ 1 ≤ desc v) ∧ uWord v = w := by
  obtain ⟨hwW, -, ⟨i, hi, hbig⟩, ⟨p, hp, hpz⟩, hne, heq⟩ := hw
  obtain ⟨hlen, hiw, hav⟩ := mem_WA_iff.mp hwW
  have hn3 : 3 ≤ n := by omega
  have e2 := eq_take_append_two hlen (by omega)
  have hbigM : IsBigEntry w (n - 2) := by
    rcases big_chain hwW _ i rfl hbig with h | ⟨h, -⟩
    · exfalso
      have h1 := h.2.2
      have e1 := eq_take_append_one hlen (by omega)
      have hMmem : w.getD (n - 2) 0 ∈ w.take (n - 1) := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        rw [List.mem_iff_getElem]
        exact ⟨n - 2, by simp; omega, by simp⟩
      have := entry_le_wasc (iwas_take hiw (n - 1)) _ hMmem
      omega
    · exact h
  have hMu : w.getD (n - 2) 0 = wasc (w.take (n - 2)) + 1 := hbigM.2.2
  have hu : w.take (n - 2) ∈ WA (n - 2) := take_mem_WA hwW (by omega)
  have hule : ∀ x ∈ w.take (n - 2), x ≤ wasc (w.take (n - 2)) :=
    entry_le_wasc (mem_WA_iff.mp hu).2.1
  have hx : w.getD p 0 ∈ w.take (n - 2) := by
    rw [List.getD_eq_getElem _ _ (by omega), List.mem_iff_getElem]
    exact ⟨p, by simp; omega, by simp⟩
  have hM2 : 2 ≤ w.getD (n - 2) 0 := by
    have := hule _ hx
    omega
  obtain ⟨t, ht⟩ := eq_zero_cons_of_mem hwW (by omega)
  have hut : w.take (n - 2) = 0 :: t.take (n - 3) := by
    rw [ht, show n - 2 = n - 3 + 1 by omega, List.take_succ_cons]
  have hyu : w.getD (n - 1) 0 ∉ w.take (n - 2) := by
    intro hyu
    refine hav.not_bad e2 (Or.inl ⟨?_, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)
      (Or.inl ⟨(by omega : 0 < w.getD (n - 1) 0), rfl⟩)
    rw [hut] at hyu ⊢
    exact zero_pair_sublist hyu (by omega)
  have hs : ∀ x ∈ w.take (n - 2), x + 1 ≤ wasc (w.take (n - 2)) := by
    intro x hx'
    have := hule x hx'
    have : x ≠ w.getD (n - 1) 0 := fun e => hyu (e ▸ hx')
    omega
  have hune : w.take (n - 2) ≠ [] := by rw [hut]; simp
  obtain ⟨v, huv, hv, hwv⟩ := tail_mem_of_slack hu hune hs
  have hvlen : v.length = n - 3 := by
    have := (mem_WA_iff.mp hv).1
    omega
  have hvne : v ≠ [] := by
    rintro rfl
    rw [huv] at hwv
    simp [wordWeakAscents] at hwv
  have hvpos := List.length_pos_of_ne_nil hvne
  refine ⟨v, ⟨by rw [show n - 3 = n - 2 - 1 by omega]; exact hv, ?_⟩, ?_⟩
  · by_contra h0
    have hd0 : desc v = 0 := by omega
    have := wasc_add_desc v
    omega
  · rw [uWord, ← huv, show wasc (w.take (n - 2)) = w.getD (n - 1) 0 by omega,
      show w.getD (n - 1) 0 + 1 = w.getD (n - 2) 0 by omega]
    exact e2.symm

private theorem quadrupleUSet_eq_image (n : ℕ) :
    quadrupleUSet n 1 = uWord '' {v | v ∈ WA (n - 3) ∧ 1 ≤ desc v} := by
  ext w
  constructor
  · intro hw
    exact exists_uWord hw
  · rintro ⟨v, ⟨hv, hd⟩, rfl⟩
    exact uWord_mem hv hd

private theorem ncard_eq_sum_fibers {α β : Type*} {S : Set α} (hS : S.Finite)
    (f : α → β) (t : Finset β) (ht : ∀ x ∈ S, f x ∈ t) :
    S.ncard = ∑ k ∈ t, {x | x ∈ S ∧ f x = k}.ncard := by
  classical
  rw [← hS.coe_toFinset, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := t) (fun x hx => ht x (by simpa using hx))]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

private theorem WA_finite (N : ℕ) : (WA N).Finite := by
  apply (finite_bounded_lists N N).subset
  intro v hv
  obtain ⟨hlen, hiw, -⟩ := mem_WA_iff.mp hv
  refine ⟨hlen.le, fun x hx => ?_⟩
  have := entry_le_wasc hiw x hx
  have := wasc_le_length v
  omega

private theorem ncard_U_eq_sum (n : ℕ) :
    (quadrupleUSet n 1).ncard = ∑ k ∈ Finset.Icc 1 (n - 4), dcount (n - 3) k := by
  have hfin : {v | v ∈ WA (n - 3) ∧ 1 ≤ desc v}.Finite :=
    (WA_finite (n - 3)).subset (fun v hv => hv.1)
  rw [quadrupleUSet_eq_image, Set.ncard_image_of_injective _ uWord_injective,
    ncard_eq_sum_fibers hfin desc (Finset.Icc 1 (n - 4))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    rw [← ncard_WA_desc (by omega)]
    congr 1
    ext v
    constructor
    · rintro ⟨⟨hv, -⟩, rfl⟩
      exact ⟨hv, rfl⟩
    · rintro ⟨hv, rfl⟩
      exact ⟨⟨hv, hk'.1⟩, rfl⟩
  · rintro v ⟨hv, hd⟩
    have := wasc_add_desc v
    have hl := (mem_WA_iff.mp hv).1
    simp only [Finset.mem_Icc]
    omega

private theorem card_U (n : ℕ) :
    (quadrupleUSet n 1).ncard = ∑ k ∈ Finset.Icc 1 (n / 3 - 1),
      (Nat.choose (n - k - 4) (2 * k) * 2 ^ (n - 3 * k - 4) +
        Nat.choose (n - k - 4) (2 * k - 1) * 2 ^ (n - 3 * k - 3)) := by
  rw [ncard_U_eq_sum]
  have h1 : ∑ k ∈ Finset.Icc 1 (n - 4), dcount (n - 3) k =
      ∑ k ∈ Finset.Icc 1 (n - 4), (Nat.choose (n - k - 4) (2 * k) * 2 ^ (n - 3 * k - 4) +
        Nat.choose (n - k - 4) (2 * k - 1) * 2 ^ (n - 3 * k - 3)) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Icc] at hk
    unfold dcount
    rw [ite_eq_right (by omega : ¬ k = 0), show n - 3 - 1 - k = n - k - 4 by omega,
      show n - k - 4 - 2 * k = n - 3 * k - 4 by omega,
      show n - k - 4 - (2 * k - 1) = n - 3 * k - 3 by omega]
  rw [h1]
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk hk'
    simp only [Finset.mem_Icc, not_and, not_le] at hk hk'
    have h3 : n < 3 * k + 3 := by
      have := hk' hk.1
      omega
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

private theorem wasc_append_of_le {u : List ℕ} (hu : u ≠ []) {x : ℕ} (h : ∀ y ∈ u, y ≤ x) :
    wasc (u ++ [x]) = wasc u + 1 := by
  have e := List.dropLast_append_getLast hu
  have hlast := h _ (List.getLast_mem hu)
  rw [← e, List.append_assoc, singleton_append, wasc_append_pair, ite_eq_left hlast]

/-- If `c` is above every entry of a nonempty word `u`, then `u` followed by `c + 1` and `c` has
one weak ascent more than `u`. -/
private theorem wasc_append_descent {u : List ℕ} (hu : u ≠ []) {c : ℕ} (h : ∀ y ∈ u, y < c) :
    wasc (u ++ [c + 1, c]) = wasc u + 1 := by
  rw [wasc_append_pair, ite_eq_right (by omega), Nat.add_zero,
    wasc_append_of_le hu fun y hy => (h y hy).le.trans (Nat.le_succ c)]

/-- Removing `t` leading zeros from a word of `W` with enough slack. -/
private theorem strip_zeros : ∀ (t : ℕ) {u : List ℕ} {N : ℕ}, u ∈ WA N → u ≠ [] →
    (∀ z ∈ u, z + t ≤ wasc u) →
      ∃ v, u = replicate t 0 ++ v ∧ v ∈ WA (N - t) ∧ wasc u = wasc v + t ∧ v ≠ []
  | 0, u, N, hu, hne, _ => ⟨u, rfl, by simpa using hu, rfl, hne⟩
  | t + 1, u, N, hu, hne, hs => by
    obtain ⟨u', rfl, hu', hw⟩ :=
      tail_mem_of_slack hu hne (fun z hz => by have := hs z hz; omega)
    have hu'ne : u' ≠ [] := by
      rintro rfl
      have := hs 0 (by simp)
      simp [wordWeakAscents] at this
    obtain ⟨v, rfl, hv, hwv, hvne⟩ := strip_zeros t hu' hu'ne (fun z hz => by
      have := hs z (List.mem_cons_of_mem _ hz)
      omega)
    refine ⟨v, by simp [replicate_succ], by simpa [Nat.sub_sub, Nat.add_comm] using hv, by omega,
      hvne⟩

/-- `s` zeros, then `v`, then `c + 1`, `c` and `c + 1 + j`, where `c = wasc (0 :: v)`. -/
private def vWord (s j : ℕ) (v : List ℕ) : List ℕ :=
  (replicate s 0 ++ v) ++ [wasc (0 :: v) + 1, wasc (0 :: v), wasc (0 :: v) + 1 + j]

private theorem vWord_length (s j : ℕ) (v : List ℕ) :
    (vWord s j v).length = s + v.length + 3 := by
  simp [vWord]
  omega

private theorem vWord_getD (s j : ℕ) (v : List ℕ) (i : ℕ) :
    (vWord s j v).getD (s + v.length + i) 0 =
      [wasc (0 :: v) + 1, wasc (0 :: v), wasc (0 :: v) + 1 + j].getD i 0 := by
  rw [vWord, show s + v.length + i = (List.replicate s (0 : ℕ) ++ v).length + i by simp,
    getD_append_at]

private theorem vWord_mem {n s j N : ℕ} {v : List ℕ} (hs : 1 ≤ s) (hv : v ∈ WA N) (hN : 1 ≤ N)
    (hn : n = s + N + 3) (hj : 1 ≤ j) (hjs : j + (if desc v = 0 then 1 else 0) ≤ s) :
    vWord s j v ∈ quadrupleVSet n 1 := by
  obtain ⟨hlenv, hiw, -⟩ := mem_WA_iff.mp hv
  have hvne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hw0 : wasc (0 :: v) = wasc v + 1 := wasc_zero_cons hvne
  have hwd := wasc_add_desc v
  have hwu : wasc (replicate s 0 ++ v) = s - 1 + wasc (0 :: v) := wasc_replicate_zero_append hs v
  have hlt : ∀ y ∈ replicate s 0 ++ v, y < wasc (0 :: v) := fun _ => lt_wasc_zero_cons hiw hvne
  have h2 := append_descent_mem (replicate_zero_append_mem hv hN s) (by omega) (by omega) hlt
  have hw2 := wasc_append_descent (by simp [hvne]) hlt
  have h3 : (replicate s 0 ++ v) ++ [wasc (0 :: v) + 1, wasc (0 :: v)] ++
      [wasc (0 :: v) + 1 + j] ∈ WA (s + N + 2 + 1) := by
    have hle : ∀ y ∈ (replicate s 0 ++ v) ++ [wasc (0 :: v) + 1, wasc (0 :: v)],
        y ≤ wasc (0 :: v) + 1 := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (hlt y hy).le.trans (Nat.le_succ _)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        omega
    refine append_mem_WA h2 (by omega) (by omega) (fun a b hs' hbad => ?_)
    have ha := hle a (hs'.subset (by simp))
    have hb := hle b (hs'.subset (by simp))
    unfold Bad at hbad
    omega
  have hlen := vWord_length s j v
  have g3 : (vWord s j v).getD (n - 3) 0 = wasc (0 :: v) + 1 := by
    rw [show n - 3 = s + v.length + 0 by omega, vWord_getD]
    rfl
  have g2 : (vWord s j v).getD (n - 2) 0 = wasc (0 :: v) := by
    rw [show n - 2 = s + v.length + 1 by omega, vWord_getD]
    rfl
  have g1 : (vWord s j v).getD (n - 1) 0 = wasc (0 :: v) + 1 + j := by
    rw [show n - 1 = s + v.length + 2 by omega, vWord_getD]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hn]
    simpa [vWord] using h3
  · rw [show n - 2 = n - 3 + 1 by omega] at g2 ⊢
    refine lastDescentTop_eq (by omega) (by rw [g2, g3]; omega) (fun i _ _ => ?_)
    obtain rfl : i = n - 3 + 1 := by omega
    rw [g2, show n - 3 + 1 + 1 = n - 1 by omega, g1]
    omega
  · rw [g1]
    split_ifs at hjs with hd <;> omega
  · rw [g2]
    omega
  · rw [g3, g2]

private theorem exists_vWord {n : ℕ} {w : List ℕ} (hw : w ∈ quadrupleVSet n 1) :
    ∃ s j v, 1 ≤ s ∧ v ∈ WA (n - 3 - s) ∧ 1 ≤ n - 3 - s ∧ 1 ≤ j ∧
      j + (if desc v = 0 then 1 else 0) ≤ s ∧ vWord s j v = w := by
  obtain ⟨hwW, hldt, hy3, hne, heq⟩ := hw
  obtain ⟨hlen, hiw, hav⟩ := mem_WA_iff.mp hwW
  have hw00 : w.getD 0 0 = 0 := by
    cases w with
    | nil => rfl
    | cons a t =>
      have := hiw.1 (by simp)
      simpa using this
  have hn4 : 4 ≤ n := by
    by_contra h
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · rw [show n - 2 = 0 by omega, hw00] at hne
      exact hne rfl
    · rw [show n - 3 = 0 by omega, hw00] at heq
      omega
  have e3 := eq_take_append_three hlen (by omega)
  have hnd := not_last_desc_of_lastDescentTop hlen (by omega) hldt
  obtain ⟨t, ht⟩ := eq_zero_cons_of_mem hwW (by omega)
  have hut : w.take (n - 3) = 0 :: t.take (n - 4) := by
    rw [ht, show n - 3 = n - 4 + 1 by omega, List.take_succ_cons]
  have pair0 : ∀ a ∈ w.take (n - 3), a ≠ 0 → [0, a] <+ w.take (n - 3) := by
    rw [hut]
    exact fun _ => zero_pair_sublist
  have hM2 : 2 ≤ w.getD (n - 3) 0 := by omega
  have hlt : ∀ z ∈ w.take (n - 3), z < w.getD (n - 3) 0 := by
    intro z hz
    by_contra hge
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with he | hgt
    · exact hav.not_bad e3 (Or.inl ⟨pair0 z hz (by omega), by simp⟩) (Or.inl ⟨by omega, he.symm⟩)
    · exact hav.not_bad e3 (Or.inr ⟨hz, List.sublist_append_left [_, _] _⟩)
        (Or.inr ⟨hgt, by omega⟩)
  have hxu : w.getD (n - 2) 0 ∉ w.take (n - 3) := fun hx =>
    hav.not_bad e3 (Or.inl ⟨pair0 _ hx hne, by simp⟩) (Or.inl ⟨Nat.pos_of_ne_zero hne, rfl⟩)
  have hzero : 0 ∈ w.take (n - 3) := by rw [hut]; simp
  have hyx : w.getD (n - 1) 0 ≠ w.getD (n - 2) 0 := fun he =>
    hav.not_bad e3 (Or.inr ⟨hzero, by simp⟩) (Or.inl ⟨Nat.pos_of_ne_zero hne, he.symm⟩)
  have hyM : w.getD (n - 1) 0 ≠ w.getD (n - 3) 0 := fun he =>
    hav.not_bad e3 (Or.inr ⟨hzero, by simp⟩) (Or.inl ⟨by omega, he.symm⟩)
  have hu : w.take (n - 3) ∈ WA (n - 3) := take_mem_WA hwW (by omega)
  have hbM : w.getD (n - 3) 0 ≤ wasc (w.take (n - 3)) + 1 := by
    have := hiw.2 (n - 3) (by omega)
    rwa [← List.getD_eq_getElem _ 0] at this
  have htake : w.take (n - 1) = w.take (n - 3) ++ [w.getD (n - 3) 0, w.getD (n - 2) 0] := by
    conv_lhs => rw [e3]
    rw [List.take_append, List.take_of_length_le (by simp; omega)]
    simp only [length_take, hlen]
    rw [show n - 1 - min (n - 3) n = 2 by omega]
    rfl
  have hby : w.getD (n - 1) 0 ≤ wasc (w.take (n - 3)) + 2 := by
    have := hiw.2 (n - 1) (by omega)
    rw [← List.getD_eq_getElem _ 0, htake, wasc_append_pair,
      ite_eq_right (by omega)] at this
    have := wasc_append_singleton_le (w.take (n - 3)) (w.getD (n - 3) 0)
    omega
  have hune : w.take (n - 3) ≠ [] := by rw [hut]; simp
  obtain ⟨v, huv, hv, hwv, hvne⟩ := strip_zeros (wasc (w.take (n - 3)) + 2 - w.getD (n - 3) 0)
    hu hune (fun z hz => by
      have := hlt z hz
      have : z ≠ w.getD (n - 2) 0 := fun e => hxu (e ▸ hz)
      omega)
  have hvlen : v.length = n - 3 - (wasc (w.take (n - 3)) + 2 - w.getD (n - 3) 0) :=
    (mem_WA_iff.mp hv).1
  have hvpos := List.length_pos_of_ne_nil hvne
  have hw0 : wasc (0 :: v) = wasc v + 1 := wasc_zero_cons hvne
  refine ⟨wasc (w.take (n - 3)) + 2 - w.getD (n - 3) 0, w.getD (n - 1) 0 - w.getD (n - 3) 0, v,
    by omega, hv, by omega, by omega, ?_, ?_⟩
  · split_ifs with hd
    · have := wasc_add_desc v
      omega
    · omega
  · rw [vWord, ← huv]
    conv_rhs => rw [e3]
    congr 1
    simp only [cons.injEq, and_true]
    omega

private theorem vWord_desc {s j : ℕ} {v : List ℕ} (hv : IsWeakAscentSeq v) (hvne : v ≠ []) :
    desc (vWord s j v) = desc v + 1 := by
  have hw : wasc (vWord s j v) = wasc (replicate s 0 ++ v) + 2 := by
    rw [show vWord s j v = ((replicate s 0 ++ v) ++ [wasc (0 :: v) + 1]) ++
        [wasc (0 :: v), wasc (0 :: v) + 1 + j] by simp [vWord], wasc_append_pair,
      ite_eq_left (by omega), List.append_assoc, singleton_append,
      wasc_append_descent (by simp [hvne]) fun _ => lt_wasc_zero_cons hv hvne]
  have h1 := wasc_add_desc (vWord s j v)
  have h2 := wasc_add_desc (replicate s 0 ++ v)
  have := List.length_pos_of_ne_nil hvne
  rw [vWord_length] at h1
  rw [desc_replicate_zero_append, length_append, length_replicate] at h2
  omega

private theorem card_V_fiber (n a k : ℕ) (ha : 2 ≤ a) :
    {w | w ∈ quadrupleVSet n 1 ∧ (w.getD (n - 3) 0, desc w - 1) = (a, k)}.ncard =
      dcount (a + k - 1) k * (n - a - k - 2 - if k = 0 then 1 else 0) := by
  have key : {w | w ∈ quadrupleVSet n 1 ∧ (w.getD (n - 3) 0, desc w - 1) = (a, k)} =
      (fun q : List ℕ × ℕ => vWord (n - a - k - 2) q.2 q.1) ''
        ({v | v ∈ WA (a + k - 1) ∧ desc v = k} ×ˢ
          Set.Icc 1 (n - a - k - 2 - if k = 0 then 1 else 0)) := by
    ext w
    constructor
    · rintro ⟨hw, hg⟩
      obtain ⟨s, j, v, hs, hv, hN, hj, hjs, rfl⟩ := exists_vWord hw
      obtain ⟨hlenv, hiw, -⟩ := mem_WA_iff.mp hv
      have hvne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hw0 : wasc (0 :: v) = wasc v + 1 := wasc_zero_cons hvne
      have hwd := wasc_add_desc v
      have hlenw := vWord_length s j v
      have hpos : n - 3 = s + v.length + 0 := by
        have := (mem_WA_iff.mp (hw.1)).1
        omega
      rw [Prod.mk.injEq, hpos, vWord_getD, List.getD_cons_zero, vWord_desc hiw hvne] at hg
      obtain ⟨ha', hk'⟩ := hg
      have hN' : v.length = a + k - 1 := by omega
      have hs' : s = n - a - k - 2 := by omega
      refine ⟨(v, j), ⟨⟨?_, ?_⟩, ?_⟩, by rw [hs']⟩
      · change v ∈ WA (a + k - 1)
        rw [← hN']
        exact mem_WA_iff.mpr ⟨rfl, hiw, (mem_WA_iff.mp hv).2.2⟩
      · change desc v = k
        omega
      · change j ∈ Set.Icc 1 (n - a - k - 2 - if k = 0 then 1 else 0)
        simp only [Set.mem_Icc]
        split_ifs at hjs ⊢ <;> omega
    · rintro ⟨⟨v, j⟩, ⟨⟨hv, hd⟩, hj⟩, rfl⟩
      change v ∈ WA (a + k - 1) at hv
      change desc v = k at hd
      change j ∈ Set.Icc 1 (n - a - k - 2 - if k = 0 then 1 else 0) at hj
      simp only [Set.mem_Icc] at hj
      obtain ⟨hlenv, hiw, -⟩ := mem_WA_iff.mp hv
      have hvne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hw0 : wasc (0 :: v) = wasc v + 1 := wasc_zero_cons hvne
      have hwd := wasc_add_desc v
      have hs1 : 1 ≤ n - a - k - 2 := by split_ifs at hj <;> omega
      refine ⟨vWord_mem hs1 hv (by omega) (by omega) hj.1 (by rw [hd]; split_ifs at hj ⊢ <;> omega),
        ?_⟩
      simp only
      rw [show n - 3 = n - a - k - 2 + v.length + 0 by omega, vWord_getD, List.getD_cons_zero,
        vWord_desc hiw hvne]
      simp only [Prod.mk.injEq]
      omega
  rw [key, Set.InjOn.ncard_image, Set.ncard_prod, ncard_WA_desc (by omega)]
  · congr 1
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  · rintro ⟨v, j⟩ ⟨⟨hv, -⟩, -⟩ ⟨v', j'⟩ ⟨⟨hv', -⟩, -⟩ he
    simp only at he
    have hl : (replicate (n - a - k - 2) 0 ++ v).length =
        (replicate (n - a - k - 2) 0 ++ v').length := by
      simp [(mem_WA_iff.mp hv).1, (mem_WA_iff.mp hv').1]
    obtain ⟨h1, h2⟩ := List.append_inj he hl
    have hvv : v = v' := List.append_cancel_left h1
    subst hvv
    simp only [cons.injEq, and_true, true_and, Nat.add_left_cancel_iff] at h2
    rw [h2]

private theorem dcount_zero (a : ℕ) : dcount (a + 0 - 1) 0 = 2 ^ (a - 2) := by
  unfold dcount
  simp only [Nat.mul_zero, Nat.choose_zero_right, Nat.one_mul, ite_true, Nat.add_zero,
    Nat.sub_zero]
  congr 1

private theorem dcount_pos {a k : ℕ} (hk : 1 ≤ k) :
    dcount (a + k - 1) k =
      Nat.choose (a - 2) (2 * k) * 2 ^ (a - 2 * k - 2) +
        Nat.choose (a - 2) (2 * k - 1) * 2 ^ (a - 2 * k - 1) := by
  unfold dcount
  rw [ite_eq_right (by omega : ¬ k = 0), show a + k - 1 - 1 - k = a - 2 by omega,
    show a - 2 - 2 * k = a - 2 * k - 2 by omega,
    show a - 2 - (2 * k - 1) = a - 2 * k - 1 by omega]

private theorem card_V (n : ℕ) :
    (quadrupleVSet n 1).ncard =
      ∑ a ∈ Finset.Icc 2 (n - 4), 2 ^ (a - 2) * (n - a - 3) +
        ∑ a ∈ Finset.Icc 2 (n - 4), ∑ k ∈ Finset.Icc 1 (min (n - 3 - a) ((a - 1) / 2)),
          (Nat.choose (a - 2) (2 * k) * 2 ^ (a - 2 * k - 2) +
            Nat.choose (a - 2) (2 * k - 1) * 2 ^ (a - 2 * k - 1)) * (n - k - a - 2) := by
  have hfin : (quadrupleVSet n 1).Finite := (WA_finite n).subset (fun w hw => hw.1)
  rw [ncard_eq_sum_fibers hfin (fun w => (w.getD (n - 3) 0, desc w - 1))
    (Finset.Icc 2 (n - 4) ×ˢ insert 0 (Finset.Icc 1 n))]
  · rw [Finset.sum_product, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    rw [Finset.sum_insert (by simp)]
    congr 1
    · rw [card_V_fiber n a 0 ha'.1, dcount_zero, ite_eq_left (rfl : (0 : ℕ) = 0)]
      congr 1
    · have h1 : ∑ k ∈ Finset.Icc 1 n,
          {w | w ∈ quadrupleVSet n 1 ∧ (w.getD (n - 3) 0, desc w - 1) = (a, k)}.ncard =
          ∑ k ∈ Finset.Icc 1 n, (Nat.choose (a - 2) (2 * k) * 2 ^ (a - 2 * k - 2) +
            Nat.choose (a - 2) (2 * k - 1) * 2 ^ (a - 2 * k - 1)) * (n - k - a - 2) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_Icc.mp hk
        rw [card_V_fiber n a k ha'.1, dcount_pos hk'.1, ite_eq_right (by omega : ¬ k = 0)]
        congr 1
        omega
      rw [h1]
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k hk hk'
        simp only [Finset.mem_Icc, not_and, not_le] at hk hk'
        have := hk' hk.1
        rcases Nat.lt_or_ge (n - 3 - a) k with h | h
        · rw [show n - k - a - 2 = 0 by omega, Nat.mul_zero]
        · have h2 : (a - 1) / 2 < k := by omega
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
          simp
  · intro w hw
    obtain ⟨s, j, v, hs, hv, hN, hj, hjs, rfl⟩ := exists_vWord hw
    obtain ⟨hlenv, hiw, -⟩ := mem_WA_iff.mp hv
    have hvne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hw0 : wasc (0 :: v) = wasc v + 1 := wasc_zero_cons hvne
    have hwd := wasc_add_desc v
    have hpos : n - 3 = s + v.length + 0 := by
      have := (mem_WA_iff.mp hw.1).1
      rw [vWord_length] at this
      omega
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert]
    rw [hpos, vWord_getD, List.getD_cons_zero, vWord_desc hiw hvne]
    split_ifs at hjs with hd <;> omega

private theorem sum_two_pow_Icc (m : ℕ) : ∑ a ∈ Finset.Icc 2 (m + 1), 2 ^ (a - 2) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), show m + 1 + 1 - 2 = m by omega, pow_succ]
    omega

private theorem sum_two_pow_mul_Icc (m : ℕ) :
    ∑ a ∈ Finset.Icc 2 (m + 1), 2 ^ (a - 2) * (m + 2 - a) + m + 2 = 2 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), show m + 1 + 1 - 2 = m by omega,
      show m + 1 + 2 - (m + 1 + 1) = 1 by omega]
    have h1 : ∑ a ∈ Finset.Icc 2 (m + 1), 2 ^ (a - 2) * (m + 1 + 2 - a) =
        ∑ a ∈ Finset.Icc 2 (m + 1), 2 ^ (a - 2) * (m + 2 - a) +
          ∑ a ∈ Finset.Icc 2 (m + 1), 2 ^ (a - 2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      have := (Finset.mem_Icc.mp ha).2
      rw [show m + 1 + 2 - a = (m + 2 - a) + 1 by omega]
      ring
    rw [h1]
    have h2 := sum_two_pow_Icc m
    rw [pow_succ (2 : ℕ) (m + 1), pow_succ (2 : ℕ) m] at *
    omega

/-- The first sum in the formula for `V`, evaluated in closed form. -/
private theorem sum_two_pow_mul (n : ℕ) (hn : 4 ≤ n) :
    ∑ a ∈ Finset.Icc 2 (n - 4), 2 ^ (a - 2) * (n - a - 3) + n = 2 ^ (n - 4) + 3 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn5
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h := sum_two_pow_mul_Icc m
    have e : ∑ a ∈ Finset.Icc 2 (m + 5 - 4), 2 ^ (a - 2) * (m + 5 - a - 3) =
        ∑ a ∈ Finset.Icc 2 (m + 1), 2 ^ (a - 2) * (m + 2 - a) := by
      rw [show m + 5 - 4 = m + 1 by omega]
      apply Finset.sum_congr rfl
      intro a ha
      rw [show m + 5 - a - 3 = m + 2 - a by omega]
    rw [e, show m + 5 - 4 = m + 1 by omega]
    omega

end quadrupleUSet_quadrupleVSet_card_formulas

open quadrupleUSet_quadrupleVSet_card_formulas in
/-- **Sum formulas for $|U_{n,1}|$ and $|V_{n,1}|$ (Proposition 2).** For every natural number
$n$ let $f(n, a) = \min(n - 3 - a, \lfloor (a - 1)/2 \rfloor)$ and
$$
S(n) = \sum_{a=2}^{n-4} \sum_{k=1}^{f(n,a)} \left( \binom{a-2}{2k} 2^{a-2k-2} +
\binom{a-2}{2k-1} 2^{a-2k-1} \right) (n - k - a - 2).
$$
Then for every $n \ge 1$
$$
|U_{n,1}| = \sum_{k=1}^{\lfloor n/3 \rfloor - 1} \left( \binom{n-k-4}{2k} 2^{n-3k-4} +
\binom{n-k-4}{2k-1} 2^{n-3k-3} \right)
$$
and
$$
|V_{n,1}| = \sum_{a=2}^{n-4} 2^{a-2} (n - a - 3) + S(n),
$$
and for every $n \ge 4$
$$
|V_{n,1}| = 2^{n-4} - n + 3 + S(n).
$$

A sum whose upper limit is below its lower limit is empty, and an exponent such as
$n - 3k - 4$ is negative only where the binomial coefficient multiplying it is $0$; such a
term is $0$. The last formula is stated only for $n \ge 4$: at $n = 3$ the expression
$2^{n-4} - n + 3$ equals $1/2$, while $\sum_{a=2}^{n-4} 2^{a-2} (n - a - 3)$ is $0$.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Proposition 2 (`integers-2025-A80-prop-2`). -/
public theorem quadrupleUSet_quadrupleVSet_card_formulas :
    (∀ n : ℕ, 1 ≤ n →
      (quadrupleUSet n 1).ncard =
        ∑ k ∈ Finset.Icc 1 (n / 3 - 1),
          (Nat.choose (n - k - 4) (2 * k) * 2 ^ (n - 3 * k - 4) +
            Nat.choose (n - k - 4) (2 * k - 1) * 2 ^ (n - 3 * k - 3))) ∧
    (∀ n : ℕ, 1 ≤ n →
      (quadrupleVSet n 1).ncard =
        ∑ a ∈ Finset.Icc 2 (n - 4), 2 ^ (a - 2) * (n - a - 3) +
          ∑ a ∈ Finset.Icc 2 (n - 4), ∑ k ∈ Finset.Icc 1 (min (n - 3 - a) ((a - 1) / 2)),
            (Nat.choose (a - 2) (2 * k) * 2 ^ (a - 2 * k - 2) +
              Nat.choose (a - 2) (2 * k - 1) * 2 ^ (a - 2 * k - 1)) * (n - k - a - 2)) ∧
    ∀ n : ℕ, 4 ≤ n →
      ((quadrupleVSet n 1).ncard : ℤ) =
        2 ^ (n - 4) - n + 3 +
          ∑ a ∈ Finset.Icc 2 (n - 4), ∑ k ∈ Finset.Icc 1 (min (n - 3 - a) ((a - 1) / 2)),
            ((Nat.choose (a - 2) (2 * k) * 2 ^ (a - 2 * k - 2) +
              Nat.choose (a - 2) (2 * k - 1) * 2 ^ (a - 2 * k - 1)) * (n - k - a - 2) : ℕ) := by
  refine ⟨fun n _ => card_U n, fun n _ => card_V n, fun n hn => ?_⟩
  have h := sum_two_pow_mul n hn
  rw [card_V n]
  generalize ∑ a ∈ Finset.Icc 2 (n - 4), 2 ^ (a - 2) * (n - a - 3) = A at h ⊢
  have hA : (A : ℤ) = 2 ^ (n - 4) - n + 3 := by
    have : ((A + n : ℕ) : ℤ) = ((2 ^ (n - 4) + 3 : ℕ) : ℤ) := by rw [h]
    push_cast at this
    linarith
  rw [Nat.cast_add, hA, Nat.cast_sum]

namespace QuadrupleRecurrence

/- We work in integer formal power series so that the signed recurrence is recovered directly
from the coefficients. The pieces of `U` are binomial diagonals indexed by the number of
descents. Multiplying by `(1 - 2*x)^2 - x^3` telescopes their partial sums. Only finitely many
pieces affect a given coefficient. -/

open Finset PowerSeries

local notation "x" => (PowerSeries.X : PowerSeries ℤ)
local notation "D" => (1 - 2 * x)
local notation "E" => (1 - x)

/-- The weighted binomial diagonal with coefficients `choose (r + j) r * b^j`. -/
private def diagonal (b : ℤ) (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun j => (Nat.choose (r + j) r : ℤ) * b ^ j

private theorem coeff_x_mul (F : PowerSeries ℤ) (n : ℕ) :
    coeff n (x * F) = if 1 ≤ n then coeff (n - 1) F else 0 := by
  simpa only [pow_one] using coeff_X_pow_mul' F 1 n

private theorem diagonal_zero (b : ℤ) : (1 - C b * x) * diagonal b 0 = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc]
  simp only [map_sub, coeff_C_mul, coeff_x_mul, diagonal, coeff_mk, Nat.choose_zero_right,
    Nat.cast_one, one_mul, coeff_one]
  cases n with
  | zero => simp
  | succ n => simp [pow_succ, mul_comm]

private theorem diagonal_succ (b : ℤ) (r : ℕ) :
    (1 - C b * x) * diagonal b (r + 1) = diagonal b r := by
  ext n
  rw [sub_mul, one_mul, mul_assoc]
  simp only [map_sub, coeff_C_mul, coeff_x_mul, diagonal, coeff_mk]
  cases n with
  | zero => simp
  | succ n =>
    simp only [show 1 ≤ n + 1 by omega, ite_true, Nat.add_sub_cancel,
      ← Nat.add_assoc, Nat.add_right_comm r 1 n, Nat.choose_succ_succ, Nat.cast_add, pow_succ b n]
    ring

private theorem two_mul_diagonal (r : ℕ) : D * diagonal 2 (r + 1) = diagonal 2 r :=
  by simpa using diagonal_succ 2 r

local notation "U" => PowerSeries.mk (fun n => (Set.ncard (quadrupleUSet n 1) : ℤ))
local notation "V" => PowerSeries.mk (fun n => (Set.ncard (quadrupleVSet n 1) : ℤ))

/-- The contribution with `k + 1` descents starts at length `3*k + 6`. -/
private noncomputable def piece (k : ℕ) : PowerSeries ℤ :=
  x ^ (3 * k + 6) * (diagonal 2 (2 * k + 1) + x * diagonal 2 (2 * k + 2))

private theorem coeff_piece (n k : ℕ) (h : 3 * k + 6 ≤ n) :
    coeff n (piece k) =
      (Nat.choose (n - (k + 1) - 4) (2 * (k + 1)) * 2 ^ (n - 3 * (k + 1) - 4) +
       Nat.choose (n - (k + 1) - 4) (2 * (k + 1) - 1) * 2 ^ (n - 3 * (k + 1) - 3) : ℕ) := by
  simp only [piece, coeff_X_pow_mul', ite_eq_left h, map_add, coeff_x_mul, diagonal, coeff_mk,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show 2 * k + 1 + (n - (3 * k + 6)) = n - (k + 1) - 4 by omega,
    show 2 * k + 1 = 2 * (k + 1) - 1 by omega,
    show n - (3 * k + 6) = n - 3 * (k + 1) - 3 by omega]
  rw [add_comm]
  congr 1
  split_ifs with hj
  · rw [show 2 * k + 2 + (n - 3 * (k + 1) - 3 - 1) = n - (k + 1) - 4 by omega,
      show 2 * k + 2 = 2 * (k + 1) by omega,
      show n - 3 * (k + 1) - 3 - 1 = n - 3 * (k + 1) - 4 by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

private theorem coeff_piece_eq_zero (n k : ℕ) (h : n < 3 * k + 6) :
    coeff n (piece k) = 0 := by
  simp [piece, coeff_X_pow_mul', not_le.mpr h]

private theorem coeff_U_truncation (n N : ℕ) (hN : n ≤ N) :
    coeff n U = coeff n (∑ k ∈ range (N + 1), piece k) := by
  rw [map_sum, coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [quadrupleUSet_zero, Set.ncard_empty, Nat.cast_zero]
    exact (sum_eq_zero fun k _ => coeff_piece_eq_zero 0 k (by omega)).symm
  · rw [quadrupleUSet_quadrupleVSet_card_formulas.1 n hn, Nat.cast_sum]
    let s := (range (N + 1)).filter fun k => 3 * k + 6 ≤ n
    trans ∑ k ∈ s, coeff n (piece k)
    · refine sum_bij' (fun k _ => k - 1) (fun k _ => k + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [mem_Icc] at hk
        simp only [s, mem_filter, mem_range]
        omega
      · intro k hk
        simp only [s, mem_filter, mem_range] at hk
        simp only [mem_Icc]
        omega
      · intro k hk
        simp only [mem_Icc] at hk
        omega
      · intro k _
        omega
      · intro k hk
        simp only [mem_Icc] at hk
        rw [coeff_piece n (k - 1) (by omega), show k - 1 + 1 = k by omega]
    · apply sum_subset (filter_subset _ _)
      intro k hk h
      exact coeff_piece_eq_zero n k (by simpa [s, hk] using h)

private theorem piece_step (k : ℕ) : D ^ 2 * piece (k + 1) = x ^ 3 * piece k := by
  have h₁ : D * diagonal 2 (2 * (k + 1) + 1) = diagonal 2 (2 * k + 2) := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, two_mul_diagonal]
  have h₂ : D * diagonal 2 (2 * (k + 1) + 2) = diagonal 2 (2 * k + 3) := by
    rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega, two_mul_diagonal]
  have h₃ : D * diagonal 2 (2 * k + 3) = diagonal 2 (2 * k + 2) := two_mul_diagonal _
  unfold piece
  rw [show 3 * (k + 1) + 6 = 3 + (3 * k + 6) by omega, pow_add]
  calc
    _ = x ^ 3 * x ^ (3 * k + 6) *
        (D * (D * diagonal 2 (2 * (k + 1) + 1)) +
          x * (D * (D * diagonal 2 (2 * (k + 1) + 2)))) := by ring
    _ = _ := by rw [h₁, h₂, h₃, two_mul_diagonal]; ring

private theorem piece_initial : D * (D ^ 2 * piece 0) = E * x ^ 6 := by
  have h₁ := two_mul_diagonal 0
  have h₂ := two_mul_diagonal 1
  have h₀ : D * diagonal 2 0 = 1 := by simpa using diagonal_zero 2
  simp only [piece, Nat.mul_zero, Nat.zero_add]
  calc
    _ = x ^ 6 * (D * (D * (D * diagonal 2 1)) + x * (D * (D * (D * diagonal 2 2)))) := by ring
    _ = _ := by rw [h₂, h₁, h₀]; ring

private theorem piece_telescope (N : ℕ) :
    (D ^ 2 - x ^ 3) * (∑ k ∈ range (N + 1), piece k) = D ^ 2 * piece 0 - x ^ 3 * piece N := by
  induction N with
  | zero => simp [sub_mul]
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, sub_mul, piece_step]
    ring

private theorem coeff_mul_range (F G : PowerSeries ℤ) (n : ℕ) :
    coeff n (F * G) = ∑ i ∈ range (n + 1), coeff i F * coeff (n - i) G := by
  rw [coeff_mul]
  exact Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j G) n

private theorem mul_U : (D ^ 2 - x ^ 3) * U = D ^ 2 * piece 0 := by
  ext n
  have h : coeff n ((D ^ 2 - x ^ 3) * U) =
      coeff n ((D ^ 2 - x ^ 3) * (∑ k ∈ range (n + 1), piece k)) := by
    simp only [coeff_mul_range]
    apply sum_congr rfl
    intro i hi
    rw [coeff_U_truncation (n - i) n (Nat.sub_le _ _)]
  rw [h, piece_telescope, map_sub, sub_eq_self]
  unfold piece
  rw [← mul_assoc, ← pow_add, coeff_X_pow_mul', ite_eq_right (by omega)]

private theorem one_sub_X_ne_zero : E ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

private theorem U_series : (D * (1 - 3 * x + x ^ 2)) * U = x ^ 6 := by
  have h := congrArg (fun P : PowerSeries ℤ => D * P) mul_U
  change D * ((D ^ 2 - x ^ 3) * U) = D * (D ^ 2 * piece 0) at h
  rw [piece_initial] at h
  apply mul_left_cancel₀ one_sub_X_ne_zero
  convert h using 1
  ring


/-- The convolution kernel with coefficient `n` in degree `n`. -/
private noncomputable def weight : PowerSeries ℤ := x * diagonal 1 1

private theorem coeff_weight (n : ℕ) : coeff n weight = (n : ℤ) := by
  rw [weight, coeff_x_mul]
  cases n with
  | zero => simp
  | succ n => simp [diagonal, Nat.choose_one_right, add_comm]

private theorem coeff_mul_weight (F : PowerSeries ℤ) (n : ℕ) :
    coeff n (F * weight) = ∑ i ∈ range n, coeff i F * ↑(n - i) := by
  simp only [coeff_mul_range, coeff_weight, sum_range_succ, Nat.sub_self, Nat.cast_zero,
    mul_zero, add_zero]

private theorem weight_mul : E ^ 2 * weight = x := by
  have h₁ : E * diagonal 1 1 = diagonal 1 0 := by simpa using diagonal_succ 1 0
  have h₀ : E * diagonal 1 0 = 1 := by simpa using diagonal_zero 1
  calc
    _ = x * (E * (E * diagonal 1 1)) := by unfold weight; ring
    _ = _ := by rw [h₁, h₀, mul_one]

private theorem coeff_V_base (n : ℕ) :
    coeff n ((x ^ 5 * diagonal 2 0) * weight) =
      ((∑ a ∈ Icc 2 (n - 4), 2 ^ (a - 2) * (n - a - 3) : ℕ) : ℤ) := by
  rw [coeff_mul_weight, Nat.cast_sum]
  simp only [coeff_X_pow_mul', diagonal, coeff_mk, Nat.zero_add, Nat.choose_zero_right,
    Nat.cast_one, one_mul]
  let s := (range n).filter fun i => 5 ≤ i
  trans ∑ i ∈ s, (2 : ℤ) ^ (i - 5) * ↑(n - i)
  · dsimp only [s]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  · refine sum_bij' (fun i _ => i - 3) (fun a _ => a + 3) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [s, mem_filter, mem_range] at hi
      simp only [mem_Icc]
      omega
    · intro a ha
      simp only [mem_Icc] at ha
      simp only [s, mem_filter, mem_range]
      omega
    · intro i hi
      simp only [s, mem_filter, mem_range] at hi
      omega
    · intro a _
      omega
    · intro i hi
      simp only [s, mem_filter, mem_range] at hi
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        show i - 3 - 2 = i - 5 by omega, show n - (i - 3) - 3 = n - i by omega]

private def vTerm (a k : ℕ) : ℕ :=
  Nat.choose (a - 2) (2 * k) * 2 ^ (a - 2 * k - 2) +
    Nat.choose (a - 2) (2 * k - 1) * 2 ^ (a - 2 * k - 1)

/-- In the positive-descent sum for `V`, put `m = a + k + 2`. The binomial term is then
the term of `U` at length `m` with `k` descents; its weight is `n - m`. -/
private theorem V_sum_reindex (n : ℕ) :
    (∑ a ∈ Icc 2 (n - 4), ∑ k ∈ Icc 1 (min (n - 3 - a) ((a - 1) / 2)),
        vTerm a k * (n - k - a - 2)) =
      ∑ m ∈ range n, ∑ k ∈ Icc 1 (m / 3 - 1), vTerm (m - k - 2) k * (n - m) := by
  simp only [sum_sigma']
  refine sum_bij' (fun q _ => ⟨q.1 + q.2 + 2, q.2⟩) (fun q _ => ⟨q.1 - q.2 - 2, q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, k⟩ h
    simp only [mem_sigma, mem_Icc, mem_range, le_min_iff] at h ⊢
    omega
  · rintro ⟨m, k⟩ h
    simp only [mem_sigma, mem_Icc, mem_range, le_min_iff] at h ⊢
    omega
  · rintro ⟨a, k⟩ _
    rw [show a + k + 2 - k - 2 = a by omega]
  · rintro ⟨m, k⟩ h
    simp only [mem_sigma, mem_range, mem_Icc] at h
    change (⟨m - k - 2 + k + 2, k⟩ : Σ _ : ℕ, ℕ) = ⟨m, k⟩
    rw [show m - k - 2 + k + 2 = m by omega]
  · rintro ⟨a, k⟩ _
    simp only
    rw [show n - k - a - 2 = n - (a + k + 2) by omega,
      show a + k + 2 - k - 2 = a by omega]

private theorem U_sum (m : ℕ) :
    (quadrupleUSet m 1).ncard = ∑ k ∈ Icc 1 (m / 3 - 1), vTerm (m - k - 2) k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [quadrupleUSet_zero]
  · rw [quadrupleUSet_quadrupleVSet_card_formulas.1 m hm]
    apply sum_congr rfl
    intro k _
    unfold vTerm
    rw [show m - k - 2 - 2 = m - k - 4 by omega,
      show m - k - 2 - 2 * k - 2 = m - 3 * k - 4 by omega,
      show m - k - 2 - 2 * k - 1 = m - 3 * k - 3 by omega]

private theorem V_zero : quadrupleVSet 0 1 = ∅ := by
  ext w
  simp [quadrupleVSet, weakAscentAvoiders, List.length_eq_zero_iff, List.getD]

private theorem V_convolution : V = (x ^ 5 * diagonal 2 0) * weight + U * weight := by
  ext n
  rw [map_add, coeff_V_base, coeff_mul_weight, coeff_mk]
  simp only [coeff_mk, ← Nat.cast_mul, ← Nat.cast_sum, ← Nat.cast_add, Int.ofNat_inj]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [V_zero]
  · rw [quadrupleUSet_quadrupleVSet_card_formulas.2.1 n hn]
    congr 1
    change (∑ a ∈ Icc 2 (n - 4), ∑ k ∈ Icc 1 (min (n - 3 - a) ((a - 1) / 2)),
      vTerm a k * (n - k - a - 2)) = _
    rw [V_sum_reindex]
    simp only [U_sum, sum_mul]

/-- The convolution formula for `V` gives the same series as the telescoping formula for `U`. -/
private theorem V_eq_U : V = U := by
  have h₀ : D * diagonal 2 0 = 1 := by simpa using diagonal_zero 2
  have hD : D ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  apply mul_left_cancel₀ (mul_ne_zero hD (pow_ne_zero 2 one_sub_X_ne_zero))
  calc
    _ = (x ^ 5 * (D * diagonal 2 0) + D * U) * (E ^ 2 * weight) := by
      rw [V_convolution]
      ring
    _ = _ := by
      rw [h₀, weight_mul, mul_one]
      calc
        _ = x ^ 6 + D * U * x := by ring
        _ = _ := by rw [← U_series]; ring

private theorem recurrence_of_series (f : ℕ → ℕ)
    (h : (D * (1 - 3 * x + x ^ 2)) * PowerSeries.mk (fun n => (f n : ℤ)) = x ^ 6)
    (n : ℕ) (hn : 7 ≤ n) :
    (f n : ℤ) = 5 * f (n - 1) - 7 * f (n - 2) + 2 * f (n - 3) := by
  have hpoly : D * (1 - 3 * x + x ^ 2) =
      1 - C 5 * x + C 7 * x ^ 2 - C 2 * x ^ 3 := by
    simp only [map_ofNat]
    ring
  rw [hpoly] at h
  have hh := congrArg (coeff n) h
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
    coeff_x_mul, coeff_X_pow_mul', ite_eq_left (show 1 ≤ n by omega),
    ite_eq_left (show 2 ≤ n by omega), ite_eq_left (show 3 ≤ n by omega), coeff_mk,
    coeff_X_pow, ite_eq_right (show n ≠ 6 by omega)] at hh
  omega

private theorem u_initial : (∀ j ≤ 5, (quadrupleUSet j 1).ncard = 0) ∧
    (quadrupleUSet 6 1).ncard = 1 := by
  constructor
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · simp [quadrupleUSet_zero]
    · rw [quadrupleUSet_quadrupleVSet_card_formulas.1 j hp,
        show j / 3 - 1 = 0 by omega]
      simp
  · rw [quadrupleUSet_quadrupleVSet_card_formulas.1 6 (by decide)]
    decide

private theorem counts_eq (n : ℕ) : (quadrupleVSet n 1).ncard = (quadrupleUSet n 1).ncard := by
  simpa only [coeff_mk, Int.ofNat_inj] using congrArg (coeff n) V_eq_U

end QuadrupleRecurrence

open QuadrupleRecurrence in
/-- **Recurrence for $|U_{n,1}|$ and $|V_{n,1}|$ (Lemma 2).** Let $f$ be either of the
sequences $u_n = |U_{n,1}|$ and $v_n = |V_{n,1}|$. Then $f_j = 0$ for every $j \le 5$,
$f_6 = 1$, and $f_n = 5 f_{n-1} - 7 f_{n-2} + 2 f_{n-3}$ for every $n \ge 7$.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Lemma 2 (`integers-2025-A80-lem-2`). -/
public theorem quadrupleUSet_quadrupleVSet_recurrence :
    ∀ f ∈ [fun n => (quadrupleUSet n 1).ncard, fun n => (quadrupleVSet n 1).ncard],
      (∀ j ≤ 5, f j = 0) ∧ f 6 = 1 ∧
        ∀ n, 7 ≤ n → (f n : ℤ) = 5 * f (n - 1) - 7 * f (n - 2) + 2 * f (n - 3) := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨u_initial.1, u_initial.2, recurrence_of_series _ U_series⟩
  · refine ⟨fun j hj => (counts_eq j).trans (u_initial.1 j hj),
      (counts_eq 6).trans u_initial.2, recurrence_of_series _ ?_⟩
    simpa only [V_eq_U] using U_series

end MetaMathlibExt
