/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.Basic
import Mathlib.Data.Nat.Find

/-!
# Size of the greedy LZ77 factorization

Earlier occurrences are matched against the entire text, allowing overlap.

This module proves `Cslib.Algorithms.Lean.LZ77.exists_greedyFactorization_size_minimal`: every
finite text has a greedy factorization, all greedy factorizations have the same number of
phrases, and that number is at most the number of phrases of every factorization.

The proof compares end positions. If a phrase of an arbitrary factorization starts no later
than a greedy phrase and ends after it, then shifting its earlier occurrence gives a phrase at
the greedy start with an earlier occurrence, so the greedy phrase reaches at least as far.
Thus after each step the greedy factorization is ahead, which gives minimality, and the
uniqueness of the size follows from minimality applied in both directions.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LZ77

/-- A phrase has an occurrence whose zero-based start is strictly earlier than `start`.
The source need not end before `start` or begin at a phrase boundary. -/
def EarlierOccurrence {α : Type*} (text phrase : List α) (start : ℕ) : Prop :=
  ∃ source : ℕ, source < start ∧ StringMatching.MatchAt phrase text source

/-- A factorization into nonempty phrases, each a singleton or a copy from an earlier start. -/
def IsFactorization {α : Type*} (text : List α) (phrases : List (List α)) : Prop :=
  phrases.flatten = text ∧
    ∀ i : Fin phrases.length,
      phrases[i] ≠ [] ∧
        (phrases[i].length = 1 ∨
          EarlierOccurrence text phrases[i] (phrases.take i.val).flatten.length)

/-- At each phrase start, if a nonempty prefix has an earlier occurrence, take a longest such
prefix; otherwise take the next symbol. -/
def IsGreedyFactorization {α : Type*} (text : List α) (phrases : List (List α)) : Prop :=
  IsFactorization text phrases ∧
    ∀ i : Fin phrases.length,
      let start := (phrases.take i.val).flatten.length
      let phrase := phrases[i]
      (EarlierOccurrence text phrase start ∧
        ∀ candidate : List α, StringMatching.MatchAt candidate text start →
          EarlierOccurrence text candidate start → candidate.length ≤ phrase.length) ∨
      (phrase.length = 1 ∧
        ∀ candidate : List α, StringMatching.MatchAt candidate text start →
          candidate ≠ [] → ¬EarlierOccurrence text candidate start)

section Helpers

variable {α : Type*}

/-- A property holds for every phrase at its start, the phrases being laid out from `s`. -/
private def AllAt (P : ℕ → List α → Prop) (s : ℕ) (ps : List (List α)) : Prop :=
  ∀ i : Fin ps.length, P (s + (ps.take i.val).flatten.length) ps[i]

/-- The factorization condition on one phrase at a start. -/
private def PhraseOK (text : List α) (t : ℕ) (p : List α) : Prop :=
  p ≠ [] ∧ (p.length = 1 ∨ EarlierOccurrence text p t)

/-- The greedy condition on one nonempty phrase at a start. -/
private def GreedyOK (text : List α) (t : ℕ) (q : List α) : Prop :=
  q ≠ [] ∧
    ((EarlierOccurrence text q t ∧
        ∀ c : List α, StringMatching.MatchAt c text t →
          EarlierOccurrence text c t → c.length ≤ q.length) ∨
      (q.length = 1 ∧
        ∀ c : List α, StringMatching.MatchAt c text t → c ≠ [] → ¬EarlierOccurrence text c t))

private lemma allAt_nil (P : ℕ → List α → Prop) (s : ℕ) : AllAt P s [] :=
  fun i => i.elim0

private lemma allAt_cons (P : ℕ → List α → Prop) (s : ℕ) (p : List α) (ps : List (List α)) :
    AllAt P s (p :: ps) ↔ P s p ∧ AllAt P (s + p.length) ps := by
  delta AllAt
  simp [Fin.forall_fin_succ, Nat.add_assoc]

private lemma flatten_cons_eq_drop {text p : List α} {ps : List (List α)} {s : ℕ}
    (h : (p :: ps).flatten = text.drop s) :
    p <+: text.drop s ∧ ps.flatten = text.drop (s + p.length) := by
  rw [List.flatten_cons] at h
  refine ⟨⟨ps.flatten, h⟩, ?_⟩
  have h' := congrArg (List.drop p.length) h
  rw [List.drop_left, List.drop_drop] at h'
  exact h'

/-- Shifting an earlier occurrence forward by `d` positions inside the phrase. -/
private lemma earlierOccurrence_drop {text p : List α} {s d : ℕ}
    (h : EarlierOccurrence text p s) (hd : d ≤ p.length) :
    EarlierOccurrence text (p.drop d) (s + d) := by
  obtain ⟨src, hsrc, hsn, hpre⟩ := h
  have hl := hpre.length_le
  rw [List.length_drop] at hl
  refine ⟨src + d, by omega, by omega, ?_⟩
  have := hpre.drop d
  rwa [List.drop_drop] at this

/-- A nonempty prefix at `s` with an earlier occurrence is no longer than the greedy phrase. -/
private lemma length_le_of_greedyOK {text c q : List α} {s : ℕ} (hne : c ≠ [])
    (hc : c <+: text.drop s) (hce : EarlierOccurrence text c s) (hq : GreedyOK text s q) :
    c.length ≤ q.length := by
  have hl := hc.length_le
  have hpos := List.length_pos_of_ne_nil hne
  rw [List.length_drop] at hl
  have hm : StringMatching.MatchAt c text s := ⟨by omega, hc⟩
  rcases hq.2 with h | h
  · exact h.2 c hm hce
  · exact absurd hce (h.2 c hm hne)

/-- The greedy phrase reaches at least as far as any phrase starting no later. -/
private lemma reach_le {text p q : List α} {s s' : ℕ} (hp : PhraseOK text s' p)
    (hpp : p <+: text.drop s') (hq : GreedyOK text s q) (hss : s' ≤ s) :
    s' + p.length ≤ s + q.length := by
  have hq0 := List.length_pos_of_ne_nil hq.1
  rcases hp.2 with h | h
  · omega
  rcases le_or_gt p.length (s - s') with hd | hlt
  · omega
  have hce := earlierOccurrence_drop h hlt.le
  have hcp := hpp.drop (s - s')
  rw [List.drop_drop] at hcp
  rw [Nat.add_sub_cancel' hss] at hce hcp
  have hne : p.drop (s - s') ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [List.length_drop]
    exact Nat.sub_pos_of_lt hlt
  have := length_le_of_greedyOK hne hcp hce hq
  rw [List.length_drop] at this
  omega

/-- A greedy layout from a position at or after that of a factorization uses no more phrases. -/
private lemma length_le_of_ahead (text : List α) :
    ∀ (ps gs : List (List α)) (s s' : ℕ), ps.flatten = text.drop s' →
      AllAt (PhraseOK text) s' ps → gs.flatten = text.drop s → AllAt (GreedyOK text) s gs →
      s' ≤ s → gs.length ≤ ps.length := by
  intro ps
  induction ps <;> intro gs s s' hpf hpa hgf hga hss <;> cases gs
  case nil.nil | cons.nil => exact Nat.zero_le _
  case nil.cons =>
    rw [allAt_cons] at hga
    have hlen := congrArg List.length hpf
    simp only [List.flatten_nil, List.length_nil, List.length_drop] at hlen
    rw [List.drop_eq_nil_of_le (by omega), List.flatten_cons, List.append_eq_nil_iff] at hgf
    exact (hga.1.1 hgf.1).elim
  case cons.cons p ps ih q gs =>
    rw [allAt_cons] at hpa hga
    obtain ⟨hpp, hpf'⟩ := flatten_cons_eq_drop hpf
    exact Nat.succ_le_succ (ih gs _ _ hpf' hpa.2 (flatten_cons_eq_drop hgf).2 hga.2
      (reach_le hpa.1 hpp hga.1 hss))

/-- At every position inside the text there is a greedy phrase. -/
private lemma exists_greedyOK (text : List α) (s : ℕ) (hs : s < text.length) :
    ∃ q, q <+: text.drop s ∧ GreedyOK text s q := by
  classical
  let P : ℕ → Prop := fun k => EarlierOccurrence text ((text.drop s).take k) s
  let k := Nat.findGreatest P (text.length - s)
  have bound (c : List α) (hc : StringMatching.MatchAt c text s)
      (he : EarlierOccurrence text c s) : c.length ≤ k := by
    apply Nat.le_findGreatest
    · simpa using hc.2.length_le
    · unfold P
      rwa [← List.prefix_iff_eq_take.mp hc.2]
  by_cases hk : k = 0
  · have hlen : ((text.drop s).take 1).length = 1 := by
      rw [List.length_take, List.length_drop, min_eq_left (by omega)]
    refine ⟨_, List.take_prefix _ _, List.ne_nil_of_length_pos (by omega), Or.inr ⟨hlen, ?_⟩⟩
    intro c hc hn he
    exact (List.length_pos_of_ne_nil hn).not_ge ((bound c hc he).trans_eq hk)
  · have hle : k ≤ text.length - s := Nat.findGreatest_le _
    have hlen : ((text.drop s).take k).length = k := by
      rw [List.length_take, List.length_drop, min_eq_left hle]
    have hcopy : P k := Nat.findGreatest_of_ne_zero (P := P) (n := text.length - s) rfl hk
    refine ⟨_, List.take_prefix _ _, List.ne_nil_of_length_pos (by omega), Or.inl ⟨hcopy, ?_⟩⟩
    rw [hlen]
    exact bound

/-- A greedy layout of the suffix starting at any position exists. -/
private lemma exists_greedy_from (text : List α) :
    ∀ m s, text.length - s = m →
      ∃ gs : List (List α), gs.flatten = text.drop s ∧ AllAt (GreedyOK text) s gs := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s hm
    by_cases hs : s < text.length
    · obtain ⟨q, hqp, hq⟩ := exists_greedyOK text s hs
      have hq0 := List.length_pos_of_ne_nil hq.1
      obtain ⟨gs, hgf, hga⟩ := ih (text.length - (s + q.length)) (by omega) (s + q.length) rfl
      refine ⟨q :: gs, ?_, (allAt_cons _ _ _ _).mpr ⟨hq, hga⟩⟩
      rw [List.flatten_cons, hgf, ← List.drop_drop]
      exact List.prefix_iff_eq_append.mp hqp
    · exact ⟨[], by rw [List.drop_eq_nil_of_le (by omega), List.flatten_nil], allAt_nil _ _⟩

private lemma allAt_of_isFactorization {text : List α} {ps : List (List α)}
    (h : IsFactorization text ps) : AllAt (PhraseOK text) 0 ps := fun i => by
  rw [Nat.zero_add]
  exact h.2 i

private lemma allAt_of_isGreedyFactorization {text : List α} {gs : List (List α)}
    (h : IsGreedyFactorization text gs) : AllAt (GreedyOK text) 0 gs := fun i => by
  rw [Nat.zero_add]
  exact ⟨(h.1.2 i).1, h.2 i⟩

private lemma isGreedyFactorization_of_allAt {text : List α} {gs : List (List α)}
    (hf : gs.flatten = text) (h : AllAt (GreedyOK text) 0 gs) :
    IsGreedyFactorization text gs := by
  delta AllAt at h
  simp only [Nat.zero_add] at h
  refine ⟨⟨hf, fun i => ⟨(h i).1, ?_⟩⟩, fun i => (h i).2⟩
  exact (h i).2.elim (fun he => Or.inr he.1) (fun hu => Or.inl hu.1)

end Helpers

/-- **Size of the greedy LZ77 factorization.** Every finite text has a greedy factorization.
Its number of phrases, denoted `z(T)`, is the same for every greedy factorization and is
at most the number of phrases in every factorization into single symbols or phrases with
earlier occurrences. Starts are zero-based, and source occurrences may overlap their phrases.
The empty text is included; no finiteness assumption on the alphabet is needed.

Sources: Abraham Lempel and Jacob Ziv, "On the Complexity of Finite Sequences",
IEEE Transactions on Information Theory 22(1) (1976); Dominik Kempa and Nicola Prezza,
"At the Roots of Dictionary Compression: String Attractors", STOC (2018),
arXiv:1710.10964. The overlap-permitted convention here is that of the ATLAS page
"Size z of the greedy LZ77 factorization"; Kempa and Prezza use nonoverlapping sources. -/
public theorem exists_greedyFactorization_size_minimal {α : Type*} (text : List α) :
    ∃ z : ℕ,
      (∃ phrases : List (List α), IsGreedyFactorization text phrases) ∧
      (∀ phrases : List (List α), IsGreedyFactorization text phrases → phrases.length = z) ∧
      (∀ phrases : List (List α), IsFactorization text phrases → z ≤ phrases.length) := by
  obtain ⟨gs, hgf, hga⟩ := exists_greedy_from text (text.length - 0) 0 rfl
  rw [List.drop_zero] at hgf
  have hg := isGreedyFactorization_of_allAt hgf hga
  have minimal {g p : List (List α)} (h : IsGreedyFactorization text g)
      (hp : IsFactorization text p) : g.length ≤ p.length :=
    length_le_of_ahead text p g 0 0 (by simpa using hp.1) (allAt_of_isFactorization hp)
      (by simpa using h.1.1) (allAt_of_isGreedyFactorization h) le_rfl
  exact ⟨gs.length, ⟨gs, hg⟩, fun _ hp => le_antisymm (minimal hp hg.1) (minimal hg hp.1),
    fun _ => minimal hg⟩

end Cslib.Algorithms.Lean.LZ77
