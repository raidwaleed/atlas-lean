/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MallowsRepresentation
public import MathlibExt.NumberTheory.ContinuedFractions.SternBrocot

/-!
# Transitivity for Mallows paths and continued fractions

A Mallows step consumes either one or two Stern–Brocot letters. Tracking the parity of the
endpoints makes this a finite-state code. Continued-fraction digits instead record lengths
of maximal constant runs in the same binary word.
-/

namespace MetaMathlibExt

namespace MallowsCoding

variable {A S : Type*}

-- A block starting at a specified position, in a form suited to prefix induction.
private def Reads (x : ℕ → A) (i : ℕ) : List A → Prop
  | [] => True
  | c :: w => x i = c ∧ Reads x (i + 1) w

private theorem reads_iff {x : ℕ → A} {i : ℕ} {w : List A} :
    Reads x i w ↔ InfiniteWord.factorList x w.length i = w := by
  induction w generalizing i with
  | nil => simp [Reads, InfiniteWord.factorList]
  | cons c w ih =>
    simp only [Reads, List.length_cons, InfiniteWord.factorList, List.ofFn_succ,
      InfiniteWord.factor_apply, Fin.val_zero, Nat.add_zero, Fin.val_succ, List.cons.injEq]
    apply and_congr_right
    intro _head
    rw [ih]
    change (List.ofFn fun j : Fin w.length => x (i + 1 + j.val)) = w ↔ _
    simp only [Nat.succ_add, Nat.add_succ]

private theorem factor_iff {x : ℕ → A} {w : List A} :
    InfiniteWord.IsFactor w x ↔ ∃ i, Reads x i w :=
  exists_congr fun _ => (reads_iff (w := w)).symm

private theorem reads_append {x : ℕ → A} {i : ℕ} {u v : List A} :
    Reads x i (u ++ v) ↔ Reads x i u ∧ Reads x (i + u.length) v := by
  induction u generalizing i with
  | nil => simp [Reads]
  | cons c u ih => simp only [List.cons_append, Reads, ih, List.length_cons, and_assoc,
      Nat.succ_add, Nat.add_succ]

-- A deterministic annotation of a word has a state from which all allowed blocks start.
-- Otherwise extend a forbidden prefix, excluding one possible initial state at a time.
private theorem universalState {step : S → A → S} {x : ℕ → A} {s : ℕ → S}
    (transition : ∀ i, s (i + 1) = step (s i) (x i)) (states : List S) (cover : ∀ q, q ∈ states)
    (P : A → Prop) (full : ∀ w : List A, (∀ c ∈ w, P c) → ∃ i, Reads x i w) :
    ∃ q, ∀ w : List A, (∀ c ∈ w, P c) → ∃ i, s i = q ∧ Reads x i w := by
  classical
  have walk (w : List A) (i : ℕ) (hw : Reads x i w) : s (i + w.length) = w.foldl step (s i) := by
    induction w generalizing i with
    | nil => simp
    | cons c w ih =>
      obtain ⟨hc, ht⟩ := hw
      simpa only [List.length_cons, Nat.add_succ, Nat.succ_add, List.foldl_cons, transition i,
        hc] using ih (i + 1) ht
  by_contra! missing
  have forbid (qs : List S) : ∃ u : List A, (∀ c ∈ u, P c) ∧
      ∀ i, Reads x i u → s i ∉ qs := by
    induction qs with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons q qs ih =>
      obtain ⟨u, hu, hq⟩ := ih
      obtain ⟨v, hv, hn⟩ := missing (u.foldl step q)
      refine ⟨u ++ v, ?_, ?_⟩
      · intro c hc
        exact (List.mem_append.mp hc).elim (hu c) (hv c)
      intro i h
      obtain ⟨hp, ht⟩ := (reads_append (u := u) (v := v)).mp h
      simp only [List.mem_cons, not_or]
      refine ⟨fun he => ?_, hq i hp⟩
      exact hn _ ((walk u i hp).trans (congrArg (u.foldl step) he)) ht
  obtain ⟨w, hw, hn⟩ := forbid states
  obtain ⟨i, hi⟩ := full w hw
  exact hn i hi (cover (s i))

local notation "B" => SternBrocotLetter
local notation "T" => MallowsLetter

-- The left endpoint is even in state true. Only a middle step exchanges the parities.
private def turn (s : Bool) : T → Bool
  | .L | .R => s
  | .M => !s

private def code : Bool → T → List B
  | true, .L => [.L]
  | true, .M => [.R, .L]
  | true, .R => [.R, .R]
  | false, .L => [.L, .L]
  | false, .M => [.L, .R]
  | false, .R => [.R]

private def expand (s : Bool) : List T → List B
  | [] => []
  | c :: w => code s c ++ expand (turn s c) w

private noncomputable def side (α : ℝ) (i : ℕ) := decide ((mallowsInterval α i).1.1 % 2 = 0)

private theorem parity (α : ℝ) (i : ℕ) :
    ((mallowsInterval α i).1.1 + (mallowsInterval α i).2.1) % 2 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [mallowsInterval]
    cases mallowsChoose α (mallowsInterval α i) <;>
      simp only [mallowsChild, mallowsInsert] <;> split <;> simp only <;> omega

private theorem side_step (α : ℝ) (i : ℕ) :
    side α (i + 1) = turn (side α i) (mallowsRep α i) := by
  have aux (g : (ℕ × ℕ) × (ℕ × ℕ)) (c : T) (hp : (g.1.1 + g.2.1) % 2 = 1) :
      decide ((mallowsChild g c).1.1 % 2 = 0) = turn (decide (g.1.1 % 2 = 0)) c := by
    cases c <;> by_cases hs : g.1.1 % 2 = 0 <;>
      simp [mallowsChild, mallowsInsert, hs, turn] <;> omega
  exact aux _ _ (parity α i)

private noncomputable def clock (α : ℝ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => clock α i + (code (side α i) (mallowsRep α i)).length

private theorem label_order (α : ℝ) (i : ℕ) :
    let g := mallowsInterval α i
    natPairToReal (mallowsInsert g.1 g.2).1 < natPairToReal (mallowsInsert g.1 g.2).2 := by
  have path (n : ℕ) : ∃ w, mallowsInterval α n = mallowsNode w := by
    induction n with
    | zero => exact ⟨[], rfl⟩
    | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨w ++ [mallowsRep α n], by rw [mallowsInterval, mallowsRep, hw]; simp [mallowsNode]⟩
  obtain ⟨w, hw⟩ := path i
  simpa only [hw, mallowsLabel] using mallowsTree_label_unique_order.2.1 w

private theorem split_step (α : ℝ) (i j : ℕ) (he : sternBrocotInterval α j = mallowsInterval α i) :
    let u := code (side α i) (mallowsRep α i)
    Reads (sternBrocotRep α) j u ∧ sternBrocotInterval α (j + u.length) =
      mallowsInterval α (i + 1) := by
  let g := mallowsInterval α i
  let p := natPairToReal (mallowsInsert g.1 g.2).1
  let q := natPairToReal (mallowsInsert g.1 g.2).2
  have hpq : p < q := label_order α i
  have next (n : ℕ) : sternBrocotInterval α (n + 1) =
      sternBrocotChild (sternBrocotInterval α n) (sternBrocotRep α n) := rfl
  have choice (n : ℕ) : sternBrocotRep α n =
      (if α < natPairToReal (gapMediant (sternBrocotInterval α n)) then .L else .R) := rfl
  change sternBrocotInterval α j = g at he
  change let c := mallowsChoose α g; let u := code (decide (g.1.1 % 2 = 0)) c
         Reads (sternBrocotRep α) j u ∧ sternBrocotInterval α (j + u.length) = mallowsChild g c
  by_cases hs : g.1.1 % 2 = 0 <;> rcases lt_or_ge α p with h | h <;>
    rcases lt_or_ge α q with h' | h' <;> try exact ((h.trans hpq).not_ge h').elim
  all_goals
    simp only [p, q, mallowsInsert, hs, ↓reduceIte] at h h'
    simp only [mallowsChoose, mallowsInsert, hs, ↓reduceIte, decide_true, decide_false,
      h, h', not_lt_of_ge, code, List.length_cons, List.length_nil,
      Reads, and_true, Nat.add_succ, Nat.add_zero]
    simp [next, choice, he, sternBrocotChild, gapMediant, mallowsChild,
      mallowsInsert, hs, two_mul, Nat.add_assoc, h, h', not_lt_of_ge] at *
  all_goals simp_all [not_lt_of_ge]

private theorem aligned (α : ℝ) (i : ℕ) :
    sternBrocotInterval α (clock α i) = mallowsInterval α i := by
  induction i with
  | zero => rfl
  | succ i ih => exact (split_step α i _ ih).2

private theorem chunk (α : ℝ) (i : ℕ) :
    Reads (sternBrocotRep α) (clock α i) (code (side α i) (mallowsRep α i)) :=
  (split_step α i _ (aligned α i)).1

private theorem unique_chunk {x : ℕ → B} {j : ℕ} {s : Bool} {c d : T}
    (hc : Reads x j (code s c)) (hd : Reads x j (code s d)) : c = d := by
  cases s <;> cases c <;> cases d <;> simp_all [code, Reads]

private theorem reads_expand {α : ℝ} {i : ℕ} {w : List T} :
    Reads (sternBrocotRep α) (clock α i) (expand (side α i) w) ↔ Reads (mallowsRep α) i w := by
  induction w generalizing i with
  | nil => rfl
  | cons c w ih =>
    rw [expand, reads_append]
    constructor
    · rintro ⟨hc, ht⟩
      obtain rfl := unique_chunk (chunk α i) hc
      exact ⟨rfl, (ih (i := i + 1)).mp (by simpa only [clock, side_step] using ht)⟩
    · rintro ⟨rfl, ht⟩
      exact ⟨chunk α i, by simpa only [clock, side_step] using (ih (i := i + 1)).mpr ht⟩

-- Every binary prefix can be completed to whole Mallows codewords in either state.
private theorem complete_prefix (s : Bool) (v : List B) :
    ∃ (w : List T) (r : List B), expand s w = v ++ r := by
  cases v with
  | nil => exact ⟨[], [], rfl⟩
  | cons b v =>
    by_cases h : (s = true ∧ b = .L) ∨ (s = false ∧ b = .R)
    · obtain ⟨w, r, hw⟩ := complete_prefix s v
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨.L :: w, r, by simp [expand, turn, code, hw]⟩
      · exact ⟨.R :: w, r, by simp [expand, turn, code, hw]⟩
    · cases v with
      | nil =>
        cases s <;> cases b <;> simp at h <;>
          first | exact ⟨[.L], [.L], rfl⟩ | exact ⟨[.R], [.R], rfl⟩
      | cons d v =>
        obtain ⟨w, r, hw⟩ := complete_prefix (decide (d = .R)) v
        cases s <;> cases b <;> cases d <;> simp at h <;>
          first | exact ⟨.L :: w, r, by simpa [expand, code, turn] using hw⟩
                | exact ⟨.M :: w, r, by simpa [expand, code, turn] using hw⟩
                | exact ⟨.R :: w, r, by simpa [expand, code, turn] using hw⟩
termination_by v.length

private theorem locate (n : ℕ → ℕ) (hz : n 0 = 0) (inc : ∀ k, n k < n (k + 1)) (j : ℕ) :
    ∃ k, n k ≤ j ∧ j < n (k + 1) := by
  induction j with
  | zero => exact ⟨0, hz.le, by simpa only [hz] using inc 0⟩
  | succ j ih =>
    obtain ⟨k, hlo, hhi⟩ := ih
    by_cases h : j + 1 < n (k + 1)
    · exact ⟨k, by omega, h⟩
    · exact ⟨k + 1, by omega, by have hnext := inc (k + 1); omega⟩

-- The second bit records an unfinished two-letter codeword.
private def advance (q : Bool × Bool) (b : B) : Bool × Bool :=
  if q.2 then (decide (b = .R), false)
  else (q.1, decide (b = if q.1 then .R else .L))

private def phase (x : ℕ → B) : ℕ → Bool × Bool
  | 0 => (true, false)
  | j + 1 => advance (phase x j) (x j)

private theorem phase_start (α : ℝ) (i : ℕ) :
    phase (sternBrocotRep α) (clock α i) = (side α i, false) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hc := chunk α i
    rw [clock, side_step]
    generalize hs : side α i = s at ih hc ⊢
    generalize he : mallowsRep α i = c at hc ⊢
    cases s <;> cases c <;> simp [code, Reads] at hc <;> simp_all [code, phase, advance, turn]

private theorem boundary {α : ℝ} {j : ℕ} (hj : (phase (sternBrocotRep α) j).2 = false) :
    ∃ i, clock α i = j := by
  have inc (i : ℕ) : clock α i < clock α (i + 1) := by
    rw [clock]
    cases side α i <;> cases mallowsRep α i <;> simp [code]
  obtain ⟨i, hlo, hhi⟩ := locate _ rfl inc j
  refine ⟨i, ?_⟩
  by_contra h
  have hc := chunk α i
  have hp := phase_start α i
  rw [clock] at hhi
  generalize hs : side α i = s at hc hp hhi
  generalize he : mallowsRep α i = c at hc hhi
  cases s <;> cases c <;> simp [code] at hhi <;> try omega
  all_goals
    have hpos : j = clock α i + 1 := by omega
    simp [code, Reads] at hc
    simp_all [phase, advance]

private theorem binary_iff {α : ℝ} :
    (∀ w : List T, ∃ i, Reads (mallowsRep α) i w) ↔
      ∀ v : List B, ∃ j, Reads (sternBrocotRep α) j v := by
  constructor
  · intro full v
    obtain ⟨s, hs⟩ := universalState (side_step α) [true, false] (fun q => by cases q <;> simp)
      (fun _ => True) (fun w _ => full w)
    obtain ⟨w, r, hw⟩ := complete_prefix s v
    obtain ⟨i, hi, hr⟩ := hs w (by simp)
    have hb := (reads_expand (α := α) (i := i) (w := w)).mpr hr
    rw [hi, hw] at hb
    exact ⟨_, ((reads_append (u := v) (v := r)).mp hb).1⟩
  · intro full w
    obtain ⟨⟨s, p⟩, hs⟩ := universalState (x := sternBrocotRep α) (s := phase (sternBrocotRep α))
      (step := advance) (fun _ => rfl) [(true, false), (true, true), (false, false), (false, true)]
      (fun ⟨a, b⟩ => by cases a <;> cases b <;> simp) (fun _ => True) (fun v _ => full v)
    have finish (j : ℕ) (t : Bool) (hp : phase (sternBrocotRep α) j = (t, false))
        (hr : Reads (sternBrocotRep α) j (expand t w)) : ∃ i, Reads (mallowsRep α) i w := by
      obtain ⟨i, rfl⟩ := boundary (congrArg Prod.snd hp)
      have he := congrArg Prod.fst ((phase_start α i).symm.trans hp)
      exact ⟨i, (reads_expand (α := α) (i := i) (w := w)).mp (by rwa [show side α i = t from he])⟩
    cases p with
    | false =>
      obtain ⟨j, hj, hv⟩ := hs (expand s w) (by simp)
      exact finish j s hj hv
    | true =>
      obtain ⟨j, hj, hb, hv⟩ := hs (.L :: expand false w) (by simp)
      exact finish (j + 1) false (by simp [phase, hj, hb, advance]) hv

-- Restore the omitted first left step, so that even the first run has its full length.
private noncomputable def padded (α : ℝ) : ℕ → B
  | 0 => .L
  | n + 1 => sternBrocotRep α n

private theorem padded_full {α : ℝ} :
    (∀ w, ∃ j, Reads (sternBrocotRep α) j w) ↔ ∀ w, ∃ j, Reads (padded α) j w := by
  have shift (w : List B) (j : ℕ) : Reads (sternBrocotRep α) j w ↔ Reads (padded α) (j + 1) w := by
    induction w generalizing j with
    | nil => rfl
    | cons c w ih => exact and_congr Iff.rfl (ih (j + 1))
  constructor
  · intro h w
    obtain ⟨j, hj⟩ := h w
    exact ⟨_, (shift w j).mp hj⟩
  · intro h w
    obtain ⟨j, _, hj⟩ := h (.L :: w)
    exact ⟨j, (shift w j).mpr hj⟩

private def opposite : B → B
  | .L => .R
  | .R => .L

private theorem opposite_ne (b : B) : opposite b ≠ b := by cases b <;> decide

private def color (k : ℕ) : B := if Even k then .L else .R

private theorem color_step (k : ℕ) : color (k + 1) = opposite (color k) := by
  by_cases hk : Even k <;> simp [color, Nat.even_add_one, hk, opposite]

private def origin (a : ℕ → ℕ) (k : ℕ) := ∑ t ∈ Finset.range k, a t

private theorem origin_step (a : ℕ → ℕ) (k : ℕ) : origin a (k + 1) = origin a k + a k :=
  Finset.sum_range_succ a k

private theorem reads_copies {x : ℕ → A} {i n : ℕ} {c : A} :
    Reads x i (List.replicate n c) ↔ ∀ t < n, x (i + t) = c := by
  induction n generalizing i with
  | zero => simp [Reads]
  | succ n ih =>
    rw [List.replicate_succ, Reads, ih]
    constructor
    · rintro ⟨hc, ht⟩ (t | t) h
      · simpa using hc
      · simpa only [Nat.succ_add, Nat.add_succ] using ht t (by omega)
    · intro h
      exact ⟨by simpa using h 0 (by omega), fun t ht => by
        simpa only [Nat.succ_add, Nat.add_succ] using h (t + 1) (by omega)⟩

-- The extra final letter witnesses the end of the last prescribed run.
private def marked (b : B) : List ℕ → List B
  | [] => [b]
  | n :: w => List.replicate n b ++ marked (opposite b) w

private theorem marked_head {x : ℕ → B} {j : ℕ} {b : B} (w : List ℕ)
    (hw : ∀ c ∈ w, 0 < c) (h : Reads x j (marked b w)) : x j = b := by
  cases w with
  | nil => exact h.1
  | cons n w =>
    have hn := hw n List.mem_cons_self
    obtain ⟨hrep, _⟩ := reads_append.mp h
    simpa using reads_copies.mp hrep 0 hn

private theorem prescribe (b : B) (v : List B) : ∃ (n : ℕ) (w : List ℕ) (r : List B),
    0 < n ∧ (∀ c ∈ w, 0 < c) ∧ marked b (n :: w) = (b :: v) ++ r := by
  induction v generalizing b with
  | nil => exact ⟨1, [], [opposite b], Nat.one_pos, by simp, rfl⟩
  | cons c v ih =>
    obtain ⟨n, w, r, hn, hw, he⟩ := ih c
    by_cases h : b = c
    · subst c
      exact ⟨n + 1, w, r, by omega, hw, by simpa [marked, List.replicate_succ] using he⟩
    · have ht : opposite b = c := by cases b <;> cases c <;> simp_all [opposite]
      exact ⟨1, n :: w, r, Nat.one_pos, by simpa using And.intro hn hw, by
        simpa only [marked, List.replicate_one, List.singleton_append, ht, List.cons_append,
          List.nil_append, List.cons.injEq, true_and] using he⟩

private theorem digit_iff {a : ℕ → ℕ} {x : ℕ → B} (pos : ∀ k, 0 < a k)
    (run : ∀ j k, origin a k ≤ j → j < origin a (k + 1) → x j = color k) :
    (∀ v, ∃ j, Reads x j v) ↔ ∀ w, (∀ c ∈ w, 0 < c) → ∃ k, Reads a k w := by
  have inc (k : ℕ) : origin a k < origin a (k + 1) := by
    rw [origin_step]
    exact Nat.lt_add_of_pos_right (pos k)
  have start (k : ℕ) : x (origin a k) = color k := run _ _ le_rfl (inc k)
  have copies (k : ℕ) : Reads x (origin a k) (List.replicate (a k) (color k)) := by
    apply reads_copies.mpr
    intro t ht
    exact run _ k (by omega) (by rw [origin_step]; omega)
  have decode (w : List ℕ) (hw : ∀ c ∈ w, 0 < c) (k : ℕ) :
      Reads x (origin a k) (marked (color k) w) ↔ Reads a k w := by
    induction w generalizing k with
    | nil => simp [marked, Reads, start]
    | cons n w ih =>
      have hpos : ∀ c ∈ w, 0 < c := fun c hc => hw c (List.mem_cons_of_mem n hc)
      rw [marked, reads_append, List.length_replicate, Reads]
      constructor
      · rintro ⟨hr, ht⟩
        have hnext := marked_head w hpos ht
        have he : a k = n := by
          rcases lt_trichotomy (a k) n with h | h | h
          · have hb := reads_copies.mp hr (a k) h
            rw [← origin_step, start, color_step] at hb
            exact (opposite_ne _ hb).elim
          · exact h
          · have hb := reads_copies.mp (copies k) n h
            exact (opposite_ne _ (hnext.symm.trans hb)).elim
        exact ⟨he, (ih hpos (k + 1)).mp (by simpa only [origin_step, color_step, he] using ht)⟩
      · rintro ⟨rfl, ht⟩
        exact ⟨copies k, by simpa only [origin_step, color_step] using (ih hpos (k + 1)).mpr ht⟩
  constructor
  · intro full w hw
    obtain ⟨j, hleft, hr⟩ := full (.R :: marked .L w)
    have hright := marked_head w hw hr
    obtain ⟨k, hlo, hhi⟩ := locate (origin a) (by simp [origin]) inc j
    have hend : origin a (k + 1) = j + 1 := by
      by_contra h
      have he := (run _ k (by omega : origin a k ≤ j + 1) (by omega)).trans (run j k hlo hhi).symm
      simp_all
    have hc : color (k + 1) = .L := (start _).symm.trans (hend ▸ hright)
    exact ⟨_, (decode w hw (k + 1)).mp (by rwa [hend, hc])⟩
  · intro full v
    obtain ⟨s, hs⟩ := universalState (step := fun b _ => opposite b) (s := color) (x := a)
      color_step [.L, .R] (fun b => by cases b <;> simp) (0 < ·) full
    cases v with
    | nil => exact ⟨0, trivial⟩
    | cons b v =>
      obtain ⟨n, w, r, hn, hw, he⟩ := prescribe b v
      have hpos : ∀ c ∈ n :: w, 0 < c := by simpa using And.intro hn hw
      obtain ⟨k, ht, hr⟩ : ∃ k, color k = b ∧ Reads a k (n :: w) := by
        by_cases hb : s = b
        · simpa only [hb] using hs (n :: w) hpos
        · obtain ⟨k, ht, _, hr⟩ := hs (1 :: n :: w) (by simpa using And.intro Nat.one_pos hpos)
          exact ⟨k + 1, by rw [color_step, ht]; cases s <;> cases b <;> simp_all [opposite], hr⟩
      have h := (decode _ hpos k).mpr hr
      rw [ht, he] at h
      exact ⟨_, (reads_append.mp h).1⟩

end MallowsCoding

open MallowsCoding in
/-- **Transitive Mallows representations and continued fractions.** Let $\alpha \in (0, 1)$ be
irrational with continued fraction expansion $\alpha = [0; a_1, a_2, \ldots]$. The Mallows
representation of $\alpha$ is transitive, that is, every finite word over $\{L, M, R\}$ occurs
in it as a factor, if and only if every finite word over the positive integers occurs as a
factor of the sequence $a_1 a_2 a_3 \cdots$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Corollary 4 (`integers-2025-A78-cor-4`). -/
public theorem transitive_mallowsRep_iff_contFract (α : ℝ) (hα : α ∈ Set.Ioo 0 1)
    (hirr : Irrational α)
    (a : ℕ → ℕ) (ha : ∀ k, (GenContFract.of α).partDens.get? k = some (a k : ℝ)) :
    (∀ w : List MallowsLetter, InfiniteWord.IsFactor w (mallowsRep α)) ↔
      ∀ w : List ℕ, (∀ c ∈ w, 0 < c) → InfiniteWord.IsFactor w a := by
  have pos (k : ℕ) : 0 < a k := by
    have hk : 1 ≤ a k := by exact_mod_cast GenContFract.of_one_le_get?_partDen (ha k)
    omega
  have blocks := (sternBrocotRep_tendsto_and_contFract α hα hirr a ha).2
  have run (j k : ℕ) (hl : origin a k ≤ j) (hr : j < origin a (k + 1)) : padded α j = color k := by
    cases j with
    | zero =>
      cases k with
      | zero => rfl
      | succ k => rw [origin_step] at hl; have hk := pos k; omega
    | succ j => exact blocks j k hl hr
  simp_rw [factor_iff]
  exact ((binary_iff (α := α)).trans padded_full).trans (digit_iff pos run)

end MetaMathlibExt
