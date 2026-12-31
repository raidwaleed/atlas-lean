/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.BufferedCRCFrames

import Mathlib.Data.List.Basic

/-!
# CRC frame parser accepts exactly the well-formed frames

Let `g` be a monic polynomial over `𝔽₂` of degree `r ≥ 1`. For the fixed-length CRC frame parser
`CSLibExt.Coding.FixedLengthCRCFramesWanted.parser` with the low coefficients of `g` as feedback
taps, the theorem lists the payloads that the parser accepts from the idle state on a finite token
list. It also states the single steps with a rejection outside a frame, at a frame that is too short
or too long, and at a start token inside a frame.

Induct on the remaining token list `s`, treating the idle state and each open state reached by
reading `start` followed by a bit string `b` with at most `l + r` bits. In such a state the count is
the length of `b` and the register holds the remainder of the body polynomial modulo `g`. The
accepted payloads on `s` are those of the well-formed frames in `start`, `b`, `s`, with `b` written
as bit tokens. The argument also covers `r = 0`, so the proof does not use `r ≥ 1`.

## Main result

* `CSLibExt.Coding.FixedLengthCRCFramesWanted.parser_accepts_exactly_well_formed_frames`

## References

* A. S. Tanenbaum and D. J. Wetherall, *Computer Networks*, 5th ed., Pearson, 2011, Chapter 3
  (not read; unverified)
* W. W. Peterson and D. T. Brown, "Cyclic codes for error detection", *Proceedings of the IRE*
  49(1), 1961, pp. 228–235 (not read; unverified)
-/

public section

namespace CSLibExt.Coding.FixedLengthCRCFramesWanted

open UnreflectedSerialCRC
open FixedLengthCRCFrames (FrameToken)

section Blocks

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

open scoped Classical in
/-- The payload of the well-formed frame at the beginning of a token list, if there is one. -/
private noncomputable def blockAt (g : Polynomial (ZMod 2)) (l r : ℕ) (ts : List FrameToken) :
    Option (List Bool) :=
  if h : ∃ w : List Bool, w.length = l + r ∧ g ∣ messagePoly w ∧
      ts.take (l + r + 2) = FrameToken.start :: w.map FrameToken.bit ++ [FrameToken.endTok]
  then some ((Classical.choose h).take l)
  else none

variable {g : Polynomial (ZMod 2)} {l r : ℕ}

private lemma map_bit_injective : Function.Injective (List.map FrameToken.bit) :=
  List.map_injective_iff.2 fun _ _ h => by injection h

-- A block at the beginning of the list gives its payload.
private lemma blockAt_of_block {w : List Bool} (hw : w.length = l + r) (hg : g ∣ messagePoly w)
    (ts : List FrameToken) : blockAt g l r
      (FrameToken.start :: w.map FrameToken.bit ++ FrameToken.endTok :: ts) =
        some (w.take l) := by
  have htake : (FrameToken.start :: w.map FrameToken.bit ++ FrameToken.endTok :: ts).take
      (l + r + 2) = FrameToken.start :: w.map FrameToken.bit ++ [FrameToken.endTok] := by
    rw [List.append_cons]
    exact List.take_left' (by simp [hw])
  have h : ∃ w' : List Bool, w'.length = l + r ∧ g ∣ messagePoly w' ∧
      (FrameToken.start :: w.map FrameToken.bit ++ FrameToken.endTok :: ts).take (l + r + 2) =
        FrameToken.start :: w'.map FrameToken.bit ++ [FrameToken.endTok] := ⟨w, hw, hg, htake⟩
  have h1 := htake.symm.trans (Classical.choose_spec h).2.2
  have h2 : w = Classical.choose h :=
    map_bit_injective (List.cons_injective (List.append_cancel_right h1))
  rw [blockAt, dite_eq_left h]
  exact congrArg some (congrArg (List.take l) h2.symm)

-- A list without a well-formed block at position zero contributes no payload at that position.
private lemma blockAt_eq_none {ts : List FrameToken} (h : ∀ w : List Bool, w.length = l + r →
    g ∣ messagePoly w → ts.take (l + r + 2) ≠
      FrameToken.start :: w.map FrameToken.bit ++ [FrameToken.endTok]) :
    blockAt g l r ts = none := by
  rw [blockAt, dite_eq_right]
  rintro ⟨w, h1, h2, h3⟩
  exact h w h1 h2 h3

-- The tokens of a block: a start token, bits, and an end token.
private lemma getElem?_block {w : List Bool} (hw : w.length = l + r) (i : ℕ) :
    (FrameToken.start :: w.map FrameToken.bit ++ [FrameToken.endTok])[i + 1]? =
      if i < l + r then (w[i]?).map FrameToken.bit else
        if i = l + r then some .endTok else none := by
  rw [List.cons_append, List.getElem?_cons_succ]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by simpa [hw] using h1), List.getElem?_map]
  · rw [List.getElem?_append_right (by simp [hw]; omega)]
    simp [hw, h2]
  · rw [List.getElem?_eq_none]
    simp only [List.length_append, List.length_map, List.length_singleton, hw]
    omega

private lemma blockAt_ne_start (t : FrameToken) (ht : t ≠ .start) (ts : List FrameToken) :
    blockAt g l r (t :: ts) = none := by
  refine blockAt_eq_none fun w _ _ h => ht ?_
  rw [List.take_succ_cons, List.cons_append] at h
  exact (List.cons.inj h).1

-- An open frame with body `b` followed by a token `t` that does not fit.
private lemma blockAt_open {b : List Bool} (hb : b.length ≤ l + r) (ts : List FrameToken)
    (h : ∀ t : FrameToken, ts[0]? = some t →
      (b.length < l + r → t = .start ∨ t = .endTok) ∧ (b.length = l + r → t ≠ .endTok)) :
    blockAt g l r (FrameToken.start :: b.map FrameToken.bit ++ ts) = none := by
  refine blockAt_eq_none fun w hw _ heq => ?_
  have h1 := congrArg (fun L => L[b.length + 1]?) heq
  rw [getElem?_block hw, List.getElem?_take_of_lt (by omega), List.cons_append,
    List.getElem?_cons_succ, List.getElem?_append_right (by simp)] at h1
  simp only [List.length_map, Nat.sub_self] at h1
  rcases Nat.lt_or_ge b.length (l + r) with h2 | h2
  · rw [ite_eq_left h2, List.getElem?_eq_getElem (l := w) (by omega)] at h1
    rcases (h _ h1).1 h2 with h3 | h3 <;> cases h3
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h1
    exact (h _ h1).2 (by omega) rfl

/-- The payloads of the well-formed frames of a token list, in order of position. -/
private noncomputable def blocks (g : Polynomial (ZMod 2)) (l r : ℕ) (ts : List FrameToken) :
    List (List Bool) :=
  (List.range ts.length).filterMap fun i => blockAt g l r (ts.drop i)

private lemma blocks_cons (t : FrameToken) (ts : List FrameToken) :
    blocks g l r (t :: ts) = (blockAt g l r (t :: ts)).toList ++ blocks g l r ts := by
  rw [blocks, List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.drop_zero,
    List.filterMap_map]
  have h1 : List.filterMap ((fun i => blockAt g l r ((t :: ts).drop i)) ∘ Nat.succ)
      (List.range ts.length) = blocks g l r ts := by
    rw [blocks]
    rfl
  rw [h1]
  cases blockAt g l r (t :: ts) <;> simp

/-- The payloads that the parser accepts from the state `q`. -/
private def accepted (r l : ℕ) (taps : BitVec r) (q : State r) (ts : List FrameToken) :
    List (List Bool) :=
  ((parser r l taps).runFrom q ts).2.filterMap fun o => match o with
    | .accept payload => some payload
    | .reject => none

private lemma accepted_cons (taps : BitVec r) (q : State r) (t : FrameToken)
    (ts : List FrameToken) : accepted r l taps q (t :: ts) =
      (((parser r l taps).step q t).2.filterMap fun o => match o with
        | .accept payload => some payload
        | .reject => none) ++ accepted r l taps ((parser r l taps).step q t).1 ts := by
  rw [accepted, Cslib.Automata.SequentialTransducer.runFrom_cons]
  exact List.filterMap_append

private lemma runRegister_append (taps : BitVec r) (b : List Bool) (c : Bool) :
    runRegister r taps (b ++ [c]) = stepRegister r taps (runRegister r taps b) c := by
  have h (q : BitVec r) : (serialLFSR r taps).runState q (b ++ [c]) =
      stepRegister r taps ((serialLFSR r taps).runState q b) c := by
    induction b generalizing q with
    | nil => rfl
    | cons a b ih =>
      rw [List.cons_append, Cslib.Automata.MealyMachine.runState_cons, ih,
        Cslib.Automata.MealyMachine.runState_cons]
  exact h _

-- The register is zero exactly when the generator divides the body polynomial.
private lemma runRegister_eq_zero_iff (hg : g.Monic) (hdegree : g.natDegree = r) (b : List Bool) :
    runRegister r (g.toBitVec r) b = 0#r ↔ g ∣ messagePoly b := by
  have h1 := toPolynomial_runRegister r (g.toBitVec r) b
  rw [BitVec.monicModulus_toBitVec g hg hdegree] at h1
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hg, ← h1]
  constructor
  · intro h
    rw [h, BitVec.toPolynomial_zero]
  · intro h
    have hw := BitVec.toBitVec_toPolynomial (runRegister r (g.toBitVec r) b)
    rw [h, ← BitVec.toPolynomial_zero r, BitVec.toBitVec_toPolynomial] at hw
    exact hw.symm

-- The payloads accepted from the idle state, and from an open frame with the body `b`.
private lemma accepted_eq (hg : g.Monic) (hdegree : g.natDegree = r) (ts : List FrameToken) :
    accepted r l (g.toBitVec r) .idle ts = blocks g l r ts ∧
    ∀ b : List Bool, b.length ≤ l + r →
      accepted r l (g.toBitVec r) (.inFrame b.length (runRegister r (g.toBitVec r) b) b) ts =
        (blockAt g l r (FrameToken.start :: b.map FrameToken.bit ++ ts)).toList ++
          blocks g l r ts := by
  induction ts with
  | nil =>
    refine ⟨rfl, fun b hb => ?_⟩
    rw [blockAt_open hb [] (by simp)]
    rfl
  | cons t ts ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h0 := ih2 [] (Nat.zero_le _)
    have hstart : accepted r l (g.toBitVec r) (.inFrame 0 (0#r) []) ts =
        blocks g l r (.start :: ts) := by
      rw [blocks_cons]
      exact h0
    constructor
    · rw [accepted_cons]
      cases t with
      | start => exact hstart
      | bit c =>
        rw [blocks_cons, blockAt_ne_start _ (by simp)]
        exact ih1
      | endTok =>
        rw [blocks_cons, blockAt_ne_start _ (by simp)]
        exact ih1
    · intro b hb
      rw [accepted_cons]
      cases t with
      | start =>
        rw [blockAt_open hb _ (by simp)]
        exact hstart
      | bit c =>
        rw [blocks_cons, blockAt_ne_start (.bit c) (by simp)]
        rcases Nat.lt_or_ge b.length (l + r) with h | h
        · have h1 := ih2 (b ++ [c]) (by simpa using h)
          simp only [parser, h, ite_true]
          simp only [List.length_append, List.length_singleton, runRegister_append,
            List.map_append, List.map_cons, List.map_nil, List.cons_append, List.append_assoc,
            List.nil_append] at h1
          simpa using h1
        · rw [blockAt_open hb _ (by simp; omega)]
          have h' : ¬ b.length < l + r := by omega
          simp only [parser, h', ite_false]
          exact ih1
      | endTok =>
        rw [blocks_cons, blockAt_ne_start .endTok (by simp)]
        by_cases h : b.length = l + r
        · by_cases hz : runRegister r (g.toBitVec r) b = 0#r
          · rw [blockAt_of_block h ((runRegister_eq_zero_iff hg hdegree b).1 hz)]
            simp only [parser, h, hz, and_self, ite_true]
            exact congrArg _ ih1
          · have hn : blockAt g l r
                (FrameToken.start :: b.map FrameToken.bit ++ FrameToken.endTok :: ts) = none := by
              refine blockAt_eq_none fun w hw hgw heq => hz ?_
              rw [List.append_cons, List.take_left' (by simp [h])] at heq
              have : b = w := map_bit_injective (List.cons_injective (List.append_cancel_right heq))
              exact (runRegister_eq_zero_iff hg hdegree b).2 (this ▸ hgw)
            rw [hn]
            simp only [parser, hz, and_false, ite_false]
            exact ih1
        · rw [blockAt_open hb _ (by simp; omega)]
          simp only [parser, h, false_and, ite_false]
          exact ih1

end Blocks

open scoped Classical in
/-- **The CRC frame parser accepts exactly the well-formed frames.** Let $g$ be a monic
polynomial over $\mathbb F_2$ of degree $r \ge 1$, let $l \in \mathbb N$, and run the
fixed-length frame parser `parser r l (g.toBitVec r)`, whose feedback taps are the low $r$
coefficients of $g$, from the idle state on a finite token list. Then:

1. The payloads it accepts, in output order, are the payloads $w_0 \dots w_{l-1}$ of the blocks
   `start`, `bit w_0`, …, `bit w_{l+r-1}`, `endTok` of $l + r + 2$ consecutive tokens whose body
   polynomial $\sum_j w_j X^{l+r-1-j}$ (`messagePoly`) is divisible by $g$, one for each position
   of the list at which such a block begins, in increasing order of position. It accepts at no
   other time; in particular a frame still open at the end of the input gives no payload.
2. From the idle state, a `bit` or `endTok` token outputs `reject`.
3. In an open frame with fewer than $l + r$ body bits, `endTok` outputs `reject` and returns to
   idle; with $l + r$ body bits, a further `bit` outputs `reject` and returns to idle.
4. In an open frame, `start` outputs `reject` and opens a fresh frame with count $0$, zero
   register and empty body.

Sources: A. S. Tanenbaum and D. J. Wetherall, *Computer Networks*, 5th ed., Pearson, 2011,
Chapter 3, for framing and cyclic redundancy checks (not read; unverified); W. W. Peterson and
D. T. Brown, "Cyclic codes for error detection", *Proceedings of the IRE* 49(1), 1961,
pp. 228–235 (not read; unverified). The parser and this characterization are this
repository's. -/
theorem parser_accepts_exactly_well_formed_frames
    (g : Polynomial (ZMod 2)) (r l : ℕ) (hg : g.Monic) (hdegree : g.natDegree = r)
    (hr : 1 ≤ r) (tokens : List FrameToken) :
    let P := parser r l (g.toBitVec r)
    ((P.runFrom .idle tokens).2.filterMap
        (fun o => match o with
          | .accept payload => some payload
          | .reject => none) =
      (List.range tokens.length).filterMap
        (fun i =>
          if h : ∃ w : List Bool, w.length = l + r ∧ g ∣ messagePoly w ∧
              (tokens.drop i).take (l + r + 2) =
                FrameToken.start :: w.map FrameToken.bit ++ [FrameToken.endTok]
          then some ((Classical.choose h).take l)
          else none)) ∧
    (∀ b, P.step .idle (.bit b) = (.idle, [.reject])) ∧
    P.step .idle .endTok = (.idle, [.reject]) ∧
    (∀ k register body, k < l + r →
      P.step (.inFrame k register body) .endTok = (.idle, [.reject])) ∧
    (∀ register body b,
      P.step (.inFrame (l + r) register body) (.bit b) = (.idle, [.reject])) ∧
    (∀ k register body,
      P.step (.inFrame k register body) .start = (.inFrame 0 (0#r) [], [.reject])) := by
  have _ := hr
  refine ⟨(accepted_eq hg hdegree tokens).1, fun b => rfl, rfl, fun k register body hk => ?_,
    fun register body b => ?_, fun k register body => rfl⟩
  · simp [parser, hk.ne]
  · simp [parser]

end CSLibExt.Coding.FixedLengthCRCFramesWanted
