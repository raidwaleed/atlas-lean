/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.SingleTape.RightInfinite
public import Mathlib.Data.List.Interleave
public import Mathlib.Tactic.DeriveFintype

/-!
# Padded halting histories with alternate step checks

We keep the odd and even blocks in chronological order until serialization. A single reversal
of the second half reverses both the order of the even blocks and each individual block.
-/

@[expose] public section

open Cslib.Turing
open Cslib.Turing.SingleTapeTM.FoldedTape (HalfCfg)

namespace ParityHistory

variable {Q Γ : Type}

/-- The history alphabet. The tape and control alphabets are disjoint, and `hash` and
`diamond` are two distinct separators outside both. A blank is `cell none` and the sole
halting state is `state none`. -/
inductive Letter (Q Γ : Type) where
  | cell (a : Option Γ)
  | state (q : Option Q)
  | hash
  | diamond
  deriving DecidableEq, Fintype

/-- A finite tape window from the left end, with the control state and scanned cell.
`left` is in reading order. The suffix `right` includes any blank padding. -/
structure Block (Q Γ : Type) where
  /-- Cells strictly to the left of the head. -/
  left : List (Option Γ)
  /-- Current state, or `none` for halt. -/
  state : Option Q
  /-- Symbol under the head. -/
  scanned : Option Γ
  /-- Remaining cells of the window. -/
  right : List (Option Γ)

/-- The configuration word inserts exactly one state letter just before the scanned symbol.

Source: the repository page `padded-halting-histories.md` credits [J. Eremondi, O. H. Ibarra
and I. McQuillan, *On the Density of Context-Free and Counter Languages* (arXiv:1903.03001v1,
§3, p. 7, before Lemma 1)][eremondi2019density] (not read; unverified) for this convention. -/
def Block.word (D : Block Q Γ) : List (Letter Q Γ) :=
  D.left.map Letter.cell ++ .state D.state :: .cell D.scanned :: D.right.map Letter.cell

private lemma word_injective : Function.Injective (Block.word (Q := Q) (Γ := Γ)) := by
  have hm : Function.Injective (List.map (Letter.cell (Q := Q) (Γ := Γ))) :=
    List.map_injective_iff.mpr fun _ _ h => Letter.cell.inj h
  rintro ⟨l, q, a, r⟩ ⟨l', q', a', r'⟩
  simp only [Block.word, Block.mk.injEq]
  induction l generalizing l' with
  | nil => cases l' <;> simp [hm.eq_iff]
  | cons b l ih =>
    cases l' with
    | nil => simp
    | cons b' l' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Letter.cell.injEq]
      rintro ⟨rfl, h⟩
      exact ⟨⟨rfl, (ih l' h).1⟩, (ih l' h).2⟩

/-- Configuration words separated by a single hash, with no terminal separator. -/
def joinBlocks (ds : List (Block Q Γ)) : List (Letter Q Γ) :=
  [Letter.hash].intercalate (ds.map Block.word)

private lemma diamond_notMem (ds : List (Block Q Γ)) : Letter.diamond ∉ joinBlocks ds := by
  induction ds with
  | nil => simp [joinBlocks]
  | cons d ds ih =>
    cases ds with
    | nil => simp [joinBlocks, Block.word]
    | cons e es =>
      rw [show joinBlocks (d :: e :: es) = d.word ++ [.hash] ++ joinBlocks (e :: es) from
        List.intercalate_cons_cons]
      simp [Block.word, ih]

private lemma joinBlocks_inj {ds es : List (Block Q Γ)} (hd : ds ≠ []) (he : es ≠ [])
    (h : joinBlocks ds = joinBlocks es) : ds = es := by
  classical
  have split (xs : List (Block Q Γ)) (hx : xs ≠ []) :
      (joinBlocks xs).splitOn .hash = xs.map Block.word := by
    refine List.splitOn_intercalate _ ?_ (by simpa using hx)
    simp [Block.word]
  have heq := congrArg (List.splitOn Letter.hash) h
  rw [split ds hd, split es he] at heq
  exact List.map_injective_iff.mpr word_injective heq

/-- A candidate history of `2k` configurations with `k = extra + 2`. At zero-based index
`i`, `odd i` is block `2i + 1` and `even i` is block `2i + 2` in the one-based history. -/
structure History (Q Γ : Type) where
  /-- Number of pairs beyond the required two. -/
  extra : ℕ
  /-- Odd-numbered configurations in time order. -/
  odd : Fin (extra + 2) → Block Q Γ
  /-- Even-numbered configurations in time order. -/
  even : Fin (extra + 2) → Block Q Γ

/-- The word $D_1\#D_3\#\cdots\#D_{2k-1}\diamond D_{2k}^R\#\cdots\#D_2^R$. -/
def History.encode (H : History Q Γ) : List (Letter Q Γ) :=
  joinBlocks (List.ofFn H.odd) ++ .diamond :: (joinBlocks (List.ofFn H.even)).reverse

/-- The encoded word determines the number of pairs and every configuration block, including
its right padding. No validity assumption on the transitions is necessary. -/
theorem History.encode_injective : Function.Injective (History.encode (Q := Q) (Γ := Γ)) := by
  classical
  rintro ⟨n, o, e⟩ ⟨m, o', e'⟩ h
  change joinBlocks (List.ofFn o) ++ .diamond :: (joinBlocks (List.ofFn e)).reverse =
    joinBlocks (List.ofFn o') ++ .diamond :: (joinBlocks (List.ofFn e')).reverse at h
  have hs := congrArg (List.splitOn Letter.diamond) h
  rw [List.splitOn_append_cons_self_of_not_mem (diamond_notMem _),
    List.splitOn_append_cons_self_of_not_mem (diamond_notMem _)] at hs
  have ho := (List.cons.inj hs).1
  rw [ho] at h
  have he := List.reverse_injective (List.cons.inj (List.append_cancel_left h)).2
  have h₁ := joinBlocks_inj (by simp [List.ofFn_succ]) (by simp [List.ofFn_succ]) ho
  have h₂ := joinBlocks_inj (by simp [List.ofFn_succ]) (by simp [List.ofFn_succ]) he
  have hlen := congrArg List.length h₁
  simp only [List.length_ofFn] at hlen
  obtain rfl : n = m := by omega
  rw [List.ofFn_inj.mp h₁, List.ofFn_inj.mp h₂]

/-- The finite tape contents, omitting the state marker but including the scanned cell. -/
def Block.cells (D : Block Q Γ) : List (Option Γ) := D.left ++ D.scanned :: D.right

/-- The represented right-infinite configuration. Cell zero is at the left end, the head
position is the number of preceding cells, and every cell past the window is blank. -/
def Block.config (D : Block Q Γ) : HalfCfg (Option Q) (Option Γ) :=
  { RightInfiniteTM.initial D.state none D.cells with pos := D.left.length }

variable [Inhabited Γ] [Fintype Γ]

/-- A deterministic single-tape machine with `Γ` the nonblank symbols. CSLib's `some q₀`
is the initial state and `none` is the unique halt. No instruction writes a blank. On an
initially blank tape the machine cannot halt in zero or one step. -/
structure Machine (Γ : Type) [Inhabited Γ] [Fintype Γ] extends SingleTapeTM Γ where
  /-- Every instruction writes a nonblank symbol. -/
  nonblank : ∀ q a, (tr q a).1.symbol ≠ none
  /-- Reading a blank in the initial state leaves the machine in a running state. -/
  first_running : (tr q₀ none).2 ≠ none

namespace Machine

variable (Z : Machine Γ)

/-- One step of `Z` on the configurations represented by two padded words. The instruction
writes at the old head and moves at most one cell, with no successor from the halt state.
We use `HalfCfg.step`'s boundary convention: a left move at zero stays at zero. -/
def Next (D E : Block Z.State Γ) : Prop :=
  D.config.step (fun state a => state.map fun q =>
    let t := Z.tr q a
    (t.2, t.1.symbol, t.1.movement)) = some E.config

/-- The common endpoint and width checks. The first configuration has the initial state,
head at cell zero and an entirely blank tape. The last has the halting state and no blank
in its finite window. Every configuration word has the same length as the first. -/
def Shape (H : History Z.State Γ) : Prop :=
  let last := H.even (Fin.last (H.extra + 1))
  (H.odd 0).config = RightInfiniteTM.initial (some Z.q₀) none [] ∧
  last.state = none ∧ none ∉ last.cells ∧
  ∀ i, (H.odd i).word.length = (H.odd 0).word.length ∧
    (H.even i).word.length = (H.odd 0).word.length

/-- The odd language: in a word with the prescribed shape and at least two pairs, check
one machine step from each odd-numbered configuration to the following even one. -/
def oddLanguage : Language (Letter Z.State Γ) :=
  {w | ∃ H : History Z.State Γ, H.encode = w ∧ Z.Shape H ∧ ∀ i, Z.Next (H.odd i) (H.even i)}

/-- The even language: in a word of the same shape, check one machine step from each
nonfinal even-numbered configuration to the following odd one. -/
def evenLanguage : Language (Letter Z.State Γ) :=
  {w | ∃ H : History Z.State Γ, H.encode = w ∧ Z.Shape H ∧
    ∀ (i : ℕ) (hi : i + 1 < H.extra + 2), Z.Next (H.even ⟨i, by omega⟩) (H.odd ⟨i + 1, hi⟩)}

/-- **Valid padded halting histories.** Intersect the two alternate step checks on the words
$D_1\#D_3\#\cdots\#D_{2k-1}\diamond D_{2k}^R\#\cdots\#D_2^R$, with $k \ge 2$, equal block
lengths, a blank initial tape and a final block in the halting state with no blank.

Source: the repository page `padded-halting-histories.md` credits [O. H. Ibarra, I. McQuillan
and B. Ravikumar, *On counting functions and slenderness of languages* (arXiv:1903.03504v1,
§6, proofs of Theorem 27, p. 17, and Theorem 29, p. 18)][ibarra2019counting]
(not read; unverified) for the machine, ordering, padding, endpoints and alternate checks.
The left boundary convention is specified here. -/
def valid : Language (Letter Z.State Γ) := Z.oddLanguage ⊓ Z.evenLanguage

end Machine

/-- A word passes the odd and even checks independently exactly when it encodes one history
of the required shape in which every chronological pair of neighbors is a machine step. -/
theorem interleaved_checks (Z : Machine Γ) (w : List (Letter Z.State Γ)) :
    w ∈ Z.valid ↔ ∃ H : History Z.State Γ, H.encode = w ∧ Z.Shape H ∧
      ((List.ofFn H.odd).interleave (List.ofFn H.even)).IsChain Z.Next := by
  rw [Machine.valid, Language.mem_inf]
  constructor
  · rintro ⟨⟨H, rfl, hs, ho⟩, ⟨K, hK, _, he⟩⟩
    have h : K = H := History.encode_injective hK
    subst K
    refine ⟨H, rfl, hs, ?_⟩
    exact (List.interleaves_iff_length_isChain_interleave.mp
      (List.interleaves_ofFn_even.mpr ⟨ho, he⟩)).2
  · rintro ⟨H, rfl, hs, h⟩
    have hi := List.interleaves_iff_length_isChain_interleave.mpr
      ⟨by simp only [List.length_ofFn, WCovBy.rfl], h⟩
    obtain ⟨ho, he⟩ := List.interleaves_ofFn_even.mp hi
    exact ⟨⟨H, rfl, hs, ho⟩, H, rfl, hs, he⟩

end ParityHistory
