/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.SequenceAlignment

/-!
# Semi-global and overlap alignment

Two end-gap-free variants of Needleman–Wunsch, stated as maxima of `nwScore` over
candidate lists (in the style of `suffixMax` / `localScore`):

* `overlapScore`: the best alignment of a suffix of one sequence against a prefix
  of the other (in either direction). This is the score used when two reads
  overlap partially, e.g. in genome assembly.
* `fittingScore`: the best global alignment of `xs` against a substring (infix) of
  `ys`, i.e. the pattern `xs` fitted into the text `ys` with free end gaps in `ys`.
  This is the score used when a short read is mapped into a longer reference.

Main results:

* `nwScore_le_overlapScore`, `overlapScore_le`, `exists_nwScore_eq_overlapScore`:
  the overlap score bounds, and is attained by, a suffix–prefix pair.
* `nwScore_le_fittingScore`, `fittingScore_le`, `exists_nwScore_eq_fittingScore`:
  the fitting score bounds, and is attained by, an infix of `ys`.
* `overlapScore_le_localScore`, `fittingScore_le_localScore`: both scores are at
  most the local (`Smith–Waterman`) score, since every overlap / fitting candidate
  is an infix pair.

Unlike `overlapScore`, `fittingScore` is a genuine maximum over the nonempty
infix list, not floored at `0`: it can be negative when every fitting alignment
scores negatively.

Hirschberg linear-space reconstruction, banded alignment, and multiple sequence
alignment are future work.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

universe u

variable {α : Type u}

section SemiGlobal

variable (σ : α → α → ℤ) (gap : ℤ)

/-- **The floored list maximum is nonnegative.** For every list $L$ of integers, the maximum of
$L$ with floor $0$ (which is $0$ for the empty list) is at least $0$. -/
theorem zero_le_listMax {xs : List ℤ} : 0 ≤ listMax xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a as ih => exact ih.trans (le_max_right _ _)

/-- **Overlap pairs.** The overlap pairs of sequences $x$ and $y$ are the pairs $(x', y')$ in
which $x'$ is a suffix of $x$ and $y'$ is a prefix of $y$, or $x'$ is a prefix of $x$ and
$y'$ is a suffix of $y$. Prefixes and suffixes include the empty sequence and the whole
sequence; the pairs are listed with the suffix–prefix pairs first, and the list can contain
repetitions. -/
def overlapPairs (xs ys : List α) : List (List α × List α) :=
  (xs.tails.product ys.inits) ++ (xs.inits.product ys.tails)

theorem mem_overlapPairs {xs' ys' xs ys : List α} :
    (xs', ys') ∈ overlapPairs xs ys ↔
      (xs' <:+ xs ∧ ys' <+: ys) ∨ (xs' <+: xs ∧ ys' <:+ ys) := by
  simp [overlapPairs]

/-- **Overlap alignment score.** Given a substitution score $\sigma$ and a gap score $g$, the
overlap score of sequences $s$ and $t$ is the maximum, with floor $0$, of the Needleman–Wunsch
scores of the overlap pairs of $s$ and $t$: the pairs $(s', t')$ where $s'$ is a suffix of $s$
and $t'$ a prefix of $t$, or $s'$ is a prefix of $s$ and $t'$ a suffix of $t$.

The pair of two empty sequences is an overlap pair with score $0$, so the floor never changes
the value: this is the best alignment score of a suffix of one sequence against a prefix of the
other. -/
def overlapScore (xs ys : List α) : ℤ :=
  listMax ((overlapPairs xs ys).map (fun p => nwScore σ gap p.1 p.2))

/-- **Overlap-pair scores are at most the overlap score.** Let $\sigma$ be a substitution
score and $g$ a gap score. If $(x', y')$ is an overlap pair of sequences $x$ and $y$, then the
Needleman–Wunsch score of $x'$ against $y'$ is at most the overlap score of $x$ and $y$, both
taken with $\sigma$ and $g$. -/
theorem nwScore_le_overlapScore {xs' ys' xs ys : List α}
    (h : (xs', ys') ∈ overlapPairs xs ys) :
    nwScore σ gap xs' ys' ≤ overlapScore σ gap xs ys :=
  le_listMax_of_mem (List.mem_map_of_mem h)

/-- **Upper bounds for the overlap score.** Fix a substitution score $\sigma$ and a gap score
$g$, and sequences $s$ and $t$. If an integer $b$ is at least the Needleman–Wunsch score of
every overlap pair of $s$ and $t$ (a suffix of $s$ with a prefix of $t$, or a prefix of $s$
with a suffix of $t$), then the overlap score of $s$ and $t$ is at most $b$. -/
theorem overlapScore_le {xs ys : List α} {y : ℤ}
    (h : ∀ p ∈ overlapPairs xs ys, nwScore σ gap p.1 p.2 ≤ y) :
    overlapScore σ gap xs ys ≤ y :=
  listMax_le_of_forall_le (List.forall_mem_map.mpr h)
    (h ([], []) (mem_overlapPairs.mpr (Or.inl ⟨List.nil_suffix, List.nil_prefix⟩)))

/-- **The overlap score is attained.** Let $\sigma$ be a substitution score and $g$ a gap
score. For all sequences $x$ and $y$ there is an overlap pair $(x', y')$ of $x$ and $y$ such
that the Needleman–Wunsch score of $x'$ against $y'$ (with $\sigma$ and $g$) equals the
overlap score of $x$ and $y$. -/
theorem exists_nwScore_eq_overlapScore (xs ys : List α) :
    ∃ p ∈ overlapPairs xs ys, nwScore σ gap p.1 p.2 = overlapScore σ gap xs ys := by
  have hmem : overlapScore σ gap xs ys ∈
      0 :: (overlapPairs xs ys).map (fun p => nwScore σ gap p.1 p.2) := listMax_mem
  rcases List.mem_cons.mp hmem with h0 | h
  · exact ⟨([], []), mem_overlapPairs.mpr (Or.inl ⟨List.nil_suffix, List.nil_prefix⟩), h0.symm⟩
  · exact List.mem_map.mp h

/-- **The overlap score is nonnegative.** For every substitution score $\sigma$, gap
score $g$ and sequences $s$ and $t$, the overlap score of $s$ and $t$ is at least $0$.

The pair of two empty sequences is an overlap pair, and its score is $0$. -/
theorem overlapScore_nonneg (xs ys : List α) : 0 ≤ overlapScore σ gap xs ys :=
  zero_le_listMax

/-- **Infixes.** The infixes of a sequence $y$ are its contiguous substrings: the sequences
$l$ such that $y$ is the concatenation of $s$, $l$ and $t$ for some sequences $s$ and $t$,
including the empty sequence and $y$ itself. They are listed as the suffixes of the prefixes
of $y$, so the list can contain repetitions. -/
def infixes (ys : List α) : List (List α) :=
  ys.inits.flatMap (fun pre => pre.tails)

theorem mem_infixes {l ys : List α} : l ∈ infixes ys ↔ ∃ s t, s ++ l ++ t = ys := by
  change l ∈ infixes ys ↔ l <:+: ys
  simp [infixes, List.infix_iff_suffix_prefix, and_comm]

/-- **Fitting score.** Let $\sigma$ be a substitution score and $g$ a gap score. The fitting
score of a sequence $x$ against a sequence $y$ is the maximum, over all infixes $l$ of $y$
(including the empty one), of the Needleman–Wunsch score of $x$ against $l$ with $\sigma$ and
$g$: the best global alignment score of $x$ against a substring of $y$.

The empty infix is always a candidate, so the maximum is attained. Unlike the overlap score,
the fitting score is not floored at $0$: it can be negative when every fitting alignment
scores negatively. -/
def fittingScore (xs ys : List α) : ℤ :=
  ((infixes ys).map (fun l => nwScore σ gap xs l)).foldl max (nwScore σ gap xs [])

/-- **Infix scores are at most the fitting score.** Let $\sigma$ be a substitution score and
$g$ a gap score. If $l$ is an infix of a sequence $y$, then for every sequence $x$ the
Needleman–Wunsch score of $x$ against $l$ is at most the fitting score of $x$ against $y$,
both taken with $\sigma$ and $g$. -/
theorem nwScore_le_fittingScore {l xs ys : List α} (h : l ∈ infixes ys) :
    nwScore σ gap xs l ≤ fittingScore σ gap xs ys :=
  (List.max?_le_iff List.max?_cons').mp le_rfl _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h))

/-- **Upper bounds on the fitting score.** Let $\sigma$ be a substitution score, $g$ a gap
score, $x$ and $y$ sequences and $b$ an integer. If the Needleman–Wunsch score of $x$ against
every infix of $y$ (with $\sigma$ and $g$) is at most $b$, then the fitting score of $x$
against $y$ is at most $b$. -/
theorem fittingScore_le {xs ys : List α} {y : ℤ}
    (h : ∀ l ∈ infixes ys, nwScore σ gap xs l ≤ y) :
    fittingScore σ gap xs ys ≤ y :=
  (List.max?_le_iff List.max?_cons').mpr (List.forall_mem_cons.mpr
    ⟨h [] (mem_infixes.mpr List.nil_infix), List.forall_mem_map.mpr h⟩)

/-- **The fitting score is attained.** Let $\sigma$ be a substitution score and $g$ a gap
score. For all sequences $x$ and $y$ there is an infix $l$ of $y$ such that the
Needleman–Wunsch score of $x$ against $l$ (with $\sigma$ and $g$) equals the fitting score of
$x$ against $y$. -/
theorem exists_nwScore_eq_fittingScore (xs ys : List α) :
    ∃ l ∈ infixes ys, nwScore σ gap xs l = fittingScore σ gap xs ys := by
  -- Use the integer comparison directly so that membership needs no classical choice.
  have instMaxEqOr : Std.MaxEqOr ℤ := ⟨max_choice⟩
  have hmem : fittingScore σ gap xs ys ∈
      nwScore σ gap xs [] :: (infixes ys).map (nwScore σ gap xs) :=
    List.max?_mem List.max?_cons'
  rcases List.mem_cons.mp hmem with h0 | h
  · exact ⟨[], mem_infixes.mpr List.nil_infix, h0.symm⟩
  · exact List.mem_map.mp h

/-- **The overlap score is at most the local score.** Let $\sigma$ be a substitution score
and $g$ a gap score. For all sequences $x$ and $y$, the overlap score of $x$ and $y$ is at
most the local score of $x$ and $y$, both taken with $\sigma$ and $g$.

Every overlap pair is an infix pair. -/
theorem overlapScore_le_localScore (xs ys : List α) :
    overlapScore σ gap xs ys ≤ localScore σ gap xs ys := by
  refine overlapScore_le σ gap fun p hp => nwScore_le_localScore σ gap (mem_infixPairs.mpr ?_)
  rcases mem_overlapPairs.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨xs, p.2, List.prefix_rfl, h2, h1, List.suffix_rfl⟩
  · exact ⟨p.1, ys, h1, List.prefix_rfl, List.suffix_rfl, h2⟩

/-- **The fitting score is at most the local score.** Let $\sigma$ be a substitution score
and $g$ a gap score. For all sequences $x$ and $y$, the fitting score of $x$ against $y$ is at
most the local score of $x$ and $y$, both taken with $\sigma$ and $g$.

Every fitting candidate, all of $x$ against an infix of $y$, is an infix pair. -/
theorem fittingScore_le_localScore (xs ys : List α) :
    fittingScore σ gap xs ys ≤ localScore σ gap xs ys := by
  refine fittingScore_le σ gap fun l hl => ?_
  obtain ⟨pre, hs, hp⟩ := List.infix_iff_suffix_prefix.mp (mem_infixes.mp hl)
  exact nwScore_le_localScore σ gap
    (mem_infixPairs.mpr ⟨xs, pre, List.prefix_rfl, hp, List.suffix_rfl, hs⟩)

end SemiGlobal

end Cslib.Algorithms.Lean
