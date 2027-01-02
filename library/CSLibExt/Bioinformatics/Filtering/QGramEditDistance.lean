/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Filtering.KmerSpectrumFilter
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The `q`-gram lower bound on edit distance

Strings are lists over a finite alphabet `α` with decidable equality. The `q`-gram profile of a
string `a` is its `q`-mer spectrum `spectrum q a` (`KmerSpectrumFilter.spectrum`): the integer
vector indexed by the words `w : Fin q → α` whose entry at `w` counts the occurrences of `w` as a
contiguous substring of `a`. The `q`-gram distance `qGramDistance q a b` is the `ℓ¹` distance
`∑ w, |spectrum q a w - spectrum q b w|` of the two profiles, and the edit distance is the
unit-cost Levenshtein distance returned by `Cslib.Algorithms.Lean.editDistance`.

## Main results

* `qGramDistance_le_two_mul_editDistance`: for `q ≥ 1`, `d_q(a, b) ≤ 2 q d(a, b)`, and in
  particular `d_3(a, b) / 6 ≤ d(a, b)`.

## Implementation notes

The `ℓ¹` norm of an integer vector is the sum of its positive entries minus the sum of its
negative entries (`pos` and `neg` of `KmerSpectrumFilter`), and each part of the profile
difference is bounded by `q d(a, b)` (`KmerSpectrumFilter.pos_spectrum_sub_le` and
`KmerSpectrumFilter.le_neg_spectrum_sub`). The hypothesis `q ≥ 1` is needed: every string has
`|a| + 1` empty windows, so `d_0(a, b) = ||a| - |b||`, which is positive for strings of different
lengths although `2 · 0 · d(a, b) = 0`.

## References

* E. Ukkonen, *Approximate string-matching with q-grams and maximal matches*, Theoretical
  Computer Science 92 (1992), 191–211 (general `q`) (not read; unverified).
* P. Ryšavý and F. Železný, *Estimating sequence similarity from read sets for clustering
  next-generation sequencing data*, arXiv:1705.06125 (2017), Section 4, Theorem 1 (the case
  `q = 3`) (not read; unverified).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Filtering.QGramEditDistance

open Cslib.Algorithms.Lean (editDistance)
open Cslib.Bioinformatics.Filtering.KmerSpectrumFilter (spectrum pos neg pos_spectrum_sub_le
  le_neg_spectrum_sub)

variable {α : Type*}

/-- **The $q$-gram distance.** For a finite alphabet $\alpha$ and $q \in \mathbb N$, the
$q$-gram distance of two strings $a, b$ over $\alpha$ is the $\ell^1$ distance of their $q$-gram
profiles, $d_q(a, b) = \sum_{w \in \alpha^q} |Q_w(a) - Q_w(b)|$, where $Q_w(a)$ is the number
of occurrences of the word $w$ of length $q$ as a contiguous substring of $a$
(`KmerSpectrumFilter.spectrum`). For words `Fin m → Fin s` over the alphabet `Fin s`, the same
`ℓ¹` distance is `BlockwiseQGram.distance` (`BlockwiseQGram.distance_eq_sum`); the list form used
here matches the list-based `spectrum` and `editDistance` that the bound needs. -/
def qGramDistance [Fintype α] [DecidableEq α] (q : ℕ) (a b : List α) : ℤ :=
  ∑ w : Fin q → α, |spectrum q a w - spectrum q b w|

private lemma abs_eq_max_sub_min (x : ℤ) : |x| = max x 0 - min x 0 := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h, min_eq_left h]; ring
  · rw [abs_of_nonneg h, max_eq_left h, min_eq_right h]; ring

/-- **The $q$-gram lower bound on edit distance.** For a finite alphabet and $q \ge 1$, the
$q$-gram distance of any two strings $a, b$ is at most $2q$ times their unit-cost Levenshtein
(insert, delete, substitute) edit distance $d(a, b)$: $d_q(a, b) \le 2 q\, d(a, b)$. In
particular, for $q = 3$, $d_3(a, b) / 6 \le d(a, b)$.

The proof splits $d_q(a, b)$ into the positive and negative parts of the profile difference and
bounds each by $q\, d(a, b)$ (`KmerSpectrumFilter.pos_spectrum_sub_le`,
`KmerSpectrumFilter.le_neg_spectrum_sub`).

Source: E. Ukkonen, Theoretical Computer Science 92 (1992), 191–211 (general $q$); P. Ryšavý and
F. Železný, arXiv:1705.06125 (2017), Section 4, Theorem 1 (the case $q = 3$) (not read;
unverified). -/
theorem qGramDistance_le_two_mul_editDistance [Fintype α] [DecidableEq α] :
    (∀ q : ℕ, 1 ≤ q → ∀ a b : List α,
      qGramDistance q a b ≤ 2 * q * (editDistance a b).ret.distance) ∧
    ∀ a b : List α, (qGramDistance 3 a b : ℚ) / 6 ≤ (editDistance a b).ret.distance := by
  have main : ∀ q : ℕ, 1 ≤ q → ∀ a b : List α,
      qGramDistance q a b ≤ 2 * q * (editDistance a b).ret.distance := by
    intro q hq a b
    have hsplit : qGramDistance q a b =
        pos (spectrum q a - spectrum q b) - neg (spectrum q a - spectrum q b) := by
      simp only [qGramDistance, pos, neg, ← Finset.sum_sub_distrib, Pi.sub_apply,
        abs_eq_max_sub_min]
    have h₁ := pos_spectrum_sub_le (α := α) (k := q) hq a b
    have h₂ := le_neg_spectrum_sub (α := α) (k := q) hq a b
    rw [hsplit]
    linarith
  refine ⟨main, fun a b => ?_⟩
  have h : qGramDistance 3 a b ≤ 6 * ((editDistance a b).ret.distance : ℤ) := by
    have := main 3 (by norm_num) a b
    norm_num at this ⊢
    linarith
  have h' : (qGramDistance 3 a b : ℚ) ≤ 6 * (editDistance a b).ret.distance := by
    exact_mod_cast h
  linarith

end Cslib.Bioinformatics.Filtering.QGramEditDistance
