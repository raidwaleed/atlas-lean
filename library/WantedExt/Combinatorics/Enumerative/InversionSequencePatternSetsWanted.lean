/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.InversionSequenceEightPatternPair
public import MathlibExt.Combinatorics.Enumerative.InversionSixPatternRecordBlocks
public import MathlibExt.Combinatorics.Enumerative.InversionSequenceWilf101110
public import MathlibExt.Combinatorics.Enumerative.InversionRepeatedMaximum
public import MathlibExt.Combinatorics.Enumerative.InversionSequenceWilf201210
public import MathlibExt.Combinatorics.Enumerative.InversionMaximumCode
public import MathlibExt.Combinatorics.Enumerative.InversionSequenceAvoid011102120
public import MathlibExt.Combinatorics.Enumerative.InversionSequenceAvoidSeven
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternReductions
public import MathlibExt.Combinatorics.Enumerative.InversionRecordTailOrders
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf000100120201210
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf000102120FiveClass
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf010102120FiveClasses
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGFNinePatterns
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGF010101102201210Catalan
public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilfClassCount
public import MathlibExt.Combinatorics.Enumerative.InversionSequenceEightPatterns

/-!
# Inversion sequences avoiding sets of length-3 patterns

Statements from Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*,
INTEGERS 24 (2024), Article A76.

An inversion sequence of length `n` is `e : Fin n → ℕ` with `e i ≤ i` (zero-based
`e₀ e₁ ⋯ e_{n-1}`). It contains a pattern `p : Fin 3 → ℕ` (written as a digit string, `101` is
`![1, 0, 1]`) when some subsequence `e_a e_b e_c`, `a < b < c`, is order-isomorphic to `p`.
`I_n(B)` is the set of length-`n` inversion sequences avoiding every pattern in `B`, two pattern
sets are I-Wilf-equivalent (`A ∼ B`) when `|I_n(A)| = |I_n(B)|` for all `n`, and
`F_B(x) = ∑_{n ≥ 1} |I_n(B)| xⁿ`.

Proved targets (`invSeq_wilfClassCount`) are re-exported via the module header above.
-/

namespace MetaMathlibExt

open PowerSeries

@[expose] public section

end

end MetaMathlibExt
