/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Order.Floor.Div
import Batteries.Util.ProofWanted

/-!
# The Griesmer bound for linear codes

A linear code of length `n` and dimension `k` over a finite field with `q` elements, with
minimum distance at least `d ≥ 1`, has `∑_{i < k} ⌈d / q^i⌉ ≤ n`. For `k ≥ 1` the sum is at
least `d + k - 1`, so this refines the Singleton bound for linear codes
(`Cslib.CodingTheory.LinearCode.finrank_add_le_of_le_minDist`).

## References

* J. H. Griesmer, *A Bound for Error-Correcting Codes*, IBM Journal of Research and
  Development, 1960.
* F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977.
-/

public section

open Module

namespace Cslib.CodingTheory.LinearCode

/-- **The Griesmer bound.** Let $F$ be a finite field with $q$ elements, let $C$ be a linear code
of length $n$ over $F$ (an $F$-linear subspace of $F^n$) of dimension $k = \dim_F C$, and let
$d \ge 1$ be a natural number that is at most the minimum distance of $C$. Then
$$\sum_{i=0}^{k-1} \Bigl\lceil \frac{d}{q^i} \Bigr\rceil \le n.$$

For the zero code ($k = 0$) the sum is empty and the bound holds trivially. The hypothesis
`_hd : 1 ≤ d` is the source's: for `d = 0` every term of the sum is `0`, so the bound also
holds without it.

Sources: J. H. Griesmer, *A Bound for Error-Correcting Codes*, IBM Journal of Research and
Development, 1960; F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
North-Holland, 1977. -/
theorem_wanted griesmer_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}
    (C : LinearCode F (Fin n)) (_hd : 1 ≤ d) (hdC : (d : ℕ∞) ≤ C.minDist) :
    ∑ i ∈ Finset.range (finrank F C), (d ⌈/⌉ Fintype.card F ^ i) ≤ n

-- The binary Hamming code of length 7 has dimension 4 and minimum distance 3, and meets the
-- bound with equality: `⌈3/1⌉ + ⌈3/2⌉ + ⌈3/4⌉ + ⌈3/8⌉ = 3 + 2 + 1 + 1 = 7`.
example : ∑ i ∈ Finset.range 4, (3 ⌈/⌉ 2 ^ i) = 7 := by decide

-- `a ⌈/⌉ b` is `⌈a / b⌉`, with the dividend first: `⌈5/2⌉ = 3`, while `⌈2/5⌉ = 1`.
example : 5 ⌈/⌉ 2 = 3 := by decide

end Cslib.CodingTheory.LinearCode
