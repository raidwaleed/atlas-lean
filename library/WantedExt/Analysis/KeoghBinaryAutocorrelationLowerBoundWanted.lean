/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Keogh's binary autocorrelation lower-bound conjecture
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.KeoghBinaryAutocorrelationLowerBoundWanted

open scoped BigOperators

/-- The aperiodic autocorrelation at shift `k` of the initial segment
`a 0, ..., a n`. -/
def autocorrelation (a : ℕ → ℤ) (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc k n, a j * a (j - k)

/-- Keogh's Problem 4.21: the nonzero aperiodic autocorrelations of every
finite binary sequence have total squared magnitude bounded below by a
positive absolute constant times the square of its degree. -/
def conjecture : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ n : ℕ, 0 < n →
      ∀ a : ℕ → ℤ, (∀ k ≤ n, a k = 1 ∨ a k = -1) →
        A * (n : ℝ) ^ 2 <
          ∑ k ∈ Finset.Icc 1 n, (autocorrelation a n k : ℝ) ^ 2

/--
The negation of `conjecture`, as a statement: for every `A > 0` there are `n > 0` and an integer
sequence `a` with `a k = 1 ∨ a k = -1` for every `k ≤ n` such that
`∑ k ∈ Finset.Icc 1 n, (autocorrelation a n k : ℝ) ^ 2 ≤ A * n ^ 2`.

`conjecture` is Problem 4.21 in W. K. Hayman and E. F. Lingham, *Research Problems in Function
Theory*, Fiftieth Anniversary Edition, Springer, 2019, Chapter 4, pp. 81–95, attributed there to F.
R. Keogh.

Jedwab (2005, abstract; from the author's copy) writes that Littlewood, in the 1960s, posed the
problem of finding the best asymptotic merit factor, and that this problem of complex analysis is
unsolved.

The unrefereed preprint OpenAI, "Asymptotically minimal maxima of real Littlewood polynomials" (23
September 2026), claims in its abstract to prove that, as `N → ∞` over all integers, the smallest
maximum modulus on the unit circle among the polynomials with `N` consecutive real coefficients in
`{-1, 1}` is `(1 + o(1))√N`, and hence that the maximum of the merit factor over all binary
sequences of length `N` goes to infinity as `N → ∞` over all integers, so that Turyn's conjecture
is false (abstract;
Corollary 8.1, §8, p. 22). The unrefereed preprint OpenAI, "Ultraflat real Littlewood polynomials"
(5 October 2026), claims in its abstract that, for any fixed `ε ∈ (0,1)` and each large enough
integer `N`, coefficients in `{-1, 1}` can be chosen for a polynomial of length `N` so that its
modulus is between `(1 − ε)√N` and `(1 + ε)√N` at every point of the unit circle.

The unrefereed preprint of E. H. el Abdalaoui, arXiv:2509.04212v1 (4 September 2025, p. 3), argues
the other way: for the polynomials of its type (1), `P_n(z) = n^(-1/2) ∑_{m=1}^n ε_m z^m` with
`ε_m = ±1`, it writes that Erdös's conjectures (its references [17], [18, Problem 22], [19]) are
therefore true, in other words that a single `d > 0` gives `‖P‖₄ ≥ (1+d)` for all polynomials `P`
of type (1). The first OpenAI preprint writes (§1, p. 3) that its theorem gives flatness in the
`L^p` modulus sense for each fixed finite `p`, and that this is at odds with claims of nonflatness
in preprints of el Abdalaoui (its references [8, 10, 9]), its
[9] being arXiv:2509.04212v1, and says of the nonflatness criterion of that preprint's Theorem 1
(Appendix A.2, p. 24) that it is false as long as no condition rules out a dominant coefficient.

Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition, Springer, 2019, Chapter 4, pp. 81–95, Problem 4.21,
https://doi.org/10.1007/978-3-030-25165-9_4; J. Jedwab, A survey of the merit factor problem for
binary sequences, in Sequences and Their Applications – SETA 2004, Lecture Notes in Comput. Sci.
3486, Springer, 2005, 30–55, https://doi.org/10.1007/11423461_2; OpenAI, Asymptotically minimal
maxima of real Littlewood polynomials, OpenAI Math Release preprint, 23 September 2026 (unrefereed),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf;
OpenAI, Ultraflat real Littlewood polynomials, OpenAI Math Release preprint, 5 October 2026
(unrefereed),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Ultraflat-real-Littlewood-polynomials-October-5-2026/ultraflat-real-littlewood-polynomials.pdf;
E. H. el Abdalaoui, A generalization of Littlewood's L^α flat theorem, α > 0, arXiv:2509.04212v1 (4
September 2025, unrefereed), https://arxiv.org/abs/2509.04212v1.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Analysis.KeoghBinaryAutocorrelationLowerBoundWanted
