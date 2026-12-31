/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.PrimeCounting
import Batteries.Util.ProofWanted
import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstant
import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundDlVP1899Holds
import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundMTY2022Holds

/-!
# Optimization Problem 8a: classical zero-free region constant

This module formalizes the statement frozen at repository commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, local record
`constants/8a.md`, SHA-256
`f5f0b19c7a37d3e3eeb06a435b269b77dd9a906f434da85d602b9dedefaf1f8b`.

The optimized object is the infimum of the positive real constants whose
classical region contains no zero of the Riemann zeta function.  The source's
claim that this infimum is genuinely the least admissible constant is recorded
separately, with explicit nonemptiness and lower-boundedness guards.
-/

namespace MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

/-- The description's assertion that `C₈` is the *least* admissible constant.
Nonemptiness and boundedness are explicit so the totalized `sInf` API cannot
silently supply a value for a degenerate family; `IsLeast` additionally states
that the infimum is itself admissible. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def classicalZeroFreeRegionConstant_isLeast : Prop :=
  admissibleConstants.Nonempty ∧
    BddBelow admissibleConstants ∧
      IsLeast admissibleConstants classicalZeroFreeRegionConstant

/-- The statement that `C₈ ≤ 5.69693`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_K2005 : Prop :=
  classicalZeroFreeRegionConstant ≤ 5.69693

/-- The statement that `C₈ ≤ 5.68371`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_JK2014 : Prop :=
  classicalZeroFreeRegionConstant ≤ 5.68371

/-- The statement that `C₈ ≤ 5.5666305`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_MT2014 : Prop :=
  classicalZeroFreeRegionConstant ≤ 5.5666305

/-- The statement that `C₈ ≤ 4.896`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_BTY2026 : Prop :=
  classicalZeroFreeRegionConstant ≤ 4.896

/-- The improved Littlewood boundary reported from Yang's thesis:
`1 - log(log t) / (19.62 * log t)`. -/
noncomputable def improvedLittlewoodThreshold (t : ℝ) : ℝ :=
  1 - Real.log (Real.log t) / (19.62 * Real.log t)

/-- The positive-height improved Littlewood region used as the input to the conditional BTY
`4.8594` row. -/
def InImprovedLittlewoodRegion (s : ℂ) : Prop :=
  3 ≤ s.im ∧ improvedLittlewoodThreshold s.im < s.re

/-- The source-reported improved Littlewood zero-free input, with denominator
constant `19.62` and positive height `t ≥ 3`. -/
def ImprovedLittlewoodZeroFree : Prop :=
  ∀ s : ℂ, InImprovedLittlewoodRegion s → riemannZeta s ≠ 0

/-- `s` has `3 ≤ s.im ≤ Real.exp 56.693` and `classicalZeroFreeThreshold 4.8594 s.im < s.re`: the
range and region of Lemma 2 of arXiv:2603.21490v1. Stated as a proposition only. -/
def InBTYFinite48594Region (s : ℂ) : Prop :=
  3 ≤ s.im ∧
    s.im ≤ Real.exp 56.693 ∧
      classicalZeroFreeThreshold 4.8594 s.im < s.re

/-- The source's finite positive-height `4.8594` zero-free input. -/
def BTYFinite48594ZeroFree : Prop :=
  ∀ s : ℂ, InBTYFinite48594Region s → riemannZeta s ≠ 0

/-- Verified critical-line coverage through height `H`, stated first for the
positive ordinates used by the cited computation. -/
def VerifiedCriticalLineThrough (H : ℝ) : Prop :=
  ∀ s : ℂ,
    riemannZeta s = 0 → 0 < s.im → s.im ≤ H → s.re = 1 / 2

/-- The source-reported verified critical-line height `3 * 10^12`. -/
def verifiedCriticalLineThroughThreeTrillion : Prop :=
  VerifiedCriticalLineThrough (3 * 10 ^ 12)

/-- The concrete inputs used by the conditional BTY `4.8594` row: Yang's
improved Littlewood region, the finite-range BTY lemma, and verified critical
line coverage through `3 * 10^12`.  None of these fields assumes the final
admissibility or upper-bound conclusion. -/
def BTY2026ConditionalInputs : Prop :=
  ImprovedLittlewoodZeroFree ∧
    BTYFinite48594ZeroFree ∧
      verifiedCriticalLineThroughThreeTrillion

/-- The companion BTY value `4.8594`, conditional on the actual source inputs
rather than on `IsAdmissibleConstant 4.8594` itself. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_BTY2026_unpublishedConditional : Prop :=
  BTY2026ConditionalInputs →
    classicalZeroFreeRegionConstant ≤ 4.8594

/-- The source's conditional optimality statement for the symbolic lower
bound.  It neither assumes nor proves the Riemann hypothesis. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def lowerBound_optimal_assumingRH : Prop :=
  _root_.RiemannHypothesis →
    ∃ γ₁ : ℝ,
      IsLowestPositiveZetaZeroOrdinate γ₁ ∧
        classicalZeroFreeRegionConstant = 2 / Real.log γ₁

/-- Prime counting on real inputs, using the canonical `Nat.primeCounting` at
the natural floor.  This agrees with the usual step function for `x ≥ 0`. -/
noncomputable def primeCountingReal (x : ℝ) : ℕ :=
  Nat.primeCounting (Nat.floor x)

/-- A fixed normalization of the logarithmic integral on `x ≥ 2`.  Changing
the lower endpoint changes this by a constant and not the stated `O` term. -/
noncomputable def offsetLogarithmicIntegral (x : ℝ) : ℝ :=
  ∫ t in Set.Ioc 2 x, 1 / Real.log t

/-- The source's prime-number-theorem error-term consequence
`π(x) = Li(x) + O(x * exp(-sqrt(log x / C₈)))`, with the normalized
logarithmic integral above. -/
def primeNumberTheoremErrorTerm : Prop :=
  Asymptotics.IsBigO Filter.atTop
    (fun x : ℝ => (primeCountingReal x : ℝ) - offsetLogarithmicIntegral x)
    (fun x : ℝ =>
      x * Real.exp (-Real.sqrt (Real.log x / classicalZeroFreeRegionConstant)))

/--
The statement that `admissibleConstants` is nonempty and bounded below and that
`classicalZeroFreeRegionConstant`, its infimum, is its least element
(`classicalZeroFreeRegionConstant_isLeast`).
Here `admissibleConstants` is the set of real numbers $R > 0$ such that $\zeta(\sigma + it) \ne 0$
whenever $|t| \ge 2$ and $\sigma > 1 - 1/(R \log |t|)$; its infimum is called $C_8$ below.

The catalogue Optimization Constants in Mathematics describes its constant $C_8 = R$ as the smallest
one for which the Riemann zeta function has no zero $\sigma + it$ with $|t| \ge 2$ and
$\sigma > 1 - 1/(R \log |t|)$.

Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867, abstract) prove that the zeta function has
no zero $\sigma + it$ with $|t| \ge 2$ and $\sigma \ge 1 - 1/(5.558691 \log |t|)$. As of commit
2c1968cd (26 September 2026), the catalogue lists for $C_8$ the lower bound
$2/\log\gamma_1 \approx 0.755106$, where $\gamma_1$ is the ordinate of the lowest zero of the zeta
function, with the remark that it is optimal if the Riemann hypothesis holds, and the upper bound
$4.896$ from Bellotti, Trudgian and Yang (2026, unrefereed). Yang's PhD thesis (2025, §1.3, p. 11)
states, as its Theorem 1.1, that $\zeta(\sigma + it)$ has no zero with $t \ge 2$ and
$\sigma > 1 - 1/(4.862 \log t)$.

Source: Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems),
constant C₈, `constants/8a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`,
https://github.com/teorth/optimizationproblems, description of constant, known upper bounds and
known lower bounds; M. J. Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for
the Riemann zeta-function, Res. Number Theory 10 (2024), no. 1, paper no. 11,
https://doi.org/10.1007/s40993-023-00498-y; A. Yang, Explicit zero-free regions for the Riemann
zeta-function, PhD thesis, The University of New South Wales, Canberra, August 2025, §1.3, p. 11,
https://doi.org/10.26190/unsworks/31825,
https://unsworks.unsw.edu.au/server/api/core/bitstreams/5a1ee4c0-45d5-46c8-ba39-7d70bc8b72b1/content.
-/
theorem_wanted classicalZeroFreeRegionConstant_isLeast_holds : classicalZeroFreeRegionConstant_isLeast

/--
The statement that `classicalZeroFreeRegionConstant ≤ 5.69693` (`upperBound_K2005`).
The constant $C_8$ on the left is the infimum of the real numbers $R > 0$ such that
$\zeta(\sigma + it) \ne 0$ whenever $|t| \ge 2$ and $\sigma > 1 - 1/(R \log |t|)$.

Record 8a of Optimization Constants in Mathematics (teorth/optimizationproblems at commit 2c1968cd,
26 September 2026) lists the bound $C_8 \le 5.69693$, with reference H. Kadiri, Une région explicite
sans zéros pour la fonction ζ de Riemann, *Acta Arith.* 117 (2005), 303–339.

Jang and Kwon (2014, abstract) recall a result of Kadiri from 2005: the zeta function has no zero
$\sigma + it$ with $|t| \ge 2$ and $\sigma \ge 1 - 1/(5.69693 \log |t|)$. Mossinghoff, Trudgian and
Yang (2024; arXiv:2212.06867, abstract) prove that the zeta function has no zero $\sigma + it$ with
$|t| \ge 2$ and $\sigma \ge 1 - 1/(5.558691 \log |t|)$.

Source: H. Kadiri, Une région explicite sans zéros pour la fonction ζ de Riemann, Acta Arith. 117
(2005), no. 4, 303–339, https://doi.org/10.4064/aa117-4-1; W.-J. Jang and S.-H. Kwon, A note on
Kadiri's explicit zero free region for Riemann zeta function, J. Korean Math. Soc. 51 (2014), no. 6,
1291–1304, https://doi.org/10.4134/JKMS.2014.51.6.1291, abstract; M. J. Mossinghoff, T. S. Trudgian
and A. Yang, Explicit zero-free regions for the Riemann zeta-function, Res. Number Theory 10 (2024),
no. 1, paper no. 11, https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem_wanted upperBound_K2005_holds : upperBound_K2005

/--
The statement that `classicalZeroFreeRegionConstant ≤ 5.68371` (`upperBound_JK2014`).
The constant $C_8$ on the left is the infimum of the real numbers $R > 0$ such that
$\zeta(\sigma + it) \ne 0$ whenever $|t| \ge 2$ and $\sigma > 1 - 1/(R \log |t|)$.

Record 8a of Optimization Constants in Mathematics (teorth/optimizationproblems at commit 2c1968cd,
26 September 2026) lists the bound $C_8 \le 5.68371$, with reference W.-J. Jang and S. Kwon, A note
on Kadiri's explicit zero free region for Riemann zeta function, *J. Korean Math. Soc.* 51 (2014),
1291–1304.

Jang and Kwon (2014, abstract) recall Kadiri's zero-free region for $|t| \ge 2$ and show that the
constant in it can be lowered to $5.68371$: the zeta function has no zero $\sigma + it$ with
$|t| \ge 2$ and $\sigma \ge 1 - 1/(5.68371 \log |t|)$. They combine Kadiri's method with Platt's
numerical verification of the Riemann hypothesis. Mossinghoff, Trudgian and Yang (2024;
arXiv:2212.06867, abstract) prove that the zeta function has no zero $\sigma + it$ with $|t| \ge 2$
and $\sigma \ge 1 - 1/(5.558691 \log |t|)$.

Source: W.-J. Jang and S.-H. Kwon, A note on Kadiri's explicit zero free region for Riemann zeta
function, J. Korean Math. Soc. 51 (2014), no. 6, 1291–1304,
https://doi.org/10.4134/JKMS.2014.51.6.1291, abstract; M. J. Mossinghoff, T. S. Trudgian and A.
Yang, Explicit zero-free regions for the Riemann zeta-function, Res. Number Theory 10 (2024), no. 1,
paper no. 11, https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem_wanted upperBound_JK2014_holds : upperBound_JK2014

/--
The statement that `classicalZeroFreeRegionConstant ≤ 5.5666305` (`upperBound_MT2014`).
The constant $C_8$ on the left is the infimum of the real numbers $R > 0$ such that
$\zeta(\sigma + it) \ne 0$ whenever $|t| \ge 2$ and $\sigma > 1 - 1/(R \log |t|)$.

Record 8a of Optimization Constants in Mathematics (teorth/optimizationproblems at commit 2c1968cd,
26 September 2026) lists the bound $C_8 \le 5.5666305$.

Mossinghoff and Trudgian (2015, Theorem 1) prove that $\zeta(\sigma + it)$ has no zero with
$|t| \ge 2$ and $\sigma > 1 - 1/(5.573412 \log |t|)$. Mossinghoff, Trudgian and Yang (2024, §1;
paraphrased from arXiv:2212.06867v1) report that, by their reference [18], a verification of the
Riemann hypothesis for $|t| \le 3 \cdot 10^{11}$ would allow $5.5666305$ in place of the constant in
their (1.7), and that the verification in their reference [24] now permits this. Mossinghoff,
Trudgian and Yang (2024; arXiv:2212.06867, abstract) prove that the zeta function has no zero
$\sigma + it$ with $|t| \ge 2$ and $\sigma \ge 1 - 1/(5.558691 \log |t|)$.

Source: M. J. Mossinghoff and T. S. Trudgian, Nonnegative trigonometric polynomials and a zero-free
region for the Riemann zeta-function, J. Number Theory 157 (2015), 329–349,
https://doi.org/10.1016/j.jnt.2015.05.010, Theorem 1 (paraphrased from arXiv:1410.3926); M. J.
Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the Riemann zeta-function,
Res. Number Theory 10 (2024), no. 1, paper no. 11, https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem_wanted upperBound_MT2014_holds : upperBound_MT2014

/--
The statement that `classicalZeroFreeRegionConstant ≤ 4.896` (`upperBound_BTY2026`).
The constant $C_8$ on the left is the infimum of the real numbers $R > 0$ such that
$\zeta(\sigma + it) \ne 0$ whenever $|t| \ge 2$ and $\sigma > 1 - 1/(R \log |t|)$.

Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867, abstract) prove that the zeta function has
no zero $\sigma + it$ with $|t| \ge 2$ and $\sigma \ge 1 - 1/(5.558691 \log |t|)$. In an unrefereed
preprint of 23 March 2026, Bellotti, Trudgian and Yang state, as their Theorem 1, that
$\zeta(\sigma + it)$ has no zero with $t \ge 3$ and $\sigma > 1 - 1/(4.896 \log t)$, and they point
out that the best constant before was $5.559$. Yang's PhD thesis (2025, §1.3, p. 11) states, as its
Theorem 1.1, that $\zeta(\sigma + it)$ has no zero with $t \ge 2$ and
$\sigma > 1 - 1/(4.862 \log t)$.

Source: M. J. Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the Riemann
zeta-function, Res. Number Theory 10 (2024), no. 1, paper no. 11,
https://doi.org/10.1007/s40993-023-00498-y; C. Bellotti, T. Trudgian and A. Yang, Zero-free regions
inspired by work of Heath-Brown, arXiv:2603.21490v1 (23 March 2026, unrefereed), §1; A. Yang,
Explicit zero-free regions for the Riemann zeta-function, PhD thesis, The University of New South
Wales, Canberra, August 2025, §1.3, p. 11, https://doi.org/10.26190/unsworks/31825,
https://unsworks.unsw.edu.au/server/api/core/bitstreams/5a1ee4c0-45d5-46c8-ba39-7d70bc8b72b1/content.
-/
theorem_wanted upperBound_BTY2026_holds : upperBound_BTY2026

/--
The statement that `riemannZeta s ≠ 0` for every `s` with `3 ≤ s.im` and
`1 - log (log s.im) / (19.62 * log s.im) < s.re` (`ImprovedLittlewoodZeroFree`).

Yang (2024; arXiv:2301.03165v2, abstract) proves that the zeta function has no zero $\sigma + it$
with $|t| \ge 3$ and $\sigma > 1 - \log\log |t|/(21.233 \log |t|)$. In an unrefereed preprint of
23 March 2026, Bellotti, Trudgian and Yang report that the thesis of the third author, Yang,
improves the constant $21.233$ to $19.62$. Yang's PhD thesis (2025, §1.3, p. 11) states, as its
Theorem 1.2, that $\zeta(\sigma + it)$ has no zero with $t \ge 3$ and
$\sigma > 1 - \log\log t/(19.62 \log t)$.

Source: A. Yang, Explicit bounds on ζ(s) in the critical strip and a zero-free region, J. Math.
Anal. Appl. 534 (2024), no. 2, 128124, https://doi.org/10.1016/j.jmaa.2024.128124; C. Bellotti, T.
Trudgian and A. Yang, Zero-free regions inspired by work of Heath-Brown, arXiv:2603.21490v1
(23 March 2026, unrefereed), §1; A. Yang, Explicit zero-free regions for the Riemann zeta-function,
PhD thesis, The University of New South Wales, Canberra, August 2025, §1.3, p. 11,
https://doi.org/10.26190/unsworks/31825,
https://unsworks.unsw.edu.au/server/api/core/bitstreams/5a1ee4c0-45d5-46c8-ba39-7d70bc8b72b1/content.
-/
theorem_wanted ImprovedLittlewoodZeroFree_holds : ImprovedLittlewoodZeroFree

/--
The statement that `riemannZeta s ≠ 0` for every `s` with `3 ≤ s.im ≤ Real.exp 56.693` and
`classicalZeroFreeThreshold 4.8594 s.im < s.re` (`BTYFinite48594ZeroFree`).

In an unrefereed preprint of 23 March 2026, Bellotti, Trudgian and Yang state this as their Lemma 2:
$\zeta(\sigma + it)$ has no zero with $3 \le t \le \exp(56.693)$ and
$\sigma > 1 - 1/(4.8594 \log t)$. They explain that, once Lemma 2 is known on this range, the
improved Littlewood zero-free region takes care of the other values of $t$, which would give their
Theorem 2, the same region for all $t \ge 3$. They state Lemma 2 without proving it: the last step
that their outline announces is the proof of Lemma 1, in §5.

Source: C. Bellotti, T. Trudgian and A. Yang, Zero-free regions inspired by work of Heath-Brown,
arXiv:2603.21490v1 (23 March 2026, unrefereed), §1.
-/
theorem_wanted BTYFinite48594ZeroFree_holds : BTYFinite48594ZeroFree

/--
The statement that every zero `s` of `riemannZeta` with `0 < s.im` and `s.im ≤ 3 * 10 ^ 12` has
`s.re = 1 / 2` (`verifiedCriticalLineThroughThreeTrillion`).

The Riemann hypothesis implies this statement, and it is also known unconditionally: Platt and
Trudgian (2021; arXiv:2004.09765, abstract) verify, by a rigorous numerical computation with
interval arithmetic, that the Riemann hypothesis holds up to height $3 \cdot 10^{12}$, that is, that
every zero $\beta + i\gamma$ of the Riemann zeta function with $0 < \gamma \le 3 \cdot 10^{12}$ has
$\beta = 1/2$.

Source: D. Platt and T. Trudgian, The Riemann hypothesis is true up to 3·10^12, Bull. Lond. Math.
Soc. 53 (2021), no. 3, 792–797, https://doi.org/10.1112/blms.12460.
-/
theorem_wanted verifiedCriticalLineThroughThreeTrillion_holds : verifiedCriticalLineThroughThreeTrillion

/--
The statement that `BTY2026ConditionalInputs` (`ImprovedLittlewoodZeroFree`,
`BTYFinite48594ZeroFree` and `verifiedCriticalLineThroughThreeTrillion`) implies
`classicalZeroFreeRegionConstant ≤ 4.8594` (`upperBound_BTY2026_unpublishedConditional`).
The three inputs say, for $s = \sigma + it$: $\zeta(s) \ne 0$ when $t \ge 3$ and
$\sigma > 1 - \log\log t/(19.62 \log t)$; $\zeta(s) \ne 0$ when $3 \le t \le \exp(56.693)$ and
$\sigma > 1 - 1/(4.8594 \log t)$; and $\sigma = 1/2$ at every zero with
$0 < t \le 3 \cdot 10^{12}$. The constant $C_8$ on the left of the bound is the infimum of the real
numbers $R > 0$ such that $\zeta(\sigma + it) \ne 0$ whenever $|t| \ge 2$ and
$\sigma > 1 - 1/(R \log |t|)$.

In an unrefereed preprint of 23 March 2026, Bellotti, Trudgian and Yang explain that the improved
Littlewood zero-free region of the third author's thesis would lead to a stronger classical
zero-free region, their Theorem 2: $\zeta(\sigma + it)$ has no zero with $t \ge 3$ and
$\sigma > 1 - 1/(4.8594 \log t)$. Theorem 2 would follow once their Lemma 2 is known for
$3 \le t \le \exp(56.693)$, because the improved Littlewood region takes care of the other values of
$t$.

Source: C. Bellotti, T. Trudgian and A. Yang, Zero-free regions inspired by work of Heath-Brown,
arXiv:2603.21490v1 (23 March 2026, unrefereed), §1.
-/
theorem_wanted upperBound_BTY2026_unpublishedConditional_holds : upperBound_BTY2026_unpublishedConditional

/--
**The zero-free-region constant is 2 / log γ₁ under the Riemann hypothesis, as a statement.**
The statement that if `RiemannHypothesis` holds then for some `γ₁` with
`IsLowestPositiveZetaZeroOrdinate γ₁`, `classicalZeroFreeRegionConstant = 2 / log γ₁`
(`lowerBound_optimal_assumingRH`).

The catalogue Optimization Constants in Mathematics lists, for its constant C₈, the lower bound
2/log γ₁ ≈ 0.755106 and states that it is "Optimal assuming RH".

As of 7 December 2026, this statement is not proved here. Its hypothesis, Mathlib's
`RiemannHypothesis`, has a Lean proof outside this library (the theorem `riemannHypothesis` of
Levent Alpöge's Lean library of 20 November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f, where `comparator` and `con-leche --compare` both confirm
"that the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann
Hypothesis"; these checks are reported by those sources and were not run here). No source cited here
proves this implication.

Source: Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems),
constant C₈, `constants/8a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`,
https://github.com/teorth/optimizationproblems, known lower bounds; L. Alpöge, Lean library of 20
November 2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean
proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026),
Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis,
joint statement, 21 November 2026 (byline as revised on 23 November 2026),
https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
-/
theorem_wanted lowerBound_optimal_assumingRH_holds : lowerBound_optimal_assumingRH

/--
The statement that `primeCountingReal x - offsetLogarithmicIntegral x` is
`O(x * exp (-√(log x / classicalZeroFreeRegionConstant)))` as `x → ∞`
(`primeNumberTheoremErrorTerm`).
Here `primeCountingReal x` is $\pi(x)$, the number of primes up to $x$,
`offsetLogarithmicIntegral x` is $\int_2^x dt/\log t$, and `classicalZeroFreeRegionConstant` is
$C_8$, the infimum of the real numbers $R > 0$ such that $\zeta(\sigma + it) \ne 0$ whenever
$|t| \ge 2$ and $\sigma > 1 - 1/(R \log |t|)$.

The catalogue Optimization Constants in Mathematics remarks that the prime number theorem holds with
an error term of classical form that depends on its constant $C_8 = R$:
$\pi(x) = \mathrm{Li}(x) + O(x \exp(-\sqrt{(\log x)/R}))$.

Source: Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems),
constant C₈, `constants/8a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`,
https://github.com/teorth/optimizationproblems, additional comments.
-/
theorem_wanted primeNumberTheoremErrorTerm_holds : primeNumberTheoremErrorTerm

end MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted
