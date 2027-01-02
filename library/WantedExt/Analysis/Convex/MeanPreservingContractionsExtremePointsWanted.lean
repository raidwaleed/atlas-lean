/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.UnitIntervalMajorization
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Extreme points of mean-preserving contractions of a continuous non-decreasing function on [0, 1]

For a non-decreasing continuous $f : [0, 1] \to \mathbb{R}$, a member of its set $\mathrm{MPC}(f)$
of mean-preserving contractions in $L^1([0, 1])$ is an extreme point of that set if and only if it
equals $f$ outside countably many disjoint intervals $[\underline x_i, \bar x_i) \subseteq [0, 1]$
and, on each of them, takes the value $f(\underline x_i)$, then a value $v_i$, then $f(\bar x_i)$,
with the same integral as $f$ on that interval. A class of this form that satisfies two further
conditions on each interval (conditions 2 and 3 of the target) belongs to $\mathrm{MPC}(f)$. Both
statements together are one target.

## Main statements

In the namespace `MathlibExt.Analysis.Convex.UnitIntervalMajorization`:

* `extremePoints_meanPreservingContractions_characterization`: the characterization of the extreme
  points, and the sufficient condition for a class of that form to lie in $\mathrm{MPC}(f)$.

## References

* [A. Kleiner, B. Moldovanu and P. Strack, *Extreme points and majorization: economic
  applications*][kleiner2021extreme] (Section 2, Theorem 2 with conditions (3)–(6), with its proof
  in the Appendix) (not read; unverified).
-/

namespace MathlibExt.Analysis.Convex.UnitIntervalMajorization

open Set MeasureTheory

/-- **Extreme points of the mean-preserving contractions of a continuous non-decreasing function on
the unit interval.** In $L^1([0, 1])$, the
space of classes of functions integrable on $[0, 1]$ for Lebesgue measure, equal almost
everywhere, let $f : [0, 1] \to \mathbb{R}$ be non-decreasing and continuous, with its set of
mean-preserving contractions $\mathrm{MPC}(f)$ (`meanPreservingContractions`). Say that a class
$g$ has the *form* given by a countable family, indexed by $i \in I$, of pairwise disjoint
intervals $[\underline x_i, \bar x_i)$ with possibly empty subintervals
$[\underline y_i, \bar y_i)$ and numbers $v_i$, where
$0 \le \underline x_i \le \underline y_i \le \bar y_i \le \bar x_i \le 1$, if for almost every
$x \in [0, 1]$
$$
g(x) = \begin{cases} f(x) & \text{if } x \notin \bigcup_{i \in I} [\underline x_i, \bar x_i), \\
f(\underline x_i) & \text{if } x \in [\underline x_i, \underline y_i), \\
v_i & \text{if } x \in [\underline y_i, \bar y_i), \\
f(\bar x_i) & \text{if } x \in [\bar y_i, \bar x_i), \end{cases}
$$
and consider, for each $i$, condition 1,
$$
(\bar y_i - \underline y_i)v_i = \int_{\underline x_i}^{\bar x_i} f(s)\, ds
- f(\underline x_i)(\underline y_i - \underline x_i) - f(\bar x_i)(\bar x_i - \bar y_i),
$$
condition 2,
$$
f(\underline x_i)(\bar y_i - \underline x_i) + f(\bar x_i)(\bar x_i - \bar y_i)
\le \int_{\underline x_i}^{\bar x_i} f(s)\, ds
\le f(\underline x_i)(\underline y_i - \underline x_i) + f(\bar x_i)(\bar x_i - \underline y_i),
$$
and condition 3: if $f(\underline y_i) < v_i < f(\bar y_i)$, then every $m_i \in [0, 1]$ with
$f(m_i) = v_i$ satisfies
$$
\int_{m_i}^{\bar x_i} f(s)\, ds \le v_i(\bar y_i - m_i) + f(\bar x_i)(\bar x_i - \bar y_i).
$$

Then:

* $g \in \mathrm{MPC}(f)$ is an extreme point of $\mathrm{MPC}(f)$ if and only if $g$ has the
  form for some such family that satisfies condition 1 for every $i$;
* a class $g$ that has the form for some such family satisfying conditions 1, 2 and 3 for every
  $i$ belongs to $\mathrm{MPC}(f)$.

Condition 1 says that $g$ and $f$ have the same integral over $[\underline x_i, \bar x_i)$.

The endpoints lie in $[0, 1]$, where $f$ is given; they are ordered, and the intervals are disjoint,
so that the four cases cover $[0, 1]$ without overlap; any of the three pieces of an interval may be
empty. Since the intervals are disjoint, at most countably many of them are nonempty, and the empty
ones impose nothing, so requiring $I$ countable restricts neither statement. Values of $f$ outside
$[0, 1]$ enter nowhere.

Source: the repository page
`extreme-points-of-the-mean-preserving-contractions-of-a-function.md` in the folder
`extreme-points-and-majorization/` of
`graph/roadmap/Economics/information-economics-and-contracts/`, which credits
[A. Kleiner, B. Moldovanu and P. Strack, *Extreme points and majorization: economic
applications*][kleiner2021extreme] (Section 2, Theorem 2 with conditions (3)–(6), with its proof
in the Appendix) (not read; unverified). -/
public theorem_wanted extremePoints_meanPreservingContractions_characterization {f : ℝ → ℝ}
    (hmono : MonotoneOn f (Icc 0 1)) (hcont : ContinuousOn f (Icc 0 1)) :
    (∀ g ∈ meanPreservingContractions f,
      g ∈ (meanPreservingContractions f).extremePoints ℝ ↔
        ∃ (I : Type) (_ : Countable I) (lo ylo yhi hi v : I → ℝ),
          (∀ i, 0 ≤ lo i ∧ lo i ≤ ylo i ∧ ylo i ≤ yhi i ∧ yhi i ≤ hi i ∧ hi i ≤ 1) ∧
          Pairwise (fun i j => Disjoint (Ico (lo i) (hi i)) (Ico (lo j) (hi j))) ∧
          (∀ᵐ x ∂unitVolume, (x ∉ ⋃ i, Ico (lo i) (hi i) → g x = f x) ∧
            ∀ i, (x ∈ Ico (lo i) (ylo i) → g x = f (lo i)) ∧
              (x ∈ Ico (ylo i) (yhi i) → g x = v i) ∧
              (x ∈ Ico (yhi i) (hi i) → g x = f (hi i))) ∧
          ∀ i, (yhi i - ylo i) * v i =
            (∫ s in lo i..hi i, f s) - f (lo i) * (ylo i - lo i) - f (hi i) * (hi i - yhi i)) ∧
    ∀ (g : L1UnitInterval) (I : Type) (_ : Countable I) (lo ylo yhi hi v : I → ℝ),
      (∀ i, 0 ≤ lo i ∧ lo i ≤ ylo i ∧ ylo i ≤ yhi i ∧ yhi i ≤ hi i ∧ hi i ≤ 1) →
      Pairwise (fun i j => Disjoint (Ico (lo i) (hi i)) (Ico (lo j) (hi j))) →
      (∀ᵐ x ∂unitVolume, (x ∉ ⋃ i, Ico (lo i) (hi i) → g x = f x) ∧
        ∀ i, (x ∈ Ico (lo i) (ylo i) → g x = f (lo i)) ∧
          (x ∈ Ico (ylo i) (yhi i) → g x = v i) ∧
          (x ∈ Ico (yhi i) (hi i) → g x = f (hi i))) →
      (∀ i, (yhi i - ylo i) * v i =
          (∫ s in lo i..hi i, f s) - f (lo i) * (ylo i - lo i) - f (hi i) * (hi i - yhi i)) →
      (∀ i, f (lo i) * (yhi i - lo i) + f (hi i) * (hi i - yhi i) ≤ ∫ s in lo i..hi i, f s ∧
          ∫ s in lo i..hi i, f s ≤ f (lo i) * (ylo i - lo i) + f (hi i) * (hi i - ylo i)) →
      (∀ i, f (ylo i) < v i → v i < f (yhi i) → ∀ m ∈ Icc (0 : ℝ) 1, f m = v i →
          ∫ s in m..hi i, f s ≤ v i * (yhi i - m) + f (hi i) * (hi i - yhi i)) →
      g ∈ meanPreservingContractions f

end MathlibExt.Analysis.Convex.UnitIntervalMajorization
