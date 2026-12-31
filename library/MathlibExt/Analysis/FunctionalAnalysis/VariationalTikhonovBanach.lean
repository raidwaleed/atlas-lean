/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Convex variational Tikhonov regularization in Banach spaces

Let $X$ and $Y$ be real Banach spaces. Variational regularization replaces an ill-posed
operator equation $A x = y^\delta$ by the minimization of a power of the data misfit plus a
weighted penalty $\mathcal R : X \to [0, \infty]$. This file defines the standing assumptions
and the objects of that method; it proves nothing about them:

* `effectiveDomain R` : the effective domain $\{x : \mathcal R(x) < \infty\}$ of a functional
  with values in $[0, \infty]$.
* `Setting X Y` : the standing assumptions. A second topology $\tau_X$ on $X$, coarser than or
  equal to the norm topology (such as the weak topology, or the weak-$*$ topology when $X$ is a
  dual space); a bounded linear operator $A : X \to Y$ that maps $\tau_X$-convergent sequences
  to weakly convergent ones; an exponent $1 \le p < \infty$; and a proper, convex, sequentially
  $\tau_X$-lower semicontinuous penalty $\mathcal R : X \to [0, \infty]$.
* `Setting.tikhonovFunctional` : the variational Tikhonov functional
  $J_\alpha(x; y^\delta) = \frac1p \|A x - y^\delta\|^p + \alpha \mathcal R(x)$ for
  $\alpha > 0$ (its docstring says what it gives for $\alpha \le 0$).
* `Setting.IsRMinimizingSolution` : $x^\dagger$ is an $\mathcal R$-minimizing solution of
  $A x = y^\dagger$.

## Implementation notes

The penalty and the functional take values in `ℝ≥0∞`, which is $[0, \infty]$, the codomain
of $\mathcal R$: every term is nonnegative, so the sum never meets the value $-\infty$ and the
convention for $-\infty + \infty$ that `EReal` needs, and `ℝ≥0∞` is a complete lattice, so the
infimum in an $\mathcal R$-minimizing solution and the lower limit in lower semicontinuity take
their usual values with no boundedness conditions. The topology $\tau_X$ is a field of
the structure, not a global instance, so `X` keeps its norm topology outside the structure.
Inside it, Lean treats a field whose type is a class as a local instance for the later fields,
so the operator field `A` comes before `τ`, and the comparison of the two topologies names the
norm topology explicitly: "coarser than or equal to" is
`(UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ τ` in Mathlib's order on topologies,
where a smaller topology is a finer one; the uniform structure of `X` is the one of its norm.
Weak convergence in $Y$ is written out as convergence against every continuous linear functional
on $Y$. Convexity of a functional with values in $[0, \infty]$ is
`ConvexOn ℝ≥0 Set.univ R`, with weights in `ℝ≥0` and the conventions $0 \cdot \infty = 0$ and
$a \cdot \infty = \infty$ for $a > 0$.

## References

* O. Scherzer, M. Grasmair, H. Grossauer, M. Haltmeier, and F. Lenzen, *Variational Methods in
  Imaging*, Applied Mathematical Sciences 167, Springer, 2009, Section 3.2 (not read; unverified).
* T. Schuster, B. Kaltenbacher, B. Hofmann, and K. S. Kazimierski, *Regularization Methods in
  Banach Spaces*, De Gruyter, 2012, Section 3.1 (not read; unverified).
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.FunctionalAnalysis.VariationalTikhonovBanach

variable {X Y : Type*}

/-- **Effective domain.** The effective domain of a functional $\mathcal R : X \to [0, \infty]$
is the set $\mathcal D(\mathcal R) = \{x \in X : \mathcal R(x) < \infty\}$ of points where it is
finite. -/
def effectiveDomain (R : X → ℝ≥0∞) : Set X :=
  {x | R x < ⊤}

/-- **Standing assumptions of Banach-space variational regularization.** Let $X$ and $Y$ be real
Banach spaces. The data are: a topology $\tau_X$ on $X$ coarser than or equal to the norm
topology (such as the weak topology, or the weak-$*$ topology when $X$ is a dual space); a bounded
linear operator $A : X \to Y$ that is sequentially $\tau_X$-to-weak continuous, that is,
$x_n \to x$ in $\tau_X$ implies $\varphi(A x_n) \to \varphi(A x)$ for every continuous linear
functional $\varphi$ on $Y$; an exponent $p$ with $1 \le p < \infty$; and a regularization
functional $\mathcal R : X \to [0, \infty]$ that is convex, sequentially $\tau_X$-lower
semicontinuous ($x_n \to x$ in $\tau_X$ implies $\mathcal R(x) \le \liminf_n \mathcal R(x_n)$)
and proper, that is, its effective domain
$\mathcal D(\mathcal R) = \{x \in X : \mathcal R(x) < \infty\}$ is nonempty.

Source: O. Scherzer, M. Grasmair, H. Grossauer, M. Haltmeier, and F. Lenzen, *Variational Methods
in Imaging*, Springer, 2009, Section 3.2 (not read; unverified); T. Schuster, B. Kaltenbacher,
B. Hofmann, and K. S. Kazimierski, *Regularization Methods in Banach Spaces*, De Gruyter, 2012,
Section 3.1 (not read; unverified). -/
structure Setting (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] where
  /-- The bounded linear operator $A : X \to Y$, continuous for the norm topologies. -/
  A : X →L[ℝ] Y
  /-- The topology $\tau_X$ on $X$. -/
  τ : TopologicalSpace X
  /-- $\tau_X$ is coarser than or equal to the norm topology. -/
  norm_le_τ : (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ τ
  /-- If $x_n \to x$ in $\tau_X$, then $A x_n \to A x$ weakly in $Y$. -/
  seqContinuous_τ_weak : ∀ (u : ℕ → X) (x : X), Tendsto u atTop (@nhds X τ x) →
    ∀ φ : StrongDual ℝ Y, Tendsto (fun n => φ (A (u n))) atTop (𝓝 (φ (A x)))
  /-- The exponent $p$ of the data term. -/
  p : ℝ
  /-- $1 \le p$. -/
  one_le_p : 1 ≤ p
  /-- The regularization functional $\mathcal R : X \to [0, \infty]$. -/
  R : X → ℝ≥0∞
  /-- $\mathcal R$ is convex, with weights in `ℝ≥0`. -/
  convexOn_R : ConvexOn ℝ≥0 Set.univ R
  /-- $\mathcal R$ is sequentially lower semicontinuous for $\tau_X$. -/
  seqLSC_R : ∀ (u : ℕ → X) (x : X), Tendsto u atTop (@nhds X τ x) →
    R x ≤ liminf (fun n => R (u n)) atTop
  /-- $\mathcal R$ is proper: its effective domain is nonempty. -/
  nonempty_effectiveDomain : (effectiveDomain R).Nonempty

namespace Setting

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Convex variational Tikhonov regularization in Banach spaces.** Let $X$ and $Y$ be real
Banach spaces, with a topology $\tau_X$ on $X$ coarser than or equal to the norm topology, let
$A : X \to Y$ be a bounded linear operator that is sequentially $\tau_X$-to-weak continuous, let
$1 \le p < \infty$, and let $\mathcal R : X \to [0, \infty]$ be a proper, convex, sequentially
$\tau_X$-lower semicontinuous functional, with nonempty effective domain
$\mathcal D(\mathcal R) = \{x \in X : \mathcal R(x) < \infty\}$ (these are the fields of
`Setting`). For data $y^\delta \in Y$ and a parameter $\alpha > 0$, the variational Tikhonov
functional is
$J_\alpha(x; y^\delta) = \frac1p \|A x - y^\delta\|^p + \alpha \mathcal R(x) \in [0, \infty]$
for $x \in X$.

The definition accepts every real $\alpha$, which is wider than the parameter range
$\alpha > 0$ of the method: for $\alpha \le 0$ the factor `ENNReal.ofReal α` is $0$, and
$0 \cdot \infty = 0$ in $[0, \infty]$, so the value is then the data term
$\frac1p \|A x - y^\delta\|^p$ alone.

Source: O. Scherzer, M. Grasmair, H. Grossauer, M. Haltmeier, and F. Lenzen, *Variational Methods
in Imaging*, Springer, 2009, Section 3.2 (not read; unverified); T. Schuster, B. Kaltenbacher,
B. Hofmann, and K. S. Kazimierski, *Regularization Methods in Banach Spaces*, De Gruyter, 2012,
Section 3.1 (not read; unverified). -/
noncomputable def tikhonovFunctional (S : Setting X Y) (α : ℝ) (y : Y) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / S.p * ‖S.A x - y‖ ^ S.p) + ENNReal.ofReal α * S.R x

/-- **$\mathcal R$-minimizing solution.** In a `Setting`, with operator $A$ and regularization
functional $\mathcal R$, a point $x^\dagger \in X$ is an $\mathcal R$-minimizing solution of
$A x = y^\dagger$ if $x^\dagger \in \mathcal D(\mathcal R)$, $A x^\dagger = y^\dagger$, and
$\mathcal R(x^\dagger) = \inf\{\mathcal R(x) : x \in \mathcal D(\mathcal R),\ A x = y^\dagger\}$.

The notion is meant for exact data $y^\dagger \in A(\mathcal D(\mathcal R))$. The predicate is
defined for every $y^\dagger \in Y$, and it is false when
$y^\dagger \notin A(\mathcal D(\mathcal R))$, since then no $x^\dagger$ meets its first two
conditions.

Source: O. Scherzer, M. Grasmair, H. Grossauer, M. Haltmeier, and F. Lenzen, *Variational Methods
in Imaging*, Springer, 2009, Section 3.2 (not read; unverified); T. Schuster, B. Kaltenbacher,
B. Hofmann, and K. S. Kazimierski, *Regularization Methods in Banach Spaces*, De Gruyter, 2012,
Section 3.1 (not read; unverified). -/
def IsRMinimizingSolution (S : Setting X Y) (y : Y) (x : X) : Prop :=
  x ∈ effectiveDomain S.R ∧ S.A x = y ∧
    S.R x = ⨅ z ∈ {z | z ∈ effectiveDomain S.R ∧ S.A z = y}, S.R z

end Setting

end MathlibExt.Analysis.FunctionalAnalysis.VariationalTikhonovBanach
