/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.QSATKComplete.Hardness
public import CSLibExt.Complexity.KeyTheorems.QSATKComplete.Membership

/-!
# Completeness of quantified circuit satisfiability

At each positive level of the polynomial hierarchy, words encode the choices in a run
of quantifiers. In the other direction, a uniformly generated circuit computes the
predicate without changing the number of runs or the sign of the last quantifier.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.QSATKComplete

open Cslib.Complexity.Classes

/-- **$\mathrm{QSAT}_k$ is $\Sigma_k^p$-complete, uniformly in $k$.** For every natural number
$k \ge 1$, the decision problem $\mathrm{QSAT}_k$ lies in $\Sigma_k^p$, and every decision problem
$L$ in $\Sigma_k^p$ reduces to $\mathrm{QSAT}_k$ by a polynomial-time many-one reduction.

Source: L. J. Stockmeyer, "The polynomial-time hierarchy", Theoretical Computer Science 3
(1977), 1-22; A. R. Meyer, "A polynomial hierarchy" (see also S. Arora and B. Barak,
Computational Complexity: A Modern Approach, 2009, Chapter 5). -/
public theorem qsat_k_sigma_k_complete :
    ∀ k : ℕ, qsatKDec (k + 1) ∈ SigmaK (k + 1) ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ SigmaK (k + 1) → Cslib.CookLevin.PolyManyOneRed L (qsatKDec (k + 1)) :=
  fun k => ⟨qsat_mem k, qsat_hard k⟩

end MetaMathlibExt.Complexity.KeyTheorems.QSATKComplete
