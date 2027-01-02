/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Protocell compositions and dynamics with the replicase $R_1$

Definitions for the mutation–selection–cell-division model of Bianconi, Zhao, Chen and Nowak
(2013): the compositions of a growing protocell, the protocell dynamics with the replicase $R_1$,
and maintenance of the replicase.

## References

* G. Bianconi, K. Zhao, I. A. Chen and M. A. Nowak, *Selection for replicases in protocells*,
  PLoS Computational Biology 9 (2013), e1003051.
-/

@[expose] public section

open Filter Topology

namespace Domains.Biology.Dynamics.ProtocellReplicase

/-- **Protocell compositions.** For a maximum cell size $M$, the compositions of a growing
protocell are the pairs $(i, j)$ of natural numbers, $i$ replicase and $j$ non-replicase
sequences, with $1 \le i + j \le M - 1$. -/
def compositions (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range M ×ˢ Finset.range M).filter fun c ↦ 0 < c.1 + c.2 ∧ c.1 + c.2 < M

/-- **Protocell dynamics with the replicase $R_1$.** For cell numbers $n_{c}$ over the
compositions $c = (i, j)$, error-free copy probability $Q$, maximum size $M$ and division rule
$D$ (a full cell of composition $e$ leaves $D_e(c)$ daughter cells of composition $c$), let
$r(i, j) = a$ if $i \ge 1$ and $r(i, j) = 1$ if $i = 0$, and let $E_e(c) = [e = c]$ when $e$ has
fewer than $M$ sequences and $E_e(c) = D_e(c)$ when it has $M$. The rate of change of $n_{c}$ is
$$\sum_{c' = (i', j')} r(c')\, n_{c'} \Big( i' Q\, E_{(i'+1, j')}(c)
  + \big(i' (1 - Q) + j'\big)\, E_{(i', j'+1)}(c) \Big) - r(c)\, (i + j)\, n_{c},$$
the sum running over all compositions $c'$: each sequence replicates at the cell's rate, a
replicase copy is a replicase with probability $Q$ and otherwise inactive, inactive sequences copy
to inactive ones, and a cell reaching $M$ sequences divides at once. -/
noncomputable def protocellField (a Q : ℝ) (M : ℕ) (D : ℕ × ℕ → ℕ × ℕ → ℝ)
    (n : ℕ × ℕ → ℝ) (c : ℕ × ℕ) : ℝ :=
  let r : ℕ × ℕ → ℝ := fun d ↦ if 0 < d.1 then a else 1
  let E : ℕ × ℕ → ℝ := fun e ↦ if e.1 + e.2 < M then (if e = c then 1 else 0) else D e c
  (∑ c' ∈ compositions M, r c' * n c' *
      ((c'.1 : ℝ) * Q * E (c'.1 + 1, c'.2) +
        ((c'.1 : ℝ) * (1 - Q) + (c'.2 : ℝ)) * E (c'.1, c'.2 + 1))) -
    r c * ((c.1 : ℝ) + (c.2 : ℝ)) * n c

/-- **Maintenance of the replicase.** Along cell numbers $n_{c}(t)$ over the compositions
$c = (i, j)$, the replicase is maintained when there is $\varepsilon > 0$ with
$$\varepsilon \le \frac{\sum_{c} i\, n_{c}(t)}{\sum_{c} (i + j)\, n_{c}(t)}$$
for all sufficiently large times $t$: the fraction of replicase sequences among all sequences
stays bounded away from $0$. -/
def ReplicaseMaintained (M : ℕ) (n : ℝ → ℕ × ℕ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in atTop,
    ε ≤ (∑ c ∈ compositions M, (c.1 : ℝ) * n t c) /
      ∑ c ∈ compositions M, ((c.1 : ℝ) + (c.2 : ℝ)) * n t c

end Domains.Biology.Dynamics.ProtocellReplicase
