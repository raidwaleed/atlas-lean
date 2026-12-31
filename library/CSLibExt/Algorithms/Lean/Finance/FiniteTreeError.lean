/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.DiscreteGronwall
public import MathlibExt.Probability.OptimalStopping.FiniteBinomialTree

/-!
# Backward-induction error bound on a finite binomial tree

Let `E` follow the exact Snell update for an exercise payoff `g` on
`List Bool` histories, with up probability `p ∈ [0, 1]` and discount factor
`disc > 0` (the reciprocal of a positive gross return), and let `V` start
from the same terminal values while each computed backward update deviates
from the exact update by at most `ε ≥ 0`. Then after `N` steps the computed
and exact values differ by at most `ε * ∑ j ∈ Finset.range N, disc ^ j` at
every node (`finite_tree_error_bound`). The corollary
`snell_computed_abs_le` instantiates the exact recursion to the native
`MathlibExt.Economics.Finance.BinomialOptimalStopping.snell` envelope.

The proof is an induction on `N`, for all histories at once (no supremum over
histories). For `p ∈ [0, 1]` and `disc > 0`, if two value functions differ by
at most `B` at both children of a node, their exact updates at that node differ
by at most `disc * B`; the deviation of the computed update adds at most `ε`.
No floating-point, CRR-rate, or continuous-time limit claim is made.

## References

* S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset
  Pricing Model*, Springer (2004), Chapter 4.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Finance.FiniteTreeError

/-- Backward-induction error bound on a finite binomial tree.

Let `E` follow the exact Snell update for exercise payoff `g` with up
probability `p ∈ [0, 1]` and discount factor `disc > 0`, and let `V` start
from the same terminal values while each backward update deviates from the
exact update by at most `ε ≥ 0`. Then after `N` steps the values differ by at
most `ε * ∑ j ∈ Finset.range N, disc ^ j` at every node. -/
theorem finite_tree_error_bound (p disc ε : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdisc : 0 < disc) (hε : 0 ≤ ε) (g : List Bool → ℝ)
    (E V : ℕ → List Bool → ℝ) (hE0 : E 0 = g)
    (hEsucc : ∀ k s, E (k + 1) s =
      max (g s) (disc * (p * E k (true :: s) + (1 - p) * E k (false :: s))))
    (hV0 : V 0 = g)
    (hVerr : ∀ k s, |V (k + 1) s -
      max (g s) (disc * (p * V k (true :: s) + (1 - p) * V k (false :: s)))| ≤ ε)
    (N : ℕ) (s : List Bool) :
    |E N s - V N s| ≤ ε * ∑ j ∈ Finset.range N, disc ^ j := by
  induction N generalizing s with
  | zero =>
    rw [hE0, hV0, sub_self, abs_zero]
    exact mul_nonneg hε (Finset.sum_nonneg fun j _ => (pow_pos hdisc j).le)
  | succ k ih =>
    set B := ε * ∑ j ∈ Finset.range k, disc ^ j
    have hsum : ε * ∑ j ∈ Finset.range (k + 1), disc ^ j = disc * B + ε := by
      rw [geom_sum_succ, mul_add, mul_one, mul_left_comm]
    have hup := abs_le.1 (ih (true :: s))
    have hdown := abs_le.1 (ih (false :: s))
    have hstep : |disc * (p * E k (true :: s) + (1 - p) * E k (false :: s)) -
        disc * (p * V k (true :: s) + (1 - p) * V k (false :: s))| ≤ disc * B := by
      rw [← mul_sub, abs_mul, abs_of_pos hdisc]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hdisc.le <;>
        nlinarith [sub_nonneg.2 hp1]
    rw [hsum, hEsucc, max_comm]
    refine (abs_sub_le _ _ _).trans
      (add_le_add ((abs_max_sub_max_le_abs _ _ (g s)).trans hstep) ?_)
    rw [max_comm, abs_sub_comm]
    exact hVerr k s

/-- The error bound instantiated to the native Snell envelope: any computed
recursion `V` with exact terminal values and per-update deviation at most
`ε` from the exact update stays within `ε * ∑ j ∈ Finset.range N, disc ^ j`
of `snell p disc g` after `N` steps, at every node and in particular at
the root. -/
theorem snell_computed_abs_le (p disc ε : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdisc : 0 < disc) (hε : 0 ≤ ε) (g : List Bool → ℝ)
    (V : ℕ → List Bool → ℝ) (hV0 : V 0 = g)
    (hVerr : ∀ k s, |V (k + 1) s -
      max (g s) (disc * (p * V k (true :: s) + (1 - p) * V k (false :: s)))| ≤ ε)
    (N : ℕ) (s : List Bool) :
    |MathlibExt.Economics.Finance.BinomialOptimalStopping.snell p disc g N s
      - V N s| ≤ ε * ∑ j ∈ Finset.range N, disc ^ j :=
  finite_tree_error_bound p disc ε hp0 hp1 hdisc hε g
    (MathlibExt.Economics.Finance.BinomialOptimalStopping.snell p disc g) V
    (funext fun _ => rfl) (fun _ _ => rfl) hV0 hVerr N s

end Cslib.Algorithms.Lean.Finance.FiniteTreeError
