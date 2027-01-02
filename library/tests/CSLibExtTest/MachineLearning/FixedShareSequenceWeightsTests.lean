/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.FixedShareSequenceWeights
import Mathlib.Tactic

/-!
# Fixed-Share weights are marginals of exponential weights on sequences: tests

* With $N = 2$ experts, the share rate $\alpha = 1/2$, any learning rate $\eta$ and losses $0$, the
  Fixed-Share weights are $1/2$ in every round.
* With $N = 2$ experts, $\alpha = 1/2$, any $\eta$, any real losses and $n = 1$ (two rounds), the
  weight of expert $0$ in round $1$ is the total normalized weight of the sequences of $2$ experts
  that use expert $0$ in round $1$.
-/

open CSLibExt.MachineLearning.FixedSharePrior

example (η : ℝ) (t : ℕ) (i : Fin 2) :
    fixedShareWeight 2 (1 / 2) η (fun _ _ => 0) t i = 1 / 2 := by
  induction t generalizing i with
  | zero => norm_num [fixedShareWeight]
  | succ t ih =>
    simp only [fixedShareWeight, ih, mul_zero, neg_zero, Real.exp_zero, mul_one]
    norm_num

example (η : ℝ) (L : ℕ → Fin 2 → ℝ) :
    fixedShareWeight 2 (1 / 2) η L 1 0 =
      (∑ a : Fin 2 → Fin 2 with a 1 = 0, seqWeight (1 / 2) η L a 1) /
        ∑ a : Fin 2 → Fin 2, seqWeight (1 / 2) η L a 1 :=
  fixedShareWeight_eq η L (by norm_num) (by norm_num) le_rfl 0
