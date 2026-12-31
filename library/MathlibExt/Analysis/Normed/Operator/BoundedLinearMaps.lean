/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.RCLike.Basic

/-!
# Bounded linear operators and their operator norm

For real or complex normed spaces `X` and `Y`, `boundedLinearOperators 𝕜 X Y` is the set
$\mathcal{B}(X,Y)$ of functions satisfying linearity and a norm bound with a nonnegative
constant. Mathlib's `IsBoundedLinearMap` uses a positive constant instead.

`mem_boundedLinearOperators_iff` identifies the two conditions, and `operatorNorm_eq_norm`
identifies the supremum on the closed unit ball with the norm of the corresponding continuous
linear map.
-/

@[expose] public section

namespace MathlibExt.Analysis

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

variable (𝕜 X Y) in
/-- For normed spaces $X,Y$ over $\mathbb{R}$ or $\mathbb{C}$, $\mathcal{B}(X,Y)$ consists of
linear maps $T:X\to Y$ with $\|Tx\|\le c\|x\|$ for all $x$ and some fixed $c\ge 0$. -/
def boundedLinearOperators : Set (X → Y) :=
  {T | IsLinearMap 𝕜 T ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖T x‖ ≤ c * ‖x‖}

/-- For a function $T:X\to Y$ between normed spaces over $\mathbb{R}$ or $\mathbb{C}$, membership
in $\mathcal{B}(X,Y)$ (linearity and a bound $\|Tx\|\le c\|x\|$ for all $x$ with some $c\ge 0$)
is equivalent to linearity and the existence of such a bound with $c>0$. -/
theorem mem_boundedLinearOperators_iff {T : X → Y} :
    T ∈ boundedLinearOperators 𝕜 X Y ↔ IsBoundedLinearMap 𝕜 T := by
  constructor
  · rintro ⟨hT, c, -, hc⟩
    exact hT.with_bound c hc
  · exact fun h ↦ ⟨h.toIsLinearMap, h.bound.imp fun _ ↦ And.imp_left le_of_lt⟩

variable (T : boundedLinearOperators 𝕜 X Y)

/-- The operator norm of a bounded linear map $T:X\to Y$ between real or complex normed spaces
is the supremum of $\|Tx\|$ over the closed unit ball of $X$. -/
noncomputable def operatorNorm : ℝ :=
  sSup {r | ∃ x : X, ‖x‖ ≤ 1 ∧ ‖T.val x‖ = r}

/-- The operator norm of $T\in\mathcal{B}(X,Y)$ is the least upper bound of the values
$\|Tx\|$ for $\|x\|\le 1$. -/
theorem isLUB_operatorNorm :
    IsLUB {r | ∃ x : X, ‖x‖ ≤ 1 ∧ ‖T.val x‖ = r} (operatorNorm T) := by
  obtain ⟨c, hc, h⟩ := T.property.2
  refine isLUB_csSup ⟨_, 0, by simp, rfl⟩ ⟨c, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (h x).trans (mul_le_of_le_one_right hc hx)

/-- For a bounded linear map $T:X\to Y$ between real or complex normed spaces, the supremum of
$\|Tx\|$ over the closed unit ball equals the norm of $T$ as a continuous linear map. -/
theorem operatorNorm_eq_norm :
    operatorNorm T = ‖(mem_boundedLinearOperators_iff.mp T.property).toContinuousLinearMap‖ := by
  rw [← ContinuousLinearMap.sSup_unitClosedBall_eq_norm]
  exact congrArg sSup (Set.ext fun r ↦ by simp; rfl)

end MathlibExt.Analysis
