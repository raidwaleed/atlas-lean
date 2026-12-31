/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LebesgueUniversalCoveringConstantGibbs2018UpperBoundHolds

/-!
# Baez–Bagdasaryan–Gibbs upper bound for Lebesgue's covering problem

`bbg2015ApproximateUpperBound_holds` follows from Gibbs's later bound
`gibbs2018UpperBound_holds`: the universal covering constant is at most $0.8440935944$, which
is below $0.844115297128419059$.
-/

namespace MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

@[expose] public noncomputable section

/-- **Statement of the Baez–Bagdasaryan–Gibbs upper bound.** This is the proposition that there
is a real number $b$ with $0.844115297128419059 \le b < 0.844115297128419060$ such that the
Lebesgue universal covering constant (the infimum of the areas of universal convex covers) is at
most $b$.

The 18 printed digits are a truncation of the bound, not its exact value. -/
def bbg2015ApproximateUpperBound : Prop :=
  ∃ b : ℝ,
    0.844115297128419059 ≤ b ∧
      b < 0.844115297128419060 ∧
        lebesgueUniversalCoveringConstant ≤ ENNReal.ofReal b

/-- **Baez–Bagdasaryan–Gibbs upper bound.** There is a real number $b$ with
$0.844115297128419059 \le b < 0.844115297128419060$ such that the Lebesgue universal covering
constant (the infimum of the areas of universal convex covers) is at most $b$.

It follows from Gibbs's later bound `gibbs2018UpperBound_holds`, which puts the constant at
most $0.8440935944$.

Source: Baez, Bagdasaryan and Gibbs, The Lebesgue universal covering problem (2015). -/
public theorem bbg2015ApproximateUpperBound_holds : bbg2015ApproximateUpperBound
    := by
  refine ⟨0.844115297128419059, le_rfl, by norm_num, ?_⟩
  exact (gibbs2018UpperBound_holds :
      lebesgueUniversalCoveringConstant ≤ ENNReal.ofReal 0.8440935944).trans
    (ENNReal.ofReal_le_ofReal (by norm_num))

end

end MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted
