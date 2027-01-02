/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LindelofHypothesisDefs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Zero lower bound for the Lindelöf pointwise growth exponent

* `MathlibExt.NumberTheory.LindelofHypothesisWanted.zeroLowerBound_holds`
-/

@[expose] public section

open Filter Asymptotics

namespace MathlibExt.NumberTheory.LindelofHypothesisWanted

/--
The statement that `0 ≤ C62a` (`zeroLowerBound`).

The catalogue Optimization Constants in Mathematics lists the lower bound `0` for its constant C₆₂ₐ
as "Trivial from the definition".

Source: Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems),
constant C₆₂ₐ, `constants/62a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`,
https://github.com/teorth/optimizationproblems, known lower bounds.
-/
public theorem zeroLowerBound_holds : zeroLowerBound :=
  show 0 ≤ C62a from zero_le

end MathlibExt.NumberTheory.LindelofHypothesisWanted
