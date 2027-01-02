# Testing equality on finite time sets

Let two processes be defined on the same finite measure space, with possibly time-dependent measurable state spaces. Suppose their maps into the product of the state spaces are almost everywhere measurable. Their pushforward measures on the product are equal if and only if their restrictions to every finite set of times have equal pushforward measures.

Source: Mathlib, [`ProbabilityTheory.map_eq_iff_forall_finset_map_restrict_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/FiniteDimensionalLaws.lean#L60 "ProbabilityTheory.map_eq_iff_forall_finset_map_restrict_eq").

## Remarks

The source's claims beyond the statement above.

Let $P$ be any measure on a measurable space $\Omega$, finite or not, and for every time $t$ let $X_t$ and $Y_t$ be maps from $\Omega$ to the same measurable state space. The maps need not be measurable. If $X_t=Y_t$ almost everywhere for every $t$, then the restrictions of the two families to any finite set of times have the same pushforward measure (`ProbabilityTheory.map_restrict_eq_of_forall_ae_eq`, line 89 of the same pinned `FiniteDimensionalLaws.lean`). For a map that agrees almost everywhere with no measurable map, this is the pushforward described in [Transporting a measure along a function](../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md).
