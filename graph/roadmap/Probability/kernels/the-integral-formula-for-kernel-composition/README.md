# The integral formula for kernel composition

For kernels $P:X\to Y$ and $Q:Y\to Z$ on measurable spaces, an input $x$ and a measurable set $C$ of outputs in $Z$, the composite has mass $\int_Y Q(y,C)\,P(x,dy)$ on $C$. The integral is the nonnegative extended integral.

## Idea

On a finite discrete intermediate space this is a sum over the possible intermediate states. Each term weights the second transition by how much mass the first sends to that state.

## Statements

- [Averaging a second transition over the first](averaging-a-second-transition-over-the-first.md) (`ProbabilityTheory.Kernel.comp_apply'`)

## In Mathlib

- [`ProbabilityTheory.Kernel.deterministic_comp_eq_map`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Probability/Kernel/Composition/CompMap.lean#L38 "ProbabilityTheory.Kernel.deterministic_comp_eq_map"): composing with a deterministic output map gives a pushforward.
- [`MeasureTheory.Measure.comp_apply_univ`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Probability/Kernel/Composition/CompNotation.lean#L49 "MeasureTheory.Measure.comp_apply_univ"): mass of a measure after a Markov transition.
- [`ProbabilityTheory.Kernel.comp_eq_snd_compProd`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Probability/Kernel/Composition/KernelLemmas.lean#L38 "ProbabilityTheory.Kernel.comp_eq_snd_compProd"): recovering a composite from the second marginal of a joint kernel.
- [`MeasureTheory.Measure.compProd_eq_parallelComp_comp_copy_comp`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Probability/Kernel/Composition/Lemmas.lean#L86 "MeasureTheory.Measure.compProd_eq_parallelComp_comp_copy_comp"): for an s-finite input measure, its composition-product with a kernel is obtained by copying the input and applying the identity and the kernel in parallel.
- [`MeasureTheory.Measure.comp_assoc`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Probability/Kernel/Composition/MeasureComp.lean#L32 "MeasureTheory.Measure.comp_assoc"): associativity when the initial input is a measure.
