# Inclusion of a measurable subset is a measurable embedding

Let $(X,\mathcal A)$ be a measurable space, let $S\in\mathcal A$ and give $S$ the trace $\sigma$-algebra $\{S\cap A:A\in\mathcal A\}$. The inclusion $j:S\to X$, $j(x)=x$, is a measurable embedding: it is injective and measurable, and $j(B)\in\mathcal A$ for every measurable subset $B$ of $S$.

## Sources

- Mathlib, [`MeasurableEmbedding.subtype_coe`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean#L86-L89) in `Mathlib.MeasureTheory.MeasurableSpace.Embedding`. The three conditions are those of [`MeasurableEmbedding`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean#L59-L65).
