# Radon–Nikodym derivatives under measurable embeddings

Let $X$ and $Y$ be measurable spaces and let $T:X\to Y$ be a measurable injection that sends
measurable sets to measurable sets. For a measure $\lambda$ on $X$, write $T_*\lambda$ for
its pushforward, so $(T_*\lambda)(B)=\lambda(T^{-1}(B))$ for measurable $B\subseteq Y$.

For any two $\sigma$-finite measures $\mu,\nu$ on $X$,

$$
\frac{d(T_*\mu)}{d(T_*\nu)}(T(x))=\frac{d\mu}{d\nu}(x)
\qquad\text{for }\nu\text{-almost every }x\in X.
$$

Here $d\alpha/d\beta$ denotes the measurable $[0,\infty]$-valued density of the absolutely
continuous part of $\alpha$ in its Lebesgue decomposition relative to $\beta$. In particular,
$\mu$ need not be absolutely continuous with respect to $\nu$.

## Sources

- The mathlib Community, *mathlib4*, [`MeasurableEmbedding.rnDeriv_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/RadonNikodym.lean#L514-L533), with the definitions of [measurable embedding](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean#L59-L65), [pushforward on measurable sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Map.lean#L168-L170) and [Radon–Nikodym derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L62-L89).
