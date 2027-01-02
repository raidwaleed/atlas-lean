# Uniformly determinizable one-counter nets

Let $\mathcal{A}$ be a [one-counter net](one-counter-nets-and-their-languages.md), and let $\mathcal{L}(\mathcal{A}, c)$ be its language from the initial counter $c \in \mathbb{N}$. The net $\mathcal{A}$ is called *uniformly determinizable* when there is a [deterministic one-counter net](determinization-notions-for-one-counter-nets.md) $\mathcal{D}$ over the same alphabet with

$$
\mathcal{L}(\mathcal{A}, c) = \mathcal{L}(\mathcal{D}, c) \qquad \text{for every } c \in \mathbb{N}.
$$

Here one net $\mathcal{D}$ serves all $c$, and $\mathcal{D}$ starts with the same counter $c$ as $\mathcal{A}$.

## Remarks

See [Uniform and ∀-determinizability of one-counter nets](uniform-and-forall-determinizability-of-one-counter-nets.md) for an implication, and [A ∀-determinizable one-counter net that is not uniformly determinizable](forall-determinizable-net-that-is-not-uniformly-determinizable.md) for an example against its converse.

## Sources

- S. Almagor and A. Yeshurun, "Determinization of one-counter nets", in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in arXiv:2112.13716v1: Section 1 (the four determinization notions), with the numbering of that version.
