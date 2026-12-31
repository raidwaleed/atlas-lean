# ∃-determinizable one-counter nets

Let $\mathcal{A}$ be a [one-counter net](one-counter-nets-and-their-languages.md), and let $\mathcal{L}(\mathcal{A}, c)$ be its language from the initial counter $c \in \mathbb{N}$. The net $\mathcal{A}$ is called *$\exists$-determinizable* when for some $c \in \mathbb{N}$ there is a [deterministic one-counter net](determinization-notions-for-one-counter-nets.md) $\mathcal{D}$ over the same alphabet with

$$
\mathcal{L}(\mathcal{A}, c) = \mathcal{L}(\mathcal{D}, 0).
$$

The deterministic net starts with counter $0$, also when $c > 0$.

## Remarks

See [0- and ∃-determinizability of one-counter nets](zero-and-exists-determinizability-of-one-counter-nets.md) for an implication, and [An ∃-determinizable one-counter net that is not 0-determinizable](exists-determinizable-net-that-is-not-zero-determinizable.md) for an example against its converse.

## Sources

- S. Almagor and A. Yeshurun, "Determinization of one-counter nets", in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in arXiv:2112.13716v1: Section 1 (the four determinization notions), with the numbering of that version.
