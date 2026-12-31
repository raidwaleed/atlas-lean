# 0-determinizable one-counter nets

A [one-counter net](one-counter-nets-and-their-languages.md) has exactly one initial state. It is called [deterministic](../primality-of-counter-nets/is-deterministic.md) when for each state $s$ and each letter $\sigma$ it has at most one transition $(s, \sigma, d, s')$, that is, at most one pair $(d, s')$ of an effect and a next state.

A one-counter net $\mathcal{A}$ is called *0-determinizable* when some deterministic one-counter net $\mathcal{D}$ over the same alphabet satisfies

$$
\mathcal{L}(\mathcal{A}, 0) = \mathcal{L}(\mathcal{D}, 0),
$$

where $\mathcal{L}(\mathcal{A}, 0)$ and $\mathcal{L}(\mathcal{D}, 0)$ are the languages of the two nets from the initial counter $0$.

## Remarks

See [∃-determinizable one-counter nets](exists-determinizable-one-counter-nets.md), [∀-determinizable one-counter nets](forall-determinizable-one-counter-nets.md) and [Uniformly determinizable one-counter nets](uniformly-determinizable-one-counter-nets.md) for the notions that involve other initial counters. See [∀- and 0-determinizability of one-counter nets](forall-and-zero-determinizability-of-one-counter-nets.md) and [0- and ∃-determinizability of one-counter nets](zero-and-exists-determinizability-of-one-counter-nets.md) for implications between these notions, and [An ∃-determinizable one-counter net that is not 0-determinizable](exists-determinizable-net-that-is-not-zero-determinizable.md) and [A 0-determinizable one-counter net that is not ∀-determinizable](zero-determinizable-net-that-is-not-forall-determinizable.md) for examples against their converses.

## Sources

- S. Almagor and A. Yeshurun, "Determinization of one-counter nets", in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in arXiv:2112.13716v1: Section 1 (the four determinization notions) and Section 2 (one-counter nets, runs and languages), with the numbering of that version.
