# Uniform and ∀-determinizability of one-counter nets

Every [uniformly determinizable](uniformly-determinizable-one-counter-nets.md) one-counter net is [$\forall$-determinizable](forall-determinizable-one-counter-nets.md).

## Remarks

See [A ∀-determinizable one-counter net that is not uniformly determinizable](forall-determinizable-net-that-is-not-uniformly-determinizable.md) for an example against the converse.

## Proof sketch

Let $\mathcal{A}$ be a uniformly determinizable one-counter net. Let $\mathcal{D}$ be a deterministic one-counter net with $\mathcal{L}(\mathcal{A}, c) = \mathcal{L}(\mathcal{D}, c)$ for every $c \in \mathbb{N}$, let $s_0$ be its initial state, and fix $c$. Add a new state $r$ to $\mathcal{D}$ and make it the initial state. Keep the transitions of $\mathcal{D}$, and add a transition $(r, \sigma, d + c, s')$ for each transition $(s_0, \sigma, d, s')$ of $\mathcal{D}$. The accepting states are those of $\mathcal{D}$, together with $r$ if $s_0$ is accepting. The new net $\mathcal{D}_c$ is deterministic.

The steps of $\mathcal{D}_c$ from $(r, 0)$ read the same letters and lead to the same configurations as the steps of $\mathcal{D}$ from $(s_0, c)$: a transition $(s_0, \sigma, d, s')$ of $\mathcal{D}$ leads to $(s', c + d)$ in both cases, and it can be taken when $c + d \ge 0$. No transition of $\mathcal{D}_c$ leads to $r$, so after the first step the two nets have the same steps. Hence $\mathcal{L}(\mathcal{D}_c, 0) = \mathcal{L}(\mathcal{D}, c) = \mathcal{L}(\mathcal{A}, c)$.

## Sources

- S. Almagor and A. Yeshurun, "Determinization of one-counter nets", in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in arXiv:2112.13716v1: Section 3 (Observation 1 on implications), with the numbering of that version.
