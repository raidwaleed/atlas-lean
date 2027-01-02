# Least element of the failures-divergences model

Let $\Sigma$ be any alphabet and let $E=\Sigma\cup\{\checkmark\}$ add a distinct termination signal. Write $W$ for the finite words over $\Sigma$, including the empty word, with an optional final $\checkmark$.

In the [failures-divergences model](the-failures-divergences-model.md) $\mathcal N$ with its refinement order $\sqsubseteq_{FD}$, the least element is

$$
\bot_{\mathcal N}=\bigl(W\times\mathcal P(E),W\bigr).
$$

It admits every refusal set on every admissible word and includes all those words as divergences. For every $P\in\mathcal N$, one has $\bot_{\mathcal N}\sqsubseteq_{FD}P$.
