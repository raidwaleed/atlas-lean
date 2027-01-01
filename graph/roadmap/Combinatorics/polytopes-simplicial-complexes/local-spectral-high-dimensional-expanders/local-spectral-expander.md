# Local spectral expanders (one-sided and two-sided)

Let $X$ be a [pure weighted complex of dimension $d$](pure-weighted-complex-2.md), let $X(i)$ be the set of its faces with $i+1$ vertices, and let $\lambda \in [0, 1)$. For a face $\tau \in X(i)$ with $-1 \le i \le d-2$, let $M_\tau$ be the random-walk operator on the underlying graph of the [link](link-of-face.md) $X_\tau$. This graph has at least two vertices, and all eigenvalues of $M_\tau$ are real. Let $\lambda_2(M_\tau)$ be the second largest eigenvalue of $M_\tau$, counted with multiplicity.

- $X$ is a **one-sided $\lambda$-local spectral expander** if for every face $\tau \in X(i)$ with $-1 \le i \le d-2$, the underlying graph of the link $X_\tau$ is connected and $\lambda_2(M_\tau) \le \lambda$.
- $X$ is a **two-sided $\lambda$-local spectral expander** if it is a one-sided $\lambda$-local spectral expander and moreover, for every face $\tau \in X(i)$ with $-1 \le i \le d-2$, every nontrivial eigenvalue $\mu$ of $M_\tau$, that is, every eigenvalue $\mu \ne 1$, satisfies $|\mu| \le \lambda$.

For $d = 0$ there is no such face $\tau$, and $X$ satisfies both definitions.

## Remarks

The source's claims beyond the statement above. The related notion of a family of bounded-degree high-dimensional expanders, which is not part of the definitions above: a family of pure weighted complexes $\{X_n\}$ of one dimension $d$ with $|X_n(0)| \to \infty$ is a family of **bounded-degree high-dimensional expanders** if all $X_n$ are one-sided $\lambda$-local spectral expanders for a fixed $\lambda \in [0, 1)$ and every vertex lies in at most $C$ top faces for a constant $C$ independent of $n$.

## Related topics

- [Spectral expander](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/is-spectral-expander.md)

## Sources

- I. Oppenheim, "Local spectral expansion approach to high dimensional expanders Part I: Descent of spectral gaps", Discrete & Computational Geometry 59 (2018) 293-330, arXiv:1709.04431.
- I. Dinur, T. Kaufman, "High dimensional expanders imply agreement expanders", FOCS (2017), ECCC TR17-089.
- T. Kaufman, D. Mass, "High dimensional random walks and colorful expansion", ITCS (2017), arXiv:1604.02947.
- A. Lubotzky, "High dimensional expanders", Proceedings of the ICM (2018), arXiv:1712.02526.
