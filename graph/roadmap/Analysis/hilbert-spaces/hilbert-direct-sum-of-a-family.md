# Hilbert direct sum of a family of inner product spaces

Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, let $I$ be a set, which may be empty or uncountable, and let $(G_i)_{i\in I}$ be a family of inner product spaces over $\mathbb{K}$, not necessarily complete, with inner products conjugate-linear in the first argument. Let $\bigoplus_{i\in I}G_i$ be the space of families $x=(x_i)_{i\in I}$ with $x_i\in G_i$ and $\sum_{i\in I}\|x_i\|^2<\infty$, with coordinatewise addition and scalar multiplication and the norm $\|x\|=\bigl(\sum_{i\in I}\|x_i\|^2\bigr)^{1/2}$. For $x$ and $y$ in this space the family $(\langle x_i,y_i\rangle)_{i\in I}$ is absolutely summable, and

$$
\langle x,y\rangle=\sum_{i\in I}\langle x_i,y_i\rangle
$$

is an inner product on $\bigoplus_{i\in I}G_i$ whose norm is the norm above. When every $G_i$ is complete, that is, a Hilbert space, $\bigoplus_{i\in I}G_i$ is complete as well, by a separate result; it is then the *Hilbert direct sum* of the family.

## Related topics

- [Inner product on a finite ℓ² product of inner product spaces](hilbert-direct-sum-finite.md) — the case of a finite index set.

## Sources

- Mathlib, [`lp.instInnerProductSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L108-L151), for the summability and the inner product.
- Mathlib, [`lp.completeSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L1353-L1364), for the completeness.
