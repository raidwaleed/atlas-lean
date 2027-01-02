# Demand distributions in a hedonic market

In a [hedonic market](hedonic-market.md) with consumer types $X$, distribution $\mu$ of consumer types and qualities $Z_0$, let $Z=Z_0\cup\{\emptyset_d,\emptyset_s\}$, where $\emptyset_d$ (a consumer stays out) and $\emptyset_s$ (a producer stays out) are two different points outside $Z_0$. Let $p$ be a [price system](price-system-demand-and-supply.md), and for $x \in X$ let $D(x) \subseteq Z$ be the [demand](demand-in-a-hedonic-market.md) of consumers of type $x$ at $p$. A *demand distribution* for $p$ is a nonnegative measure $\alpha$ on the Borel sets of $X \times Z$ that has these two properties:

- It is carried by the graph of $D$: the set of pairs $(x, z) \in X \times Z$ with $z \notin D(x)$ has $\alpha$-measure $0$.
- Its marginal on $X$ is $\mu$: $\alpha(B \times Z) = \mu(B)$ for every Borel set $B \subseteq X$.

See [Supply distributions in a hedonic market](supply-distributions.md) for the producers, and [Equilibrium of a hedonic market](hedonic-market-and-equilibrium.md) for the equilibria defined with both.

## Sources

- I. Ekeland, "Existence, uniqueness and efficiency of equilibrium in hedonic markets with multidimensional types", *Economic Theory* 42:275–315, 2010, <https://doi.org/10.1007/s00199-008-0427-8>: Section 3.1, Definition 8.
